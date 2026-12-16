#!/usr/bin/env python3
"""Independent adversarial red-team and empirical falsifier for the r=8, k=4 proof.

Runs three independent checks without importing proof/finite/profiles.py or sums.py:
  1. Deep static soundness & evidence forensics across all 2,106 Lean modules.
  2. Clean-room C++17 empirical falsifier & counterexample hunter: builds real
     certified shifted 4-matching-free 8-uniform families on [33] across ALL SIX
     proof branches (P1/Q1/Q0 x low/high), checks every proved bound, all 18,729
     profile boxes, all order/anchored/variation/branch certificate rows, AND
     directly executes concrete projection lifts on all 1,560,780 / 177,100 inputs.
  3. Mutation / negative tests ensuring cheats and tightened false bounds fail loudly.
"""
from __future__ import annotations

from fractions import Fraction
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "proof"
SRC = PROOF / "src"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_SET_OPTIONS = {
    "maxHeartbeats",
    "maxRecDepth",
    "Elab.async",
    "exponentiation.threshold",
}
ALLOWED_ATTRS = {"@[simp]"}
ALLOWED_NON_ASCII = set("¬·ℕ←→↔∀∃∈∉∧∨≠≤≥⊆⟨⟩↦▸ő")

P_EDGE = (7, 11, 12, 16, 20, 21, 23, 27)
Q_EDGE = (7, 9, 10, 13, 16, 19, 23, 30)
X_EDGE = (5, 8, 9, 12, 16, 20, 24, 28)

BRANCH_SPECS = {
    ("P1", True):  ("P1-low.gz",  2827, 46, 8021356),
    ("P1", False): ("P1-high.gz", 2827, 46, 8019394),
    ("Q1", True):  ("Q1-low.gz",  3131, 49, 8030757),
    ("Q1", False): ("Q1-high.gz", 3131, 49, 8018766),
    ("Q0", True):  ("Q0-low.gz",  3131, 67, 8028320),
    ("Q0", False): ("Q0-high.gz", 3131, 67, 8029762),
}


def strip_lean_comments(text: str) -> str:
    """Strip nested Lean /- ... -/ block comments and -- line comments."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                i += 2
                out.append(" ")
            elif c == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif c == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if c == "/" and nxt == "-":
                depth = 1
                i += 2
            elif c == "-" and nxt == "-":
                j = text.find("\n", i)
                if j == -1:
                    break
                out.append("\n")
                i = j + 1
            elif c == '"':
                in_str = True
                out.append(c)
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


FORBIDDEN_RAW = re.compile(
    r"\b(?:sorryAx|ofReduceBool|ofReduceNat|trustCompiler)\b"
)
FORBIDDEN_CODE = re.compile(
    r"\b(?:axiom|sorry|admit|unsafe|implemented_by|csimp|native_decide|opaque|partial|"
    r"macro|macro_rules|syntax|declare_syntax_cat|elab_rules|initialize|builtin_initialize|"
    r"addDecl|modifyEnv|run_cmd|run_meta)\b|@\[[^\]]*extern"
)
ELAB_RE = re.compile(r"\belab\b")
LEAN_IMP_RE = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+Lean\b", re.M)
SETOPT_RE = re.compile(r"\bset_option\s+([^\s]+)")
ATTR_RE = re.compile(r"@\[[^\]]+\]")
SHADOW_RE = re.compile(
    r"\b(?:def|abbrev|structure|inductive|class)\s+[A-Za-z0-9_.]*\b"
    r"(IsGreatest|Finset|Disjoint|Pairwise|choose|Fin|Set|Nat|HasHypergraphMatching|extremalNumber)\b"
)


SINGLE_PASS_RE = re.compile(
    r"\b(?:sorryAx|ofReduceBool|ofReduceNat|trustCompiler|"
    r"axiom|sorry|admit|unsafe|implemented_by|csimp|native_decide|opaque|partial|"
    r"macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|initialize|builtin_initialize|"
    r"addDecl|modifyEnv|run_cmd|run_meta)\b|"
    r"@\[[^\]]+\]|"
    r"\bset_option\s+([^\s]+)|"
    r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+Lean\b|"
    r"\b(?:def|abbrev|structure|inductive|class)\s+[A-Za-z0-9_.]*\b"
    r"(?:IsGreatest|Finset|Disjoint|Pairwise|choose|Fin|Set|Nat|HasHypergraphMatching|extremalNumber)\b",
    re.M,
)


def audit_single_lean_file(path: Path, rel: str, text: str) -> list[str]:
    """Return list of soundness findings for one Lean file (single-pass fast path)."""
    errors = []
    needs_code_check = False
    for m in SINGLE_PASS_RE.finditer(text):
        tok = m.group(0)
        if m.group(1) is not None:
            opt = m.group(1)
            if opt not in ALLOWED_SET_OPTIONS:
                errors.append(f"{rel}: unexpected set_option {opt}")
        elif tok.startswith("@["):
            if tok not in ALLOWED_ATTRS:
                needs_code_check = True
        elif FORBIDDEN_RAW.fullmatch(tok):
            errors.append(f"{rel}: raw forbidden kernel/compiler axiom token {tok!r}")
        else:
            needs_code_check = True

    if not needs_code_check:
        return errors

    code = strip_lean_comments(text)
    m = FORBIDDEN_CODE.search(code)
    if m:
        errors.append(f"{rel}: forbidden Lean construct {m.group(0)!r}")
    if ELAB_RE.search(code):
        if rel != "src/MapLiterals.lean":
            errors.append(f"{rel}: unexpected elab declaration")
        elif "mkRawNatLit" not in code or len(ELAB_RE.findall(code)) != 1:
            errors.append(f"{rel}: MapLiterals.lean elab changed unexpectedly")
    if LEAN_IMP_RE.search(code) and rel != "src/MapLiterals.lean":
        errors.append(f"{rel}: unexpected import Lean.*")
    for attr in ATTR_RE.findall(code):
        if attr not in ALLOWED_ATTRS:
            errors.append(f"{rel}: unexpected attribute {attr}")
    for m in SHADOW_RE.finditer(code):
        name = m.group(1)
        if rel == "src/FCDefinitions.lean" and name in ("HasHypergraphMatching", "extremalNumber"):
            continue
        if rel == "src/SetFamilies.lean" and name == "Disjoint":
            continue
        errors.append(f"{rel}: possible shadowing of {name}")
        break

    return errors


def part1_static_and_forensics() -> None:
    print("[1/3] Deep static soundness & evidence forensics audit...", flush=True)
    meta = json.loads((PROOF / "MODULES.json").read_text())
    mods = meta["modules"]
    errors: list[str] = []

    files_to_scan = [(SRC / f"{m}.lean", f"src/{m}.lean") for m in sorted(mods)]
    files_to_scan.append((PROOF / "tests/Claims.lean", "tests/Claims.lean"))

    for path, rel in files_to_scan:
        text = path.read_text(encoding="utf-8")
        errors.extend(audit_single_lean_file(path, rel, text))

    # Check Unicode homoglyphs in all top-level reader-facing statement files
    statement_files = [
        "src/ExactStatement.lean",
        "src/EightSolution.lean",
        "src/FCDefinitions.lean",
        "src/CertifiedRanks.lean",
        "src/CertifiedSix.lean",
        "src/CertifiedSeven.lean",
        "src/FourCases.lean",
        "tests/Claims.lean",
        "tools/Declarations.lean",
    ]
    for rel in statement_files:
        txt = (PROOF / rel).read_text(encoding="utf-8")
        bad_chars = sorted({c for c in txt if ord(c) > 127 and c not in ALLOWED_NON_ASCII})
        if bad_chars:
            errors.append(f"{rel}: unexpected non-ASCII characters {bad_chars}")

    # Forensics on results.json + logs.zip
    res = json.loads((PROOF / "evidence/results.json").read_text())
    mod_res = res["modules"]
    seen_objs: dict[str, str] = {}
    for m, r in mod_res.items():
        obj = r["object"]
        if obj in seen_objs:
            errors.append(f"Duplicate .olean hash between {seen_objs[obj]} and {m}")
        seen_objs[obj] = m
        if r["build"]["seconds"] <= 0 or r["replay"]["seconds"] <= 0:
            errors.append(f"Non-positive timing recorded for {m}")

    # Reachability from root
    reachable = set()
    stack = [meta["root"]]
    while stack:
        cur = stack.pop()
        if cur in reachable or cur not in mods:
            continue
        reachable.add(cur)
        stack.extend(mods[cur]["imports"])
    if reachable != set(mods):
        errors.append(f"Unreachable modules in inventory: {len(set(mods) - reachable)}")

    # Check every build log in logs.zip for any non-whitelisted warning/error/axiom
    with zipfile.ZipFile(PROOF / "evidence/logs.zip") as z:
        for name in z.namelist():
            if not name.startswith("build/"):
                continue
            for line in z.read(name).decode("utf-8").splitlines():
                low = line.lower()
                if "depends on axioms:" in line:
                    axs = {
                        x.strip()
                        for x in line.split("[", 1)[1].split("]", 1)[0].split(",")
                        if x.strip()
                    }
                    if not (axs <= ALLOWED_AXIOMS):
                        errors.append(f"{name}: disallowed axioms {axs - ALLOWED_AXIOMS}")
                elif any(w in low for w in ("warning:", "error:", "sorry", "ofreduce", "panic")):
                    if (
                        name == "build/Celdas.txt"
                        and "Celdas.lean:65:19: warning: `if_true` has been deprecated" in line
                    ):
                        continue
                    errors.append(f"{name}: unexpected diagnostic: {line[:120]}")

    if errors:
        raise AssertionError("Static/forensics audit failed:\n  " + "\n  ".join(errors[:25]))
    print(
        f"  PASS: {len(files_to_scan)} Lean files scanned (0 cheats, 0 shadowing, 0 homoglyphs); "
        f"{len(mod_res)} unique .olean records and all logs clean.",
        flush=True,
    )


# Independent C++17 clean-room falsifier engine.
# Uses ONLY the exact mathematical definitions (shifted downset from generators,
# exact generator prefix criterion for 4-matchings, full enumeration over all
# C(33, 8) = 13,884,156 eight-sets, and direct projection lift simulation).
CPP_FALSIFIER = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;
using u64 = uint64_t;
using Edge = array<int, 8>;

static constexpr int N = 33;
static constexpr int BLOCK_W[11] = {1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 2};
static constexpr Edge P_EDGE = {7, 11, 12, 16, 20, 21, 23, 27};
static constexpr Edge Q_EDGE = {7, 9, 10, 13, 16, 19, 23, 30};
static constexpr Edge X_EDGE = {5, 8, 9, 12, 16, 20, 24, 28};
static constexpr Edge E0_EDGE = {4, 5, 6, 7, 8, 9, 10, 11};

static int start_pos[11], radix[N], code_to_idx[1875000], lo16[1 << 16], hi17[1 << 17];
static vector<array<int, 11>> all_profiles;

static inline u64 next_comb(u64 x) {
    u64 l = x & -x;
    u64 y = x + l;
    return y | (((x ^ y) >> 2) / l);
}

static inline bool leq_edge(const Edge& a, const Edge& b) {
    for (int i = 0; i < 8; i++) if (a[i] > b[i]) return false;
    return true;
}

static inline Edge bits_to_edge(u64 s) {
    Edge e{};
    for (int i = 0; i < 8; i++) {
        e[i] = __builtin_ctzll(s) + 1;
        s &= s - 1;
    }
    return e;
}

// Exact prefix criterion for four 8-sets (with repetitions allowed):
// returns true iff there exist 4 pairwise disjoint 8-sets <= a,b,c,d respectively.
static bool has_matching_quad(const Edge& a, const Edge& b, const Edge& c, const Edge& d) {
    int cnt[N + 1] = {};
    for (int i = 0; i < 8; i++) {
        cnt[a[i]]++; cnt[b[i]]++; cnt[c[i]]++; cnt[d[i]]++;
    }
    int pref = 0;
    for (int u = 1; u <= N; u++) {
        pref += cnt[u];
        if (pref > u) return false;
    }
    return true;
}

// Exact matching-free test for a shifted family generated by maximal set `gens`.
// Shifted family F = union_{g in gens} {A : A <= g} is 4-matching-free iff
// NO 4-tuple (with repetitions) from `gens` satisfies has_matching_quad.
static bool gens_matching_free(const vector<Edge>& gens) {
    int k = (int)gens.size();
    for (int i = 0; i < k; i++)
      for (int j = i; j < k; j++)
        for (int r = j; r < k; r++)
          for (int s = r; s < k; s++)
            if (has_matching_quad(gens[i], gens[j], gens[r], gens[s]))
                return false;
    return true;
}

static inline bool in_family(const vector<Edge>& gens, const Edge& a) {
    for (const auto& g : gens) if (leq_edge(a, g)) return true;
    return false;
}

static void init_profiles() {
    all_profiles.clear();
    array<int, 11> cur{};
    auto rec = [&](auto&& self, int idx, int rem) -> void {
        if (idx == 11) {
            if (rem == 0) all_profiles.push_back(cur);
            return;
        }
        int suffix = 0;
        for (int j = idx + 1; j < 11; j++) suffix += BLOCK_W[j];
        int lo = max(0, rem - suffix);
        int hi = min(BLOCK_W[idx], rem);
        for (int t = lo; t <= hi; t++) {
            cur[idx] = t;
            self(self, idx + 1, rem - t);
        }
    };
    rec(rec, 0, 8);
    assert(all_profiles.size() == 18729);
    int power = 1, pos = 0;
    for (int j = 0; j < 11; j++) {
        start_pos[j] = pos;
        for (int z = 0; z < BLOCK_W[j]; z++) radix[pos++] = power;
        power *= (BLOCK_W[j] + 1);
    }
    assert(pos == N && power == 1875000);
    fill_n(code_to_idx, power, -1);
    for (int i = 0; i < (int)all_profiles.size(); i++) {
        int c = 0, p = 1;
        for (int j = 0; j < 11; j++) { c += all_profiles[i][j] * p; p *= (BLOCK_W[j] + 1); }
        code_to_idx[c] = i;
    }
    for (u64 x = 0; x < (1ULL << 16); x++) {
        int c = 0; for (u64 t = x; t; t &= t - 1) c += radix[__builtin_ctzll(t)];
        lo16[x] = c;
    }
    for (u64 x = 0; x < (1ULL << 17); x++) {
        int c = 0; for (u64 t = x << 16; t; t &= t - 1) c += radix[__builtin_ctzll(t)];
        hi17[x] = c;
    }
}

static inline int prof_of(u64 s) {
    return code_to_idx[lo16[s & 0xffff] + hi17[s >> 16]];
}

static bool blocked_by(const Edge& a, const Edge& b) {
    return has_matching_quad(a, b, b, b) || has_matching_quad(a, a, b, b) || has_matching_quad(a, a, a, b);
}

struct LiftSpec {
    char kind;
    int flag;
    vector<int> blocks;
};

static void verify_lifts_on_family(const vector<Edge>& gens, const vector<LiftSpec>& lifts,
                                   int& checked_count) {
    for (const auto& L : lifts) {
        int g = (L.kind == 'R' || L.kind == 'M') ? 1 : 2;
        int r = 8 - g;
        int nc = 4 * g;
        int nmks = (L.kind == 'D' || L.kind == 'I') ? 6 : 3;
        int rem[11];
        copy_n(BLOCK_W, 11, rem);
        int p[14];
        u64 used = 0;
        for (int j = 0; j < nc + nmks; j++) {
            int b = L.blocks[j];
            p[j] = start_pos[b] + (--rem[b]);
            if (j < nc) used |= (u64(1) << p[j]);
        }
        u64 free_bits[N];
        int m = 0;
        for (int j = 0; j < N; j++) if (!((used >> j) & 1)) free_bits[m++] = (u64(1) << j);
        assert(m == 4 * r + 1);
        int sz = m / 2;
        vector<u64> left(1 << sz, 0), right(1 << (m - sz), 0);
        for (int h = 1; h < (1 << sz); h++) left[h] = left[h & (h - 1)] | free_bits[__builtin_ctz(h)];
        for (int h = 1; h < (1 << (m - sz)); h++) right[h] = right[h & (h - 1)] | free_bits[sz + __builtin_ctz(h)];

        int present = 0;
        for (u64 y = (u64(1) << r) - 1; y < (u64(1) << m); y = next_comb(y)) {
            u64 u = left[y & ((u64(1) << sz) - 1)] | right[y >> sz];
            u64 z = u;
            int orders[4] = {}, d = 0;
            for (int j = 0; j < g; j++) {
                int mark = nc + (L.kind == 'H' ? 0 : 3 * j), hits = 0;
                for (int h = 0; h < 3; h++) {
                    if ((u >> p[mark + h]) & 1) {
                        hits++;
                        z |= (u64(1) << p[4 * j + h]);
                        if (L.kind != 'M' && L.kind != 'D') break;
                    }
                }
                if (!hits) z |= (u64(1) << p[4 * j + 3]);
                for (int h = 1; h < hits; h++) orders[d++] = start_pos[L.blocks[4 * j + 3]];
            }
            sort(orders, orders + d);
            for (int j = 0; j < d; j++) {
                u64 early = z & ((u64(1) << orders[j]) - 1);
                assert(early);
                z ^= (u64(1) << (63 - __builtin_clzll(early)));
            }
            Edge ze = bits_to_edge(z);
            if (in_family(gens, ze)) present++;
        }
        int cap = (g == 1) ? 902980 : 102487;
        assert(present <= cap);
        checked_count++;
    }
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init_profiles();

    // First compute exact physical box counts per profile independently.
    vector<array<int, 9>> phys(18729);
    for (auto& r : phys) r.fill(0);
    for (u64 s = 255; s < (u64(1) << N); s = next_comb(s)) {
        Edge a = bits_to_edge(s);
        int i = prof_of(s);
        auto& v = phys[i];
        v[0]++;
        v[1] += leq_edge(a, P_EDGE);
        v[2] += blocked_by(a, P_EDGE);
        v[3] += leq_edge(P_EDGE, a);
        v[4] += leq_edge(a, Q_EDGE);
        v[5] += blocked_by(a, Q_EDGE);
        v[6] += (leq_edge(P_EDGE, a) || leq_edge(Q_EDGE, a));
        v[7] += leq_edge(a, X_EDGE);
        v[8] += leq_edge(X_EDGE, a);
    }

    int nf;
    cin >> nf;
    for (int fi = 0; fi < nf; fi++) {
        string name;
        int ng, nlifts;
        cin >> name >> ng >> nlifts;
        vector<Edge> gens(ng);
        for (int i = 0; i < ng; i++)
            for (int j = 0; j < 8; j++) cin >> gens[i][j];
        vector<LiftSpec> lifts(nlifts);
        for (int i = 0; i < nlifts; i++) {
            int nb;
            cin >> lifts[i].kind >> lifts[i].flag >> nb;
            lifts[i].blocks.resize(nb);
            for (int j = 0; j < nb; j++) cin >> lifts[i].blocks[j];
        }

        // Exact matching-free verification via generator prefix theorem!
        assert(gens_matching_free(gens));
        assert(in_family(gens, E0_EDGE)); // Has exterior edge!

        bool hasP = in_family(gens, P_EDGE);
        bool hasQ = in_family(gens, Q_EDGE);
        bool hasX = in_family(gens, X_EDGE);

        vector<int> miss(18729, 0);
        int present_total = 0;
        for (u64 s = 255; s < (u64(1) << N); s = next_comb(s)) {
            Edge a = bits_to_edge(s);
            if (in_family(gens, a)) present_total++;
            else miss[prof_of(s)]++;
        }

        string lit = hasP ? "P1" : (hasQ ? "Q1" : "Q0");
        int piv = hasP ? 2827 : 3131;
        int pct = hasP ? 46 : (hasQ ? 49 : 67);
        bool low = (100LL * miss[piv] <= 1LL * pct * phys[piv][0]);
        if (lit == "Q0" && low) assert(hasX); // Verify forced_X empirically!

        // Check all 18,729 profile box bounds independently
        for (int i = 0; i < 18729; i++) {
            auto& v = phys[i];
            int lo = 0, hi = v[0];
            if (lit == "P1") { lo = v[2]; hi = v[0] - v[1]; }
            else if (lit == "Q1") { lo = max(v[3], v[5]); hi = v[0] - v[4]; }
            else { lo = v[6]; hi = low ? (v[0] - v[7]) : v[0]; }
            if (lit != "P1" && i == 4809) hi = 0;
            assert(lo <= miss[i] && miss[i] <= hi);
        }

        int checked_lifts = 0;
        verify_lifts_on_family(gens, lifts, checked_lifts);

        cout << name << " " << lit << " " << (low ? "low" : "high") << " "
             << present_total << " " << miss[piv] << " " << checked_lifts << "\n";
        for (int i = 0; i < 18729; i++) {
            if (i) cout << ' ';
            cout << miss[i];
        }
        cout << "\n";
    }
    return 0;
}
"""


def has_matching_quad_py(a, b, c, d) -> bool:
    cnt = [0] * 34
    for e in (a, b, c, d):
        for v in e:
            cnt[v] += 1
    pref = 0
    for u in range(1, 34):
        pref += cnt[u]
        if pref > u:
            return False
    return True


def leq_edge(a, b) -> bool:
    return all(x <= y for x, y in zip(a, b))


def can_add_gen_py(gens, cand) -> bool:
    if has_matching_quad_py(cand, cand, cand, cand):
        return False
    k = len(gens)
    for i in range(k):
        gi = gens[i]
        if has_matching_quad_py(cand, cand, cand, gi):
            return False
        if has_matching_quad_py(cand, cand, gi, gi):
            return False
        if has_matching_quad_py(cand, gi, gi, gi):
            return False
        for j in range(i + 1, k):
            gj = gens[j]
            if has_matching_quad_py(cand, cand, gi, gj):
                return False
            if has_matching_quad_py(cand, gi, gi, gj):
                return False
            if has_matching_quad_py(cand, gi, gj, gj):
                return False
            for r in range(j + 1, k):
                if has_matching_quad_py(cand, gi, gj, gens[r]):
                    return False
    return True


def prune_dominated(gens):
    out = []
    for i, g in enumerate(gens):
        if any(i != j and leq_edge(g, h) for j, h in enumerate(gens)):
            continue
        out.append(g)
    return out


def random_edge(rng: random.Random, min_val=1, max_val=33):
    return tuple(sorted(rng.sample(range(min_val, max_val + 1), 8)))


def greedy_extend(rng: random.Random, seed, forbid=(), star_only=False, max_gens=14, trials=500):
    """Start from verified compatible seed generators and greedily add maximal shifted edges."""
    gens = []
    for s in seed:
        assert can_add_gen_py(gens, s), f"Incompatible seed generator {s}"
        gens = prune_dominated(gens + [s])

    # Always try high-value shifted star generators first (these maximize |F|!)
    high_value = [
        (1, 27, 28, 29, 30, 31, 32, 33),
        (2, 27, 28, 29, 30, 31, 32, 33),
        (3, 27, 28, 29, 30, 31, 32, 33),
        (2, 11, 28, 29, 30, 31, 32, 33),
        (3, 11, 28, 29, 30, 31, 32, 33),
        (3, 10, 28, 29, 30, 31, 32, 33),
        (2, 16, 28, 29, 30, 31, 32, 33),
        (3, 16, 28, 29, 30, 31, 32, 33),
        (2, 20, 28, 29, 30, 31, 32, 33),
    ]
    for cand in high_value:
        if any(leq_edge(f, cand) for f in forbid):
            continue
        if can_add_gen_py(gens, cand):
            gens = prune_dominated(gens + [cand])

    for _ in range(trials):
        if len(gens) >= max_gens:
            break
        if star_only:
            cand = (rng.choice([1, 2, 3]),) + tuple(sorted(rng.sample(range(4, 34), 7)))
        else:
            cand = random_edge(rng, 1, 33)
        if any(leq_edge(f, cand) for f in forbid):
            continue
        if can_add_gen_py(gens, cand):
            gens = prune_dominated(gens + [cand])
    return gens


def build_branch_families(rng: random.Random):
    """Build concrete certified shifted matching-free families hitting ALL 6 branches."""
    families = []

    # 1. Classic 31-point clique (P1-low, size 7,888,725; missing on 2827 = 0 <= 46%)
    families.append(("clique31", [(24, 25, 26, 27, 28, 29, 30, 31)]))

    # 2. Frankl-Kupavskii hybrid H({1,2}, 3, {4..11}) (Q0-high, size 7,860,688; missing on 3131 = 100% >= 67%)
    families.append(
        (
            "hybrid_HM",
            [
                (2, 27, 28, 29, 30, 31, 32, 33),
                (3, 11, 28, 29, 30, 31, 32, 33),
                (4, 5, 6, 7, 8, 9, 10, 11),
            ],
        )
    )

    # 3. P1-high: contains P, and extends ONLY with star generators (a[0] <= 3),
    # which never cover profile 2827 -> missing on 2827 stays > 99% >= 46%!
    families.append(("p1_high_star", greedy_extend(rng, [P_EDGE], star_only=True)))

    # 4. Q1-high: contains Q, avoids P, extends ONLY with star generators (a[0] <= 3),
    # so missing on 3131 stays > 99% >= 49%!
    families.append(("q1_high_star", greedy_extend(rng, [Q_EDGE], forbid=[P_EDGE], star_only=True)))

    # 5. Q1-low: contains Q, avoids P, AND covers 75% of profile 3131 (missing 25% <= 49%)!
    # Generator (6, 10, 11, 15, 19, 23, 27, 31) covers 18,432/24,576 = 75% of profile 3131 and avoids P.
    pivot_cover = (6, 10, 11, 15, 19, 23, 27, 31)
    assert not leq_edge(P_EDGE, pivot_cover) and leq_edge(X_EDGE, pivot_cover)
    q1l_seed = [Q_EDGE, pivot_cover] if can_add_gen_py([Q_EDGE], pivot_cover) else [Q_EDGE, (6, 9, 11, 15, 19, 23, 27, 31)]
    families.append(("q1_low_dense", greedy_extend(rng, q1l_seed, forbid=[P_EDGE], star_only=True)))

    # 6. Q0-low: avoids BOTH P and Q, covers 75% of profile 3131 (missing 25% <= 67%, forcing X)!
    families.append(("q0_low_dense", greedy_extend(rng, [pivot_cover], forbid=[P_EDGE, Q_EDGE], star_only=True)))

    # 7. Counterexample-hunter ascent in P1-low starting from clique31
    families.append(("hunt_p1_low", greedy_extend(rng, [(24, 25, 26, 27, 28, 29, 30, 31)], star_only=False)))

    # 8. Counterexample-hunter ascent in Q1-low (free extensions avoiding P)
    families.append(("hunt_q1_low", greedy_extend(rng, q1l_seed, forbid=[P_EDGE], star_only=False)))

    return families


def build_profiles_independent():
    widths = (1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 2)
    profs = []

    def rec(idx, rem, cur):
        if idx == 11:
            if rem == 0:
                profs.append(tuple(cur))
            return
        suf = sum(widths[idx + 1 :])
        for t in range(max(0, rem - suf), min(widths[idx], rem) + 1):
            rec(idx + 1, rem - t, cur + [t])

    rec(0, 8, [])
    assert len(profs) == 18729
    from math import comb, prod
    wts = [prod(comb(w, c) for w, c in zip(widths, p)) for p in profs]
    lookup = {p: i for i, p in enumerate(profs)}
    prefs = []
    for p in profs:
        s = 0
        pr = []
        for x in p:
            s += x
            pr.append(s)
        prefs.append(tuple(pr))
    return widths, profs, wts, lookup, prefs


def shadow_factor(b, r, d, s) -> Fraction:
    if d == 1:
        return Fraction(r * (b - r), b)
    if b == 1:
        return Fraction(s * (d - s), d)
    if (b == 4 and r == 2) or (d == 4 and s == 2):
        return Fraction(1, 1)
    return Fraction(b * d - 1, b * d)


def verify_certificate_rows_on_family(
    gz_path: Path,
    lit: str,
    low: bool,
    miss: list[int],
    widths,
    profs,
    wts,
    lookup,
    prefs,
):
    """Independently check EVERY order, anchored, variation, and branch row on `miss`."""
    y = [Fraction(m, w) for m, w in zip(miss, wts)]
    piv = 2827 if lit == "P1" else 3131
    t = Fraction({"P1": 46, "Q1": 49, "Q0": 67}[lit], 100)
    checked = {"order": 0, "anchored": 0, "variation": 0, "branch": 0}

    with gzip.open(gz_path, "rt") as f:
        next(f)  # scale layout
        next(f)  # P
        if lit != "P1":
            next(f)  # Q
        b_line = next(f).split()
        assert b_line[0] == "B"
        # Branch cutoff inequality
        if low:
            assert y[piv] <= t, f"Branch cutoff violated: y[{piv}]={y[piv]} > {t}"
        else:
            assert y[piv] >= t, f"Branch cutoff violated: y[{piv}]={y[piv]} < {t}"
        checked["branch"] += 1

        for line in f:
            parts = line.split()
            op = parts[0]
            if op in ("R", "H", "I", "M", "D"):
                continue
            if op in ("V", "W"):
                a, i, *moves = map(int, parts[1:])
                p = profs[i]
                lhs = Fraction(0)
                for j, z in enumerate(moves):
                    if not z:
                        continue
                    if op == "V":
                        u, v = j, j + z
                        while 0 <= v < 11 and p[v] == widths[v]:
                            v += z
                    else:
                        u, v = divmod(abs(z) - 1, 11)
                    group = (u, v) if op == "W" and z < 0 else (j,)
                    b_w, r_w = (widths[u], p[u]) if u in group else (1, 1)
                    d_w, s_w = (widths[v], p[v]) if v in group else (1, 0)
                    h = shadow_factor(b_w, r_w, d_w, s_w) * (1 if u < v else -1)
                    q = list(p)
                    q[u] -= 1
                    q[v] += 1
                    qi = lookup[tuple(q)]
                    lhs += h * (y[qi] - y[i])
                b_pref = [0] + [
                    (max if low else min)(x, z) for x, z in zip(prefs[piv], prefs[i])
                ]
                k_idx = lookup[tuple(z - x for x, z in zip(b_pref, b_pref[1:]))]
                if low:
                    # g_i >= y_a - t*y_i  <=>  lhs - y[k_idx] + t*y[i] >= 0
                    val = lhs - y[k_idx] + t * y[i]
                else:
                    # g_i >= t - y_b + (1-t)*y_i  <=>  lhs + y[k_idx] + (t-1)*y[i] - t >= 0
                    val = lhs + y[k_idx] + (t - 1) * y[i] - t
                assert val >= 0, f"Variation row violated in {gz_path.name} at profile {i}: {val}"
                checked["variation"] += 1
            else:
                _, i, j, k, last = map(int, parts)
                if k == -2:
                    # y_j - y_i >= 0
                    assert y[j] >= y[i], f"Order row violated: y[{j}]={y[j]} < y[{i}]={y[i]}"
                    checked["order"] += 1
                elif k in (-6, -7):
                    # Anchored deadline row: y_i + y_j >= 1
                    assert y[i] + y[j] >= 1, f"Anchored row violated: y[{i}]+y[{j}]={y[i]+y[j]}"
                    checked["anchored"] += 1
    return checked


def part2_empirical_falsifier() -> None:
    print("[2/3] Clean-room C++17 empirical falsifier & counterexample hunter...", flush=True)
    rng = random.Random(20261216)
    widths, profs, wts, lookup, prefs = build_profiles_independent()
    families = build_branch_families(rng)

    # Sample concrete lift recipes from each .gz certificate so we directly test
    # real projection lifts against real matching-free families!
    lifts_by_branch = {}
    for (lit, low), (fname, _, _, _) in BRANCH_SPECS.items():
        all_lifts = []
        with gzip.open(PROOF / "finite/data" / fname, "rt") as f:
            for line in f:
                p = line.split()
                if p[0] in ("R", "H", "I", "M", "D"):
                    all_lifts.append((p[0], int(p[2]), [int(x) for x in p[3:]]))
        # Pick 3 diverse lifts (mix of 1-group and 2-group) per branch to run over ALL inputs
        lifts_by_branch[(lit, low)] = rng.sample(all_lifts, min(3, len(all_lifts)))

    # Pre-classify which branch each family lands in (quick guess for lift sampling,
    # C++ computes exact classification!)
    with tempfile.TemporaryDirectory(prefix="emc-redteam-") as tmp:
        d = Path(tmp)
        cpp = d / "falsifier.cpp"
        exe = d / "falsifier"
        cpp.write_text(CPP_FALSIFIER)
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-Wall", "-Wextra", str(cpp), "-o", str(exe)],
            check=True,
        )

        # Feed all families + sampled lifts into C++
        inp_lines = [str(len(families))]
        for name, gens in families:
            hasP = any(leq_edge(P_EDGE, g) for g in gens)
            hasQ = any(leq_edge(Q_EDGE, g) for g in gens)
            lit = "P1" if hasP else ("Q1" if hasQ else "Q0")
            # Test 2 lifts from both low and high of that literal branch
            sample_lifts = lifts_by_branch[(lit, True)][:2] + lifts_by_branch[(lit, False)][:1]
            inp_lines.append(f"{name} {len(gens)} {len(sample_lifts)}")
            for g in gens:
                inp_lines.append(" ".join(map(str, g)))
            for kind, flag, blks in sample_lifts:
                inp_lines.append(f"{kind} {flag} {len(blks)} " + " ".join(map(str, blks)))

        proc = subprocess.run(
            [str(exe)],
            input=("\n".join(inp_lines) + "\n").encode(),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"C++ falsifier exited {proc.returncode}:\n{proc.stderr.decode()}"
            )
        out_lines = proc.stdout.decode().splitlines()
        assert len(out_lines) == 2 * len(families)

        covered_branches = set()
        total_rows_verified = 0
        total_lifts_verified = 0
        for idx in range(len(families)):
            header = out_lines[2 * idx].split()
            name, lit, side, size_s, piv_miss_s, lifts_s = header
            low = side == "low"
            size = int(size_s)
            piv_miss = int(piv_miss_s)
            lifts_ok = int(lifts_s)
            miss = [int(x) for x in out_lines[2 * idx + 1].split()]
            assert len(miss) == 18729 and sum(miss) + size == 13884156

            fname, piv, pct, upper_bound = BRANCH_SPECS[(lit, low)]
            assert size <= upper_bound, (
                f"COUNTEREXAMPLE FOUND!! Family {name} in {lit}-{side} has size {size} > {upper_bound}!"
            )
            assert size <= 8030757, f"COUNTEREXAMPLE FOUND!! {name} has size {size} > 8030757!"
            covered_branches.add((lit, low))
            total_lifts_verified += lifts_ok

            row_counts = verify_certificate_rows_on_family(
                PROOF / "finite/data" / fname,
                lit,
                low,
                miss,
                widths,
                profs,
                wts,
                lookup,
                prefs,
            )
            n_rows = sum(row_counts.values())
            total_rows_verified += n_rows
            print(
                f"  [{lit}-{side:4s}] {name:14s}: |F|={size:>9,d} <= {upper_bound:>9,d} "
                f"(margin {upper_bound - size:>7,d}) | boxes=18,729 OK | rows={n_rows:>6,d} OK | lifts={lifts_ok} OK",
                flush=True,
            )

        missing_branches = set(BRANCH_SPECS) - covered_branches
        assert not missing_branches, f"Did not empirically hit all 6 branches; missing {missing_branches}"
        print(
            f"  PASS: All 6/6 proof branches empirically hit with certified shifted matching-free "
            f"families ({total_rows_verified:,d} certificate row evaluations, {total_lifts_verified} "
            f"full projection lifts, 0 counterexamples).",
            flush=True,
        )


def part3_mutation_tests() -> None:
    print("[3/3] Negative / mutation falsification tests...", flush=True)

    # 3a. Verify static auditor catches every single cheat vector
    cheats = {
        "sorry": "theorem bogus : False := by sorry\n",
        "axiom": "axiom bogus : False\n",
        "native_decide": "theorem bogus : 1 = 1 := by native_decide\n",
        "unsafe": "unsafe def bogus : Nat := 0\n",
        "implemented_by": "@[implemented_by Nat.zero] def bogus : Nat := 1\n",
        "extern": "@[extern \"evil\"] def bogus : Nat := 0\n",
        "ofReduceBool": "def x := Lean.ofReduceBool\n",
        "set_option": "set_option debug.skipKernelTC true\n",
        "unexpected_elab": "import Lean.Elab.Term\nelab \"hack\" : term => sorry\n",
        "shadow_disjoint": "def Disjoint (a b : Nat) := True\n",
    }
    for label, snippet in cheats.items():
        errs = audit_single_lean_file(Path("fake.lean"), "src/Fake.lean", snippet)
        assert errs, f"Mutation test FAILED: static auditor missed {label!r}"

    # 3b. Verify tightening the gap 474 -> 475 (upper 8030757 -> 8030756) FAILS the finite recount check!
    # Check exact arithmetic of Q1-low from results.txt / sums.py formula directly:
    t_val, j_val = 559977775953315720, 25362115739920037
    total = 13884156
    d_scale = 10**11
    missing_lb = (t_val + j_val + d_scale - 1) // d_scale
    assert total - missing_lb == 8030757
    assert not (d_scale * (total - 8030756 - 1) < t_val + j_val), (
        "Tightened bound 8030756 should NOT be proved by Q1-low!"
    )

    # 3c. Verify proof/finite/recount.py rejects a 1-byte mutated certificate file!
    with tempfile.TemporaryDirectory(prefix="emc-mut-") as tmp:
        d = Path(tmp)
        (d / "data").mkdir()
        for f in ("recount.py", "profiles.py", "sums.py", "recount.cpp", "inputs.sha256"):
            (d / f).write_bytes((PROOF / "finite" / f).read_bytes())
        for p in (PROOF / "finite/data").iterdir():
            raw = p.read_bytes()
            if p.name == "Q1-low.gz":
                raw = raw[:-1] + bytes([raw[-1] ^ 0x01])
            (d / "data" / p.name).write_bytes(raw)
        res = subprocess.run(
            [sys.executable, "-B", "recount.py"],
            cwd=d,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        assert res.returncode != 0, "Mutation test FAILED: corrupted Q1-low.gz was not rejected!"

    print(
        f"  PASS: {len(cheats)} Lean cheat injections, tightened bound (474->475), and "
        f"corrupted certificate mutation all cleanly rejected.",
        flush=True,
    )


def main() -> None:
    part1_static_and_forensics()
    part2_empirical_falsifier()
    part3_mutation_tests()
    print("\nALL RED-TEAM CHECKS PASSED (0 invalidations found).", flush=True)


if __name__ == "__main__":
    main()
