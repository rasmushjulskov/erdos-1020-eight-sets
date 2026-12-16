#!/usr/bin/env python3
"""Independent 'Stranger's Challenge' harness against upstream Formal Conjectures.

Verifies the exact upstream definitions and conjecture formula from
google-deepmind/formal-conjectures at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
generates an independent Lean challenge file that uses ONLY `EightFiniteSets.maximum`
and `EightFiniteSets.four_maximum` (never importing or referencing `FCDefinitions`
or `EightSolution.erdos_1020_8_4`), and optionally compiles + kernel-replays it
against a completed local build directory (`--work`).
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "proof"

FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
FC_FILES = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean": (
        "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a"
    ),
    "FormalConjectures/ErdosProblems/1020.lean": (
        "477ea4a01b6644e5927875c802603c8d18bbb6b0571790a03b8e3f3d0ef32957"
    ),
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def fetch_upstream(rel: str, expected_sha: str, checkout: Path | None) -> str:
    if checkout is not None:
        path = checkout / rel
        if not path.is_file():
            path = checkout / Path(rel).name
        data = path.read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{FC_REV}/{rel}"
        data = urllib.request.urlopen(url, timeout=60).read()
    actual = hashlib.sha256(data).hexdigest()
    if actual != expected_sha:
        raise ValueError(f"Upstream SHA-256 mismatch for {rel}: got {actual}, expected {expected_sha}")
    return data.decode("utf-8")


def extract_decl(text: str, prefix: str) -> str:
    if "\n" + prefix not in text:
        raise ValueError(f"Missing declaration starting with {prefix!r}")
    return prefix + text.split("\n" + prefix, 1)[1].split("\n\n", 1)[0]


def render_challenge_lean(finite_src: str, prob_src: str) -> str:
    """Build an independent consumer challenge directly from upstream Formal Conjectures text."""
    has_match = extract_decl(finite_src, "def HasHypergraphMatching ")
    ext_num = extract_decl(finite_src, "noncomputable def extremalNumber ")
    f_def = extract_decl(prob_src, "noncomputable def f ")
    expected_stmt = (
        "f n r k = max ((r * k - 1).choose r)\n"
        "      (n.choose r - (n - k + 1).choose r)"
    )
    if expected_stmt not in prob_src:
        raise ValueError("Upstream 1020.lean theorem statement did not match expected formula")

    # Indent extracted bodies into an isolated namespace so they cannot collide with
    # FCDefinitions and must be proved purely from Mathlib-only EightFiniteSets theorems.
    return f"""import ExactStatement

/-!
Independent Stranger's Challenge generated directly from upstream
google-deepmind/formal-conjectures@{FC_REV}.
This file NEVER references `FCDefinitions`, `Erdos1020.f`, or `EightSolution`.
It re-states the upstream definitions in a fresh namespace and bridges directly
to the Mathlib-only theorems `EightFiniteSets.maximum` and `EightFiniteSets.four_maximum`.
-/
namespace IndependentChallenge

section UpstreamDefs
variable {{V : Type*}} [DecidableEq V]

{has_match}

open scoped Classical in
{ext_num}

noncomputable def f (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ HasHypergraphMatching H k
end UpstreamDefs

private theorem sup_eq_of_isGreatest {{n r k m : ℕ}}
    (h : IsGreatest {{b : ℕ | ∃ F : Finset (Finset (Fin n)),
      (∀ a ∈ F, a.card = r) ∧
      ¬ (∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = k ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧
      F.card = b}} m) :
    f n r k = m := by
  classical
  unfold f
  generalize hp : (fun H : Finset (Finset (Fin n)) => ¬ HasHypergraphMatching H k) = P
  unfold extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    obtain ⟨hsub, hP⟩ := Finset.mem_filter.mp hF
    rw [← hp] at hP
    refine h.2 ⟨F, ?_, hP, rfl⟩
    intro a ha
    exact (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hsub ha)).2
  · obtain ⟨F, hu, hf, rfl⟩ := h.1
    apply Finset.le_sup (f := Finset.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ a, hu a ha⟩, ?_⟩
    rw [← hp]
    exact hf

private theorem choose_star_dominates {{r n : ℕ}} (hr : 3 ≤ r) (hr8 : r ≤ 8) (hn : 4 * r + 1 ≤ n) :
    (4 * r - 1).choose r ≤ n.choose r - (n - 3).choose r := by
  induction n, hn using Nat.le_induction with
  | base =>
    interval_cases r <;> decide +kernel
  | succ k hk ih =>
    have h1 : k + 1 - 3 = (k - 3) + 1 := by omega
    have h2 : r = (r - 1) + 1 := by omega
    rw [h1]
    conv_rhs => rw [h2, Nat.choose_succ_succ' k (r - 1), Nat.choose_succ_succ' (k - 3) (r - 1)]
    have hle : (k - 3).choose (r - 1) ≤ k.choose (r - 1) :=
      Nat.choose_le_choose (r - 1) (Nat.sub_le k 3)
    have hle2 : (k - 3).choose r ≤ k.choose r :=
      Nat.choose_le_choose r (Nat.sub_le k 3)
    rw [← h2]
    omega

/-- Exact upstream `erdos_1020` formula for r = 8, k = 4 proved directly from `EightFiniteSets.maximum`. -/
theorem erdos_1020_r8_k4 (n : ℕ) (hn : 8 * 4 - 1 ≤ n) :
    f n 8 4 = max ((8 * 4 - 1).choose 8) (n.choose 8 - (n - 4 + 1).choose 8) := by
  rw [sup_eq_of_isGreatest (EightFiniteSets.maximum n)]
  by_cases h33 : 33 ≤ n
  · have h31 : ¬ n ≤ 31 := by omega
    have h32 : n ≠ 32 := by omega
    have hsub : n - 4 + 1 = n - 3 := by omega
    rw [ite_eq_right h31, ite_eq_right h32, hsub, max_eq_right (choose_star_dominates (r := 8) (by decide) (by decide) h33)]
  · have hcases : n = 31 ∨ n = 32 := by omega
    rcases hcases with rfl | rfl <;> decide +kernel

/-- Exact upstream `erdos_1020` formula for ALL 3 ≤ r ≤ 8, k = 4 proved directly from `EightFiniteSets.four_maximum`. -/
theorem erdos_1020_k4_through_8 (r : ℕ) (hr : 3 ≤ r) (hr8 : r ≤ 8) (n : ℕ) (hn : r * 4 - 1 ≤ n) :
    f n r 4 = max ((r * 4 - 1).choose r) (n.choose r - (n - 4 + 1).choose r) := by
  rw [sup_eq_of_isGreatest (EightFiniteSets.four_maximum r n hr hr8)]
  have hmul : r * 4 = 4 * r := Nat.mul_comm r 4
  rw [hmul] at hn ⊢
  by_cases hgt : 4 * r + 1 ≤ n
  · have hlt : ¬ n < 4 * r := by omega
    have heq : n ≠ 4 * r := by omega
    have hsub : n - 4 + 1 = n - 3 := by omega
    rw [ite_eq_right hlt, ite_eq_right heq, hsub, max_eq_right (choose_star_dominates hr hr8 hgt)]
  · have hcases : n = 4 * r - 1 ∨ n = 4 * r := by omega
    rcases hcases with rfl | rfl
    · have hlt : 4 * r - 1 < 4 * r := by omega
      rw [ite_eq_left hlt]
      symm
      apply max_eq_left
      exact Nat.sub_le _ _
    · have hlt : ¬ 4 * r < 4 * r := Nat.lt_irrefl _
      rw [ite_eq_right hlt, ite_eq_left rfl]
      symm
      apply max_eq_left
      interval_cases r <;> decide +kernel

#print axioms erdos_1020_r8_k4
#print axioms erdos_1020_k4_through_8
end IndependentChallenge
"""


def compile_and_replay(lean_src: str, mathlib: Path, work: Path, lean_bin: Path | None = None) -> None:
    obj_dir = work / "objects"
    if not (obj_dir / "ExactStatement.olean").is_file():
        raise ValueError(
            f"Expected compiled ExactStatement.olean in {obj_dir}\n"
            "Pass your actual completed proof/verify.py --work directory (not a placeholder path)."
        )

    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    if lean_bin is not None:
        env["PATH"] = str(lean_bin.resolve()) + os.pathsep + env.get("PATH", "")
    lean_exe = str((lean_bin.resolve() / "lean") if lean_bin is not None else "lean")
    prefix = Path(subprocess.check_output([lean_exe, "--print-prefix"], cwd=PROOF, env=env, text=True).strip()).resolve()
    lean = str(prefix / "bin" / "lean")
    checker = str(prefix / "bin" / "leanchecker")
    lake_path = subprocess.check_output(
        [str(prefix / "bin" / "lake"), "env", "printenv", "LEAN_PATH"],
        cwd=mathlib,
        env=env,
        text=True,
    ).strip()
    dirs = [(mathlib / p).resolve() for p in lake_path.split(os.pathsep) if p]

    with tempfile.TemporaryDirectory(prefix="fc-challenge-") as tmp:
        tdir = Path(tmp)
        src_file = tdir / "Challenge1020.lean"
        olean_file = tdir / "Challenge1020.olean"
        src_file.write_text(lean_src, encoding="utf-8")
        env["LEAN_PATH"] = os.pathsep.join(map(str, [tdir, obj_dir] + dirs))

        print("Compiling Challenge1020.lean against ExactStatement.olean...", flush=True)
        res = subprocess.run(
            [lean, "-j1", "-M6400", "-s131072", "-o", str(olean_file), str(src_file)],
            cwd=tdir,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        print(res.stdout, end="", flush=True)
        if res.returncode != 0:
            raise SystemExit(f"Challenge compilation failed (exit {res.returncode})")
        if "warning:" in res.stdout.lower() or "sorry" in res.stdout.lower():
            raise ValueError(f"Unexpected warning or sorry in challenge output:\n{res.stdout}")

        for thm in ("IndependentChallenge.erdos_1020_r8_k4", "IndependentChallenge.erdos_1020_k4_through_8"):
            marker = f"'{thm}' depends on axioms:"
            if marker not in res.stdout:
                raise ValueError(f"Missing axiom report for {thm}")
            line = next(l for l in res.stdout.splitlines() if marker in l)
            axs = {x.strip() for x in line.split("[", 1)[1].split("]", 1)[0].split(",") if x.strip()}
            if not (axs <= ALLOWED_AXIOMS):
                raise ValueError(f"Disallowed axioms for {thm}: {axs - ALLOWED_AXIOMS}")

        print("Replaying Challenge1020 with leanchecker...", flush=True)
        rep = subprocess.run(
            [checker, "-v", "Challenge1020"],
            cwd=tdir,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if rep.returncode != 0 or rep.stdout.strip() != "replaying Challenge1020":
            raise SystemExit(f"Challenge replay failed:\n{rep.stdout}")
        print("PASS: Independent upstream Formal Conjectures challenge compiled and replayed with standard axioms only.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal-conjectures", type=Path, help="optional local checkout of google-deepmind/formal-conjectures")
    parser.add_argument("--write", type=Path, help="optional path to write generated Challenge1020.lean")
    parser.add_argument("--run", action="store_true", help="compile and kernel-replay against built --work and --mathlib")
    parser.add_argument("--mathlib", type=Path, help="pinned Mathlib4 checkout (required with --run)")
    parser.add_argument("--work", type=Path, help="completed proof/verify.py --work directory (required with --run)")
    parser.add_argument("--lean-bin", type=Path, help="optional directory containing lean/lake/leanchecker binaries")
    args = parser.parse_args()

    finite_src = fetch_upstream(
        "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean",
        FC_FILES["FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean"],
        args.formal_conjectures,
    )
    prob_src = fetch_upstream(
        "FormalConjectures/ErdosProblems/1020.lean",
        FC_FILES["FormalConjectures/ErdosProblems/1020.lean"],
        args.formal_conjectures,
    )
    lean_src = render_challenge_lean(finite_src, prob_src)
    print(f"Verified upstream google-deepmind/formal-conjectures@{FC_REV} (SHA-256 exact match).")
    if args.write:
        args.write.write_text(lean_src, encoding="utf-8")
        print(f"Wrote independent challenge file to {args.write}")
    if args.run:
        if not (args.mathlib and args.work):
            raise SystemExit("--run requires both --mathlib and --work")
        compile_and_replay(lean_src, args.mathlib.resolve(), args.work.resolve(), args.lean_bin)
    else:
        print(
            "Challenge specification ready. After your full Lean rebuild finishes, run:\n"
            "  python3 -B scripts/upstream_challenge.py --run --mathlib /path/to/mathlib4 --work /path/to/work"
        )


if __name__ == "__main__":
    main()
