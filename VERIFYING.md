# Independent Verification & Red-Team Guide

This guide is for an external reviewer trying to **debunk, audit, or independently reproduce** the formal proof of the $(r = 8, k = 4)$ case of Erdős Problem #1020.

Every layer below reduces what you have to trust, moving from fast offline/empirical checks up to a full clean-room Lean kernel replay and independent upstream challenge.

---

## 1. Fast Local Audit (~1 minute, no Lean required)

Requires Python 3.10+ and a C++17 compiler (`c++`). Run from the repository root:

```sh
# 1. Manifest, full-file import closure, recorded logs, and declaration-audit check
python3 -B proof/verify.py --check

# 2. Verifier regression tests (rejects tampering, late imports, bad axioms, stale deps)
python3 -B proof/tests/test_verifier.py

# 3. Independent adversarial red-team suite:
#    - Deep static scan of all 2,106 Lean files + Claims.lean (0 sorry/axiom/native_decide/unsafe/shadowing)
#    - Clean-room C++17 empirical falsifier across ALL 6 proof branches (P1/Q1/Q0 x low/high)
#    - Direct simulation of concrete projection lifts on all 1,560,780 / 177,100 inputs
#    - Mutation tests (tightening 474 -> 475, injecting cheats, corrupting certificates)
python3 -B scripts/red_team.py

# 4. Full independent C++17 + exact-rational recount of all 515,459,440 lift inputs & 512,826 rows
python3 -B proof/finite/recount.py

# 5. Live SHA-256 comparison against upstream google-deepmind/formal-conjectures
python3 -B proof/tools/reference.py
python3 -B scripts/upstream_challenge.py
```

If you want to run the entire fast audit in one command (including paper tables, structural note arithmetic, CI shard plan, upstream Formal Conjectures verification, red-team suite and 515M-input C++17 recount):

```sh
python3 -B review/check.py --red-team --recount
python3 -B ci/lean_ci.py plan
```

---

## 2. Public From-Source GitHub Actions Verification

To audit a complete clean-room build of all 2,106 Lean modules without running ~47 CPU-hours locally, trigger [`.github/workflows/lean.yml`](.github/workflows/lean.yml) (`workflow_dispatch`) on GitHub Actions. It splits all 2,106 modules into 28 disjoint shards via [ci/lean_ci.py](ci/lean_ci.py), refuses prebuilt project objects, replays every module with `leanchecker -v`, and in the final `report` job runs `proof/tools/Declarations.lean`, `proof/tests/Claims.lean`, [review/Check1020.lean](review/Check1020.lean), [scripts/upstream_challenge.py](scripts/upstream_challenge.py) (`--run`), and three tampered-boundary negative controls in `review/negative/`.

A green run of these jobs means that every module was compiled and replayed against its imports. It does not include the empty-environment `leanchecker --fresh -v ExactStatement` replay. That replay is one single-threaded process, expected to exceed the 6-hour limit on GitHub-hosted jobs, so it has its own `fresh-replay` job that is skipped by default. To run it in the same workflow, enter the label of a self-hosted runner in the `fresh_runner` field when triggering the workflow. GitHub advises against attaching self-hosted runners to public repositories, so do this in a private fork or on a disposable machine. Otherwise run the replay locally as described in section 4.

---

## 3. One-Command Reproducible Linux Verification (Docker)

To eliminate host/platform effects (macOS vs Linux, preinstalled packages, hidden caches), use [Dockerfile](Dockerfile):

```sh
# Fast offline + red-team + 515M-input C++ recount in clean Ubuntu 24.04
docker build --target quick -t erdos1020-quick .
docker run --rm erdos1020-quick

# Full pinned Lean 4.34.1 + Mathlib cache image (runs smoke test by default)
docker build --target lean -t erdos1020-lean .
docker run --rm erdos1020-lean
```

---

## 4. Full Clean-Room Lean Rebuild & Empty-Environment Kernel Replay

Offline record checks (`verify.py --check`) verify recorded hashes; they do **not** run the Lean kernel. To independently prove every module from source and replay the entire transitive closure from an empty Lean environment (`leanchecker --fresh`):

```sh
# Host build (see proof/README.md for fetching pinned Lean 4.34.1 and Mathlib d13f23b7...)
python3 -B proof/verify.py --build \
  --mathlib /path/to/mathlib4 \
  --work /path/to/new-build \
  --jobs 4 \
  --fresh
```

Or inside the `erdos1020-lean` container with persistent build storage:

```sh
docker run --rm -v "$PWD/.verify-linux:/work" erdos1020-lean \
  python3 -B proof/verify.py --build \
    --mathlib /opt/mathlib4 \
    --work /work \
    --jobs 4 \
    --fresh
```

Allow substantial CPU time (~47 CPU-hours single-threaded across build + individual replay, plus the final `--fresh` pass) and several gigabytes of free disk space. You can interrupt and continue with `--resume`.

Once a full `--fresh` run completes and its receipt is archived in `proof/evidence/fresh.txt`, strict offline checking will also pass:

```sh
python3 -B proof/verify.py --check --require-fresh-record
```

---

## 5. Independent "Stranger's Challenge" Against Upstream Formal Conjectures

To eliminate any semantic gap between [FCDefinitions.lean](proof/src/FCDefinitions.lean) and upstream `google-deepmind/formal-conjectures` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`), run the challenge harness against your completed `--work` build directory:

```sh
python3 -B scripts/upstream_challenge.py \
  --run \
  --mathlib /path/to/mathlib4 \
  --work /path/to/new-build
```

This fetches the pinned upstream definitions from GitHub (verified by SHA-256), places them in a fresh namespace `IndependentChallenge`, imports **only** `ExactStatement`, and compiles + `leanchecker`-replays proofs of the upstream `erdos_1020` formula for both `(r = 8, k = 4)` and all `3 ≤ r ≤ 8, k = 4` directly from the Mathlib-only theorems `EightFiniteSets.maximum` and `EightFiniteSets.four_maximum` — checking that only `[propext, Classical.choice, Quot.sound]` are used.

---

## 6. Extra Paranoia for Publication-Grade Audits

For maximal assurance against kernel bugs or human prose errors:

1. **Upstream provenance check:** Clone `Javilop/erdos-1020-six-sets` at `cecc1105fd6f865d55176f30244e2793e35e76ed` and run:
   ```sh
   python3 -B proof/verify.py --sources --upstream /path/to/erdos-1020-six-sets
   ```
2. **Multi-kernel cross-checking:** After compiling `--work`, export the proof environment and run an independent clean-room Lean 4 kernel (e.g. `nanoda` in Rust via `leanprover/comparator`, or `lean4lean`) on the exported declarations — at minimum on the soundness/assembly core (`ExactStatement`, `EightSolution`, `Dual`, `Sound`, `BoxSound`, `RankTransfer`, `Erdos1020`) and ideally on the full closure on a high-memory Linux machine.
3. **Cross-version check:** Test rebuilding on a newer Lean 4 release (e.g., Lean 4.35+) on Linux x86_64 to rule out any version- or architecture-specific kernel artifact.
4. **Prose-to-Lean correspondence review:** Independently compare the statements and hypotheses in `paper/main.typ` against [ExactStatement.lean](proof/src/ExactStatement.lean) and [EightSolution.lean](proof/src/EightSolution.lean), especially the six-case split, the lower-rank attribution, and the restricted equality classification for $n \ge 36$.
