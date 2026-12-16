# Review copy for the eight-set result

This is a private draft prepared on 16 December 2026. A local Git commit identifies the sources. The ZIP filename contains its first twelve hexadecimal characters. Public release, authorship, the license for original work and any novelty claim remain undecided.

## Checks included in the repository

- **Mathematical statement.** [ExactStatement.lean](proof/src/ExactStatement.lean) gives the maximum, attainment, equality and restricted problem in ordinary finite-set notation. [Claims.lean](proof/tests/Claims.lean) imports the result as a user would. It tests the general statement, the five populations 7, 8, 31, 32 and 33, the form of all maximizers above 32, the deficit at 33 and the restricted value 15,895,485 at 36.
- **Proof record.** The [build inventory](proof/evidence/results.json) covers all 2,106 local modules, with 1,042 axiom reports and one deprecation warning in an upstream file. The [declaration audit](proof/evidence/declarations.txt) checks all local declarations and separately follows proof terms from the final module. The only axioms reached were propositional extensionality, classical choice and quotient soundness.
- **Arithmetic.** The [independent enumeration](proof/finite/README.md) recomputes 1,012 projections on 515,459,440 inputs and checks the 512,826 weighted rows. It shares the certificate data with Lean. The [paper check](scripts/check_paper.py) reconstructs the block profiles separately, checks the two pivot vectors, cutoffs, signed branch totals and rounding, then recomputes the 34 entries in the induction across ranks four to eight. It checks selected numerical claims in the manuscript source. Mathematical review of the prose is still necessary.
- **Failure cases.** The [regression tests](proof/tests/test_verifier.py) exercise invalid dependencies, stale records, source changes, unexpected axioms, missing reports and misleading replay text.

## What was rerun for this edition

The release test used a separate work directory. It checked the source and dependency records against the actual objects, reused 2,024 validated modules and rebuilt and replayed 82 modules including both rank transfers and the final statements. All 82 compiled objects, build logs and replay logs matched the original hashes. The proof snapshot passed source comparisons with the pinned López and Formal Conjectures files. A separate clean extraction passed a from-scratch compile and empty-environment replay of the small reference-definition target.

The full development has individual module replays. The empty-environment replay of the entire import graph has no completion receipt in this edition. The strict record check below therefore fails intentionally. The release rehearsal and the original computation ran on the same machine. Reproduction by an independent person and external mathematical review remain open.

## Check a copy

From the repository or extracted archive root, use Python 3.10 or later on a POSIX host.

```sh
python3 -B proof/verify.py --check
python3 -B proof/tests/test_verifier.py
python3 -B scripts/check_paper.py
python3 -B proof/finite/recount.py
```

The last command needs a C++17 compiler. The [proof guide](proof/README.md) explains how to rebuild in Lean and the [paper guide](paper/README.md) explains how to rebuild the PDF. To require an enclosed receipt covering the full replay from an empty environment, run the following separately.

```sh
python3 -B proof/verify.py --check --require-fresh-record
```

## Make a private release candidate

Use a clean Git checkout for packaging. No remote or GitHub account is required. This command archives the current commit into a temporary directory, extracts it, checks the documents, manifest, proof records, paper arithmetic and regression tests, then runs the full integer recount. It compares the result byte for byte with the recorded output. Only a passing archive and its SHA-256 file move to `dist/`.

```sh
python3 -B scripts/release.py
(cd dist && shasum -a 256 -c *.zip.sha256)
```

To also run Lean from the extracted archive, add `--mathlib /path/to/mathlib4 --work /path/to/new-build --jobs 2 --fresh`. A full build takes many hours. The `--resume` option revalidates an existing trusted local work directory. A successful new build does not alter the evidence inside the Git commit.

The independent reviewer should compare the paper’s hypotheses against the formal statements, check the six-case split and the attribution of the lower-rank results, and rebuild from an unused directory. Report the Git revision, toolchain, first failing command and log if anything differs.
