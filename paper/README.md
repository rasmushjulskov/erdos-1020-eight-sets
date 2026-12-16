# Eight-sets with no four pairwise disjoint members

[Read the preprint](main.pdf) or open the [Typst source](main.typ). The paper treats uniformity eight and a forbidden matching of size four. The restricted maximum is exact for at least 36 points. Section 2 gives the bounds proved for 33, 34 and 35 points.

A separate partial research note in [structural/note.pdf](structural/note.pdf) ([Typst source](structural/note.typ), exact-rational checker [structural/check.py](structural/check.py)) derives certificate-free structural obstructions on 33 points.

## Reproduce the PDF

Run the commands from the repository root. The reference build used Python 3.12 and the `typst` Python package at version 0.15.2. The embedded compiler identifies itself as Typst 0.15.1 in the PDF metadata. The build uses bundled fonts, a fixed timestamp and no external Typst packages.

```sh
python3 -m venv paper/.venv
paper/.venv/bin/python -m pip install typst==0.15.2
paper/.venv/bin/python -B - <<'PY'
from pathlib import Path
import typst

pdf, warnings = typst.compile_with_warnings(
    "paper/main.typ", ignore_system_fonts=True, timestamp=0
)
if warnings:
    raise SystemExit([str(warning) for warning in warnings])
target = Path("paper/main.pdf")
if pdf != target.read_bytes():
    raise SystemExit("Rebuilt PDF differs from the checked-in copy")
print("Rebuilt PDF matches the checked-in copy byte for byte")
PY
```

To regenerate the file after editing the source, run the following command and inspect the resulting pages. The reference copy has 17 A4 pages. The worked projection continues Section 7 on page 8.

```sh
paper/.venv/bin/python -B - <<'PY'
import typst

typst.compile("paper/main.typ", output="paper/main.pdf",
              ignore_system_fonts=True, timestamp=0)
PY
```

## Verify the arithmetic and proof record

These checks use the Python standard library. Run them from the repository root.

```sh
python3 -B scripts/check_paper.py
python3 -B paper/check_projection.py
python3 -B proof/verify.py --check
```

The [paper checker](../scripts/check_paper.py) enumerates the 18,729 profiles and checks the pivots, six branch bounds, signed totals, gaps and 34 induction entries against the manuscript source. The [proof verifier](../proof/verify.py) checks file hashes, the import graph and recorded build and replay evidence. It reports separately whether a fresh replay record is present.

To recompute the rows with a C++17 compiler and Python, run `python3 -B proof/finite/recount.py`. Compare the output with [the recorded totals](../proof/finite/results.txt). The [recount](../proof/finite/README.md) shares the coefficient lists and assumes the two lower-rank bounds. For a new Lean build and kernel replay, follow [the proof instructions](../proof/README.md#rebuild-the-proof). Each check has a different scope. The mathematical exposition and its correspondence to the formal statements still require human review.

## Review the proof

The manuscript has not undergone external peer review. The [claim-by-claim guide](REVIEW.md) traces the hypotheses, the six cases and the equality arguments. The [worked example checker](check_projection.py) uses the Python standard library to count all 177,100 lifts for the first two-group deletion row of Q1 low. It compares all 2,035 nonzero entries, the multiplier and the extra term with the Lean literals.

[CheckPaper.lean](CheckPaper.lean) imports the completed proof, assembles the six cases with their lower ranks supplied, applies the tight branch with its integer cutoff, and checks Lemma 4, Theorem 2 and the three deficit intervals. It prints the axiom lists of the main conclusions. It is separate from the 2,106-module proof graph.

After a [full build](../proof/README.md#rebuild-the-proof), run the following in a POSIX shell from the repository root with the same Lean toolchain. The paths assume the layout in the proof guide. Adjust them if the build used different directories.

```sh
(
  set -eu
  mathlib="$PWD/../emc-mathlib4"
  objects="$PWD/proof/.verify/full/objects"
  test -f "$objects/ExactStatement.olean"
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  unset LEAN_PATH LEAN_SRC_PATH
  export ELAN_TOOLCHAIN="$(cat proof/lean-toolchain)"
  deps=$(cd "$mathlib" && lake env printenv LEAN_PATH)
  export LEAN_PATH="$tmp:$objects:$deps"
  cd paper
  lean -j1 -M5500 -s131072 -o "$tmp/CheckPaper.olean" CheckPaper.lean
  leanchecker -v CheckPaper
)
```

All eleven reports should list only `propext`, `Classical.choice` and `Quot.sound`. This last replay checks the reader file against the imported proof. The full empty-environment replay is a separate step in the proof guide.

## Locate a claim

| Paper | Formal source |
| --- | --- |
| Theorems 1 and 2, all sizes and the strict gap | [ExactStatement](../proof/src/ExactStatement.lean), [EightSolution](../proof/src/EightSolution.lean) |
| Sections 4–9, lower ranks and six branches | [CertifiedRanks](../proof/src/CertifiedRanks.lean), [SixLeaves](../proof/src/SixLeaves.lean), [RankReduction](../proof/src/RankReduction.lean) |
| Sections 10–12, recurrence and numerical allowances | [ExteriorStep](../proof/src/ExteriorStep.lean), [MarkedStep](../proof/src/MarkedStep.lean), [PriceSteps](../proof/src/PriceSteps.lean), [ExteriorTable](../proof/src/ExteriorTable.lean) |
| Theorem 3 and Section 13, restricted equality and counts | [RestrictedEight](../proof/src/RestrictedEight.lean), [HybridCount](../proof/src/HybridCount.lean), [ExactStatement](../proof/src/ExactStatement.lean) |

The paper numbers points starting at one. Lean uses `Fin n` starting at zero. The profile indices in the paper and the recount both start at zero. For source revisions and credit, see Sections 14–15 and the [dependency inventory](../proof/MODULES.json).
