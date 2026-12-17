# License Scope and Third-Party Notices

Original software in this repository—including the original eight-set and
higher-rank Lean 4 proof modules, Python and C++ verification/red-team
scripts, CI scripts and workflows, and `Dockerfile`—is licensed under the
[MIT License](LICENSE).

Original manuscripts (`paper/main.typ`, `paper/main.pdf`,
`paper/structural/note.typ`, `paper/structural/note.pdf`), original
documentation, and original standalone certificate data and numerical
evidence (`proof/finite/data/`, `proof/finite/results.txt`,
`proof/evidence/`) are licensed under
[CC BY 4.0](LICENSE-DATA) where applicable.

Third-party components retain their original copyrights and license terms,
recorded in [proof/MODULES.json](proof/MODULES.json) and preserved in
[proof/licenses/](proof/licenses/THIRD-PARTY-NOTICES.md):

## Six- and seven-set lower-rank proofs (Javi Lopez)

895 Lean modules in `proof/src/` (18 with compatibility edits for Lean
4.34.1) are drawn from
[Javilop/erdos-1020-six-sets](https://github.com/Javilop/erdos-1020-six-sets/tree/cecc1105fd6f865d55176f30244e2793e35e76ed)
at commit `cecc1105fd6f865d55176f30244e2793e35e76ed`, Copyright (c) 2026
Javi Lopez. Their upstream [MIT License](proof/licenses/LICENSE),
[CC BY 4.0 notice](proof/licenses/LICENSE-DATA), and
[third-party notices](proof/licenses/THIRD-PARTY-NOTICES.md) are preserved.

## Prior work on lower ranks (credit only)

The bundled `four_maximum` theorem covers `3 ≤ r ≤ 8` for `k = 4`:
- **Three-sets (`r = 3`):** settled for all `n` by Peter Frankl (*Discrete Appl. Math.* 216 (2017), 562–581, building on Frankl–Rödl–Ruciński 2012 and Łuczak–Mieczkowska 2014).
- **Four-sets (`r = 4, k = 4`):** Open Math Agents ([PR 252876](https://github.com/lefttosolve2/open-math-agents/pull/252876)) and Javi Lopez Theorem 1 (an unrefereed Sept. 2026 claim by Babanskyy also targets `r = 4` for all `k`).
- **Five-sets (`r = 5, k = 4`):** settled earlier—both the ordinary maximum with extremal classification and the uncovered maximum for `n ≥ 20`—by [Henry Chan Jung](https://doi.org/10.5281/zenodo.25082789) (11 December 2026). Javi Lopez also credits two contributions by jaredsaintaubin to Open Math Agents ([252876](https://github.com/lefttosolve2/open-math-agents/pull/252876), [253987](https://github.com/lefttosolve2/open-math-agents/pull/253987)) for the ordinary bound.

The Lean proofs for `r ≤ 7` in `proof/src/` come from Javi Lopez's repository, not from these sources.

## Left-compression lemmas (Daniel-Antoniu Bence-Muk)

The left-compression lemmas adapted via Javi Lopez's repository originate
from [bence-muk/erdos-matching-k3](https://github.com/bence-muk/erdos-matching-k3/blob/ba22d9910ec26a587a12d1aea72563448c012127/lean/LeanVerifier/Solved/Erdos1020R4K3.lean)
at commit `ba22d9910ec26a587a12d1aea72563448c012127`. The upstream
[MIT License and copyright notice](proof/licenses/formal/LICENCIA-Bence-Muk.txt)
are preserved.

## Formal Conjectures definitions (Google DeepMind)

[proof/src/FCDefinitions.lean](proof/src/FCDefinitions.lean) excerpts three
definitions—and [review/Check1020.lean](review/Check1020.lean) adapts the
statement binders—from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Copyright 2026 The
Formal Conjectures Authors, licensed under the
[Apache License 2.0](proof/licenses/formal/LICENCIA-Formal-Conjectures.txt).
The upstream statement is reproduced only for compatibility checking and no
open conjecture is imported as an axiom.

## Toolchain and external libraries

Lean 4.34.1 and Mathlib (`d13f23b723b8a846827a245b89c10fc7d3f11612`) are
obtained separately under their own licenses (Apache License 2.0).
