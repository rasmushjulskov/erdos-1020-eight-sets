# Eight-sets without four pairwise disjoint members

**Preprint · External peer review pending · Erdős matching conjecture, r = 8 and k = 4**

[Read the paper](paper/main.pdf) · [Reading guide](paper/REVIEW.md) · [Structural note](paper/structural/note.pdf) · [Lean statements](proof/src/ExactStatement.lean) · [Verification guide](VERIFYING.md) · [Proof build guide](proof/README.md) · [Release checks](REVIEW.md)

Let a family consist of distinct eight-element subsets of an n-element set. Suppose it contains no four pairwise disjoint members. The table gives its largest possible size and every family attaining that size. Here C(n,r) is the binomial coefficient.

| Points | Maximum | All maximizing families |
| --- | --- | --- |
| n ≤ 31 | C(n,8) | All eight-sets |
| n = 32 | C(31,8) | All eight-sets avoiding one fixed point |
| n ≥ 33 | C(n,8) − C(n−3,8) | All eight-sets meeting a fixed triple |

At **33 points** the maximum is **8,031,231**. If no triple meets every member, the family has at most **8,030,757** members. The proof gives a gap of at least 474 in that case. It does not assert that 474 is the exact gap.

At **36 points and above**, the exact maximum under the additional restriction that no triple meets every member is C(n,8) − C(n−3,8) + 1 − C(n−11,7). The [formal classification](proof/src/ExactStatement.lean) also describes the maximizing families under this restriction.

## Crossover and classical bounds

For eight-sets with matching number at most s = 3 (no four pairwise disjoint members), the clique size is K = C(31,8) = 7,888,725 and the triple-star size is B(n) = C(n,8) − C(n−3,8). At n = 32, B(32) = 6,226,155 < K; at n = 33, B(33) = 8,031,231 exceeds K by 142,506 and stays ahead thereafter.

| Problem (r = 8, k = 4) | Previously covered explicit range | Range settled in this repository |
| --- | --- | --- |
| Unrestricted maximum & equality | n = 32 (bound: Kleitman 1968; equality proved directly here); n ≥ 53 (bound: Frankl 2013, 7r − 3) | **33 ≤ n ≤ 52** (closes all n with equality) |
| Uncovered maximum & equality (no 3-point cover) | n ≥ 224 (Frankl–Kupavskii JCTB 2019, Thm. 3, (s + max{25, 2s+2})r for ν = 3; earlier non-sharp gap from n ≥ 60 in JLMS 2017, Thm. 5; n > 3072 in Bollobás–Daykin–Erdős 1976) | **36 ≤ n ≤ 223** (confirms Frankl–Kupavskii Conj. 3 with equality, ν ≤ 3 & counts; bounds at 33–35) |

Recent general preprints cover broad asymptotic regimes: for k = 4, Iarovikova et al. ([arXiv:2612.23446](https://arxiv.org/abs/2612.23446), Theorem 70, in addition to Theorem 1 for n ≥ n₀) settle all n ≥ 4r once r ≥ k₀(4) for a non-explicit cutoff k₀(4), and Ling ([arXiv:2612.27190](https://arxiv.org/abs/2612.27190), Corollary 1.5) gives an explicit threshold r + k ≥ 2⁴⁵ (so r ≥ 2⁴⁵ − 4 at k = 4). Chi–Sun–Wang ([arXiv:2610.16203](https://arxiv.org/abs/2610.16203)) and Wen–Lv ([arXiv:2612.23585](https://arxiv.org/abs/2612.23585), Theorem 1.1) require sufficiently large matching number s and do not reach s = 3. No explicit prior result reaches r ≤ 38 below Frankl's 7r − 3 (or below 28r in the uncovered problem).

The Lean theorem `four_maximum` covers 3 ≤ r ≤ 8 for k = 4, building on lower-rank results: r = 3 was settled for all n by Frankl (*Discrete Appl. Math.* 216, 2017; building on Frankl–Rödl–Ruciński 2012 and Łuczak–Mieczkowska 2014); r = 4 (k = 4) appears in Open Math Agents ([PR 252876](https://github.com/lefttosolve2/open-math-agents/pull/252876)) and López Theorem 1 (an unrefereed Sept. 2026 claim by Babanskyy also targets r = 4 for all k); r = 5 (k = 4) was settled earlier—both the ordinary maximum with extremal classification and the uncovered maximum for n ≥ 20—by [Henry Chan Jung](https://doi.org/10.5281/zenodo.25082789) (11 December 2026), with López also crediting Open Math Agents ([252876](https://github.com/lefttosolve2/open-math-agents/pull/252876), [253987](https://github.com/lefttosolve2/open-math-agents/pull/253987)) by jaredsaintaubin for the ordinary bound; and r = 6, 7 are from López (15 December 2026). The Lean proofs for r ≤ 7 in `proof/src/` come from López's repository.

## Additional higher-rank theorems in Lean

Beyond the eight-set manuscript, the compiled Lean development ([ExactStatement.lean](proof/src/ExactStatement.lean), [FourCases.lean](proof/src/FourCases.lean), [HigherCases.lean](proof/src/HigherCases.lean)) also establishes k = 4 results for higher uniformities using only the standard axioms:

- **Rank 9 (all n ≠ 37, 38):** `EightFiniteSets.nine_maximum` and `nine_equality` prove the triple-star maximum and uniqueness for every n ≥ 39 (improving Frankl's 2013 threshold n ≥ 60 by 21 points), `nine_bounds` gives explicit upper bounds at the two remaining populations (`73,628,232` at n = 37 and `93,302,284` at n = 38), `nine_reduction` / `test_thirty_eight` isolate the remaining finite obstructions, and `nine_restricted` / `nine_restricted_equality` / `nine_counts` settle the uncovered problem for every n ≥ 42 (vs. n ≥ 252 in Frankl–Kupavskii JCTB 2019, Thm. 3).
- **Ranks 9 through 38:** `Erdos1020.higher_stars`, `higher_mixed` and `higher_counts` prove explicit starting thresholds for the unrestricted star bound (starting at `ordinaryStart r`, e.g. n ≥ 39 for r = 9, n ≥ 45 for r = 10, n ≥ 52 for r = 11, up to n ≥ 261 for r = 38, strictly below Frankl's 7r − 3 throughout) and the uncovered Hilton–Milner bound with equality and counts (starting at `restrictedStart r`, e.g. n ≥ 42 for r = 9, n ≥ 48 for r = 10, n ≥ 55 for r = 11, up to n ≥ 269 for r = 38, vs. 28r in Frankl–Kupavskii JCTB 2019). These explicit thresholds complement the non-explicit large-r result of Iarovikova et al. (Thm. 70) and Ling's r ≥ 2⁴⁵ − 4 cutoff.

These higher-rank theorems are formally proved in Lean and verified by the same axiom audit, though the current prose draft in [paper/main.pdf](paper/main.pdf) covers rank eight only. A separate partial research note ([paper/structural/note.pdf](paper/structural/note.pdf), checked by [paper/structural/check.py](paper/structural/check.py)) derives certificate-free structural obstructions on 33 points.

## Check the result

On a POSIX host with Python 3.10 or later, run the single-command reviewer audit from the repository root:

```sh
python3 -B review/check.py
```

Add `--offline` to skip the Formal Conjectures upstream comparisons, `--red-team` to run the adversarial static scanner, empirical 6-branch C++17 falsifier and mutation tests ([scripts/red_team.py](scripts/red_team.py)), or `--recount` (requires a C++17 compiler) to also run the independent integer recount of all 515,459,440 projection inputs and 512,826 weighted rows. See [VERIFYING.md](VERIFYING.md) and [Dockerfile](Dockerfile) for clean-room Linux verification and the independent upstream challenge ([scripts/upstream_challenge.py](scripts/upstream_challenge.py)). The individual scripts remain callable directly:

```sh
python3 -B proof/verify.py --check
python3 -B proof/tests/test_verifier.py
python3 -B scripts/check_paper.py
python3 -B paper/structural/check.py
python3 -B scripts/red_team.py
python3 -B ci/lean_ci.py plan
```

To verify all 2,106 Lean modules from source in a single clean GitHub Actions run — including per-module `leanchecker` replay, the [Formal Conjectures statement bridge](review/Check1020.lean), and the [tampered-boundary negative controls](review/negative/tamper_33.lean) — trigger [the Lean verification workflow](.github/workflows/lean.yml) (`workflow_dispatch`). The empty-environment `leanchecker --fresh -v ExactStatement` replay is a separate opt-in job, because it is expected to exceed the 6-hour limit on GitHub-hosted runners; see [VERIFYING.md](VERIFYING.md#2-public-from-source-github-actions-verification). For local builds, follow the [Lean instructions](proof/README.md#rebuild-the-proof).

## Scope and credit

This paper covers the eight-set case of [Erdős problem 1020](https://www.erdosproblems.com/1020). The complete import graph includes supporting results at other set sizes. The general conjecture remains outside the scope of this release.

The proof uses [Javi López’s work](https://github.com/Javilop/erdos-1020-six-sets/tree/cecc1105fd6f865d55176f30244e2793e35e76ed) for six- and seven-sets. The [two rank bounds](proof/src/CertifiedRanks.lean) are proved in this source tree. [The concluding theorem](proof/src/EightSolution.lean) applies them and uses the [Formal Conjectures convention](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean). See [provenance and licenses](proof/README.md#sources-and-licenses) and [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md).

This work is by Rasmus Hjulskov. No claim of historical priority is made. Original software and Lean proofs are licensed under [MIT](LICENSE); original manuscripts, documentation and certificate data are licensed under [CC BY 4.0](LICENSE-DATA). Citation metadata are provided in [CITATION.cff](CITATION.cff). OpenAI Codex was used for proof development, computations, formalization, testing and manuscript preparation. External peer review is pending.
