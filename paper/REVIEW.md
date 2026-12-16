# Reading the eight-set proof

[Preprint](main.pdf) · [Lean reader checks](CheckPaper.lean) · [Reproduction commands](README.md)

The paper concerns families of distinct eight-sets and forbids a matching of size four. The hardest step is Lemma 4. It has a finite certificate. The paper does not establish a certificate-free proof, the exact uncovered maximum at 33–35, or the general Erdős matching conjecture.

## Statements to compare

The [finite-set formulation](../proof/src/ExactStatement.lean) uses `Fin n` with labels starting at zero. Add one for the paper. A matching is a subfamily of four members that are pairwise disjoint. A covering triple meets every member. A deficit is measured down from the size of the full triple star, not down from the size of the whole layer of eight-sets.

| Claim | Lean declaration or proof | Point to check |
| --- | --- | --- |
| Theorem 1, all sizes | `EightFiniteSets.maximum`, `equality` | `IsGreatest` includes attainment. The three ranges are exhaustive, including the empty layer when n < 8. At 32 the omitted point is fixed across the family. |
| Conjecture formulation | [`Erdos1020.erdos_1020_8_4`](../proof/src/EightSolution.lean) | The chosen convention uses n ≥ 31. The all-sizes theorem has no such lower bound. The [upstream check](../scripts/upstream_challenge.py) extracts the definitions from the pinned revision. |
| Lemma 4, shifted families | [`PaperChecks.rows`, `limiting_branch`, `lemma_four`](CheckPaper.lean) | The shifted family has a member disjoint from the initial triple. The cap is 8,030,757. Neither lower rank remains a hypothesis. |
| Lemma 5 and Theorem 2 | [`EMC.Leaves.uncovered`](../proof/src/SixLeaves.lean), [`eight_uncovered_33`](../proof/src/EightSolution.lean), `EightFiniteSets.unique_triple_33` | A shift can create a cover. The transfer may add sets and never decreases size. At least 8,030,758 members force a unique cover. No conclusion of this kind is asserted at 8,030,757. |
| Section 2, deficit intervals | `EightFiniteSets.uncovered_boundary`, [`PaperChecks.deficit_table`](CheckPaper.lean) | The lower endpoints at 34 and 35 use [`Exterior.bound` and `starts`](../proof/src/RestrictedEight.lean). The upper endpoint at 33 comes from the clique on 31 points. |
| Theorem 3, n ≥ 36 | `EightFiniteSets.restricted`, `restricted_equality` | A pair, an outside point and an eight-set disjoint from all three specify the family. In the formal membership condition, containment of the exceptional eight-set implies equality by cardinality. |
| Sections 1 and 13, labelled counts | `EightFiniteSets.counts`, `first_exceptional_count`, [`eight_second_33`](../proof/src/EightSolution.lean) | The first formula has a strict cutoff. At the threshold for n ≥ 36 the second summand counts the uncovered families. Each has recoverable parameters. |

## Following Lemma 4

1. **Lower ranks.** [CertifiedSix](../proof/src/CertifiedSix.lean) uses the first part of López’s 25-point result. [CertifiedSeven](../proof/src/CertifiedSeven.lean) combines the two positions of the same seven-set pivot at 29 points. [CertifiedRanks](../proof/src/CertifiedRanks.lean) proves both inputs. A six-set projection receives the smaller cap of 100,947 only when the deterministic preimage is known to be uncovered.
2. **Case split.** In [Six](../proof/src/Six.lean), `shifted_exterior` tests P first, then Q only when P is absent. [LeafInterface](../proof/src/LeafInterface.lean) gives an integer presentation of the cutoffs. The adjacent low and high counts are 11,304 and 11,305 for P1, 12,042 and 12,043 for Q1, and 16,465 and 16,466 for Q0. The profile indices 2827 and 3131 correspond to base-eight keys 2397256 and 2658888 in [Profiles](../proof/src/Profiles.lean). Membership of P or Q tests a single set.
3. **Rows.** [Remainder](../proof/src/Remainder.lean) assembles the order, coupled, fixed, projection and variation inequalities. [RankReduction](../proof/src/RankReduction.lean) supplies the maps via [AllMapsChecked](../proof/src/AllMapsChecked.lean). Some intermediate theorems have explicit assumptions. The short proof of `PaperChecks.rows` shows where each is discharged.
4. **Projections.** For fixed roles, four disjoint inputs cannot all have present deterministic lifts. Each deletion is charged once to a cutoff, regardless of which group's point it removes. Randomizing within a block can only move an output later. A missing output stays missing. The averaging counts input multiplicities and never assumes that membership is constant on a profile.
5. **Signed sum.** Compare [Dual](../proof/src/Dual.lean) and [the recount](../proof/finite/sums.py). Negative residual coefficients use the upper bound on the number missing. In Q1 low the sum divided by the scale is 5,853,398.91693235757. Rounding up gives 5,853,399 missing, hence at most 8,030,757 present. A gap of 475 does not follow from these totals.

### The worked row on page 8

Run `python3 -B paper/check_projection.py` from the repository root. The [script](check_projection.py) reads line 185 of [Q1 low](../proof/finite/data/Q1-low.gz), with the header counted as line 1. Its enumeration uses ordinary sets and combinations, without importing the recount. It checks all 96 allocations of the reserve roles for the envelope and counts every six-set for one fixed labelling. Block permutations preserve the output profile counts.

- [CostsQ1Low](../proof/src/CostsQ1Low.lean) stores the entry as 42963356930786382. [Ledger](../proof/src/Ledger.lean) decodes map 78, multiplier 20,486,525,025 and quote 1435.
- [Price22](../proof/src/Price22.lean) gives the upper envelope and the full charge for profile 1320, of weight 16. [PremiumChecks](../proof/src/PremiumChecks.lean) defines the test.
- [Words02](../proof/src/Words02.lean) contains the histogram at zero-based offset 14. [DeletingLarge019](../proof/src/DeletingLarge019.lean) verifies map 78. [VerifyQ1Low](../proof/src/VerifyQ1Low.lean) checks agreement of the aggregate projection columns.

This example checks one row in detail. The [full recount](../proof/finite/README.md) shares the certificate lists and assumes the lower-rank bounds. It gives a second calculation of the six sums. Human review of the prose and independent reproduction of the proof remain separate tasks.

## Beyond the finite step

For Section 11 compare [`advance_by`](../proof/src/ExteriorStep.lean) and [`improve`](../proof/src/MarkedStep.lean). If the link has at most one exterior, the deletion must contain more than the chosen threshold whenever the small-exterior case fails. The exceptional transition from 33 to 34 points is at rank seven. [PriceSteps](../proof/src/PriceSteps.lean) and [ExteriorTable](../proof/src/ExteriorTable.lean) give the transitions. The [paper arithmetic check](../scripts/check_paper.py) recomputes all 34 entries.

In Section 13, distinguish the shifted equality case from the classification before shifting. At equality the enlargement in Lemma 5 cannot add anything. Undo each shift by checking connectedness of the variable tails for each role of the receiving point. The [restricted proof](../proof/src/RestrictedEight.lean) and [boundary count](../proof/src/HybridCount.lean) separate the classification from the counting argument.

For a reproducibility report, record the commit, Lean and Mathlib revisions, the initial state of the build directory, the commands run and any first failing log. Distinguish checking archived evidence, replaying against imports and replaying from an empty environment. The [verification guide](../VERIFYING.md) gives the commands.
