import ExactStatement

/-! Reader checks for the eight-set manuscript. This file is a consumer
of the completed proof and is outside its import graph. -/
namespace PaperChecks
open EMC EMC.U

/-- All five types of rows in each of the six branches, with the
lower-rank theorems and all projection counts supplied. -/
theorem rows : Inputs :=
  Dispatch.assemble Dispatch.deadlines Erdos1020.Eight.ranks.1
    Erdos1020.Eight.ranks.2 Projection.Concrete.Blocks.maps.projections
    Cuts.ProductAxis.complete

/-- Section 4, Q1 low. The packed key is the base-eight occupancy vector. -/
theorem limiting_branch {F : Family} (sh : Shifted F) (nf : NoFour F)
    (ext : 0 < misses F (first 3)) (p : F P = false) (q : F Q = true)
    (low : holes F 2658888 ≤ 12042) : card F ≤ 8030757 := by
  have facts : Facts .q1 F := ⟨p, q⟩
  have pivot : Pivot (holes F) 2658888 49 true := by
    change 100 * holes F 2658888 ≤ 49 * 24576
    omega
  exact Q1Low.bound sh nf facts pivot (rows.q1low F sh nf ext facts pivot)

/-- Lemma 4, without selecting a branch. -/
theorem lemma_four : EMC.Leaves.Gap33 :=
  fun _ sh nf ext => shifted_exterior rows sh nf ext

/-- The extra 474 is enough to force a unique cover one member above the cap. -/
theorem theorem_two (F : Finset (Finset (Fin 33)))
    (uniform : ∀ a ∈ F, a.card = 8)
    (admissible : ¬ ∃ M : Finset (Finset (Fin 33)), M ⊆ F ∧ M.card = 4 ∧
      (M : Set (Finset (Fin 33))).Pairwise Disjoint)
    (size : 8031231 < F.card + 474) :
    ∃! T : Finset (Fin 33), T.card = 3 ∧ ∀ a ∈ F, ¬ Disjoint a T :=
  EightFiniteSets.unique_triple_33 F uniform admissible (by omega)

open Erdos1020 in
/-- Both rows of the deficit table in Section 2. -/
theorem deficit_table :
    (474 ≤ Eight.firstLoss 33 ∧ Eight.firstLoss 33 ≤ 142506) ∧
    (112101 ≤ Eight.firstLoss 34 ∧ Eight.firstLoss 34 ≤ 245156) ∧
    (274870 ≤ Eight.firstLoss 35 ∧ Eight.firstLoss 35 ≤ 346103) := by
  refine ⟨eight_first_33, ⟨eight_guarantee (n := 34) (by decide), ?_⟩,
    eight_guarantee (n := 35) (by decide), ?_⟩
  · exact (eight_first (n := 34) (by decide)).2.trans (by decide +kernel)
  · exact (eight_first (n := 35) (by decide)).2.trans (by decide +kernel)

#print axioms rows
#print axioms limiting_branch
#print axioms lemma_four
#print axioms theorem_two
#print axioms deficit_table
#print axioms EightFiniteSets.maximum
#print axioms EightFiniteSets.equality
#print axioms EightFiniteSets.restricted
#print axioms EightFiniteSets.restricted_equality
#print axioms EightFiniteSets.counts
#print axioms EightFiniteSets.first_exceptional_count
end PaperChecks
