import StripRows

/-! Discard the unpriced profiles of the hole family. The indexed
profiles below have exactly one of the first three labels, no fixed
exterior position, and i labels from the block of possible marks. -/
namespace Erdos1020.Block
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n r s a u j d : ℕ} {F : Family n}

def marked (r i : ℕ) (k : Fin 4) :=
  if k.val = 0 then 1 else if k.val = 1 then 0 else if k.val = 2 then i else r-1-i

theorem marked_inj (r : ℕ) : Function.Injective (marked r) := by
  intro i j h
  exact congrFun h 2

theorem admissible {i : ℕ} (h : i < r) : marked r i ∈ plans 4 r := by
  rw [plans_mem]
  simp [Fin.sum_univ_succ,marked]
  omega

noncomputable def misses (F : Family n) (r s a u i : ℕ) :=
  count (grid n s a u) (holes F r) (marked r i)
def multiplicity (n r s a u i : ℕ) :=
  volume (prof (grid n s a u) univ) (marked r i)

theorem partial_holes (F : Family n) (hj : j < r) (s a u : ℕ) :
    ∑ i ∈ range (j+1), multiplicity n r s a u i * misses F r s a u i ≤
      (group (grid n s a u)).card * (holes F r).card := by
  let L := grid n s a u
  let T := (range (j+1)).image (marked r)
  have incl : T ⊆ plans 4 r := by
    intro p hp
    obtain ⟨i,m,rfl⟩ := mem_image.mp hp
    exact admissible (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp m)) hj)
  have unif (A) (m : A ∈ holes F r) : A.card = r := (meet_mem.mp (mem_sdiff.mp m).1).1
  let val (p : Profile 4) := volume (prof L univ) p * count L (holes F r) p
  calc
    _ = ∑ p ∈ T, val p := (sum_image (marked_inj r).injOn).symm
    _ ≤ ∑ p ∈ plans 4 r, val p := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
    _ = _ := total_count L unif

theorem use_price (G : Game F r) (hn : 3 ≤ n) (hj : j < r) (s a u : ℕ)
    (price : (group (grid n s a u)).card * d ≤
      ∑ i ∈ range (j+1), multiplicity n r s a u i * misses F r s a u i) :
    F.card + d ≤ star n r + (outs F).card := by
  apply from_holes G hn
  exact Nat.le_of_mul_le_mul_left (price.trans (partial_holes F hj s a u)) (group_pos _)

end Erdos1020.Block
#print axioms Erdos1020.Block.use_price
