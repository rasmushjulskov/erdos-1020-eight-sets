import Limits8
import Base37

/-! No numerical or lower-rank assumptions are needed in this file. -/
namespace EMC.Sets
open General
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : Nat}

theorem verified_ranges (n : Nat) (hn : n ≤ 32 ∨ 37 ≤ n) : Classified n := by
  rcases hn with small | large
  · exact classified_ranges n (.inl small)
  · exact classified_of_result n (from_37 n large)

theorem at_37 : Largest 37 20451816 :=
  (show value 37 = 20451816 by decide +kernel) ▸ (verified_ranges 37 (.inr (by decide))).1

theorem base37_loss : Near.BaseLoss 37 1 (by decide) :=
  fun G sh nf ex => strict37 G sh nf ex

theorem verified_gap (hn : 37 ≤ n) {F : System n}
    (hu : Uniform F) (nf : NoMatching F) (nc : ¬ThreeCover F) :
    cardinal F + min (binom (n-18) 7) (1 + (n-37)*71510) ≤ B n 8 :=
  Near.any_family (by decide : 33 ≤ 37) base37_loss Near.loss71510 hn hu nf nc

theorem at_38_without_cover {F : System 38} (hu : Uniform F) (nf : NoMatching F)
    (nc : ¬ThreeCover F) : cardinal F ≤ 25296161 := by
  have h := verified_gap (by decide) hu nf nc
  rw [show B 38 8 = 25367672 by decide +kernel,
      show min (binom (38-18) 7) (1 + (38-37)*71510) = 71511 by decide +kernel] at h
  omega

end EMC.Sets
#print EMC.Sets.Classified
#print EMC.Sets.Extremizers
#print EMC.Sets.ThreeCover
#check EMC.Sets.verified_ranges
#check EMC.Sets.at_37
#check EMC.Sets.verified_gap
#check EMC.Sets.at_38_without_cover
#print axioms EMC.General.exact37
#print axioms EMC.Sets.verified_ranges
#print axioms EMC.Sets.at_37
#print axioms EMC.Sets.verified_gap
#print axioms EMC.Sets.at_38_without_cover
