import Ramp
import Equivalences

namespace EMC.General.Near
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
theorem loss71510 : SevenLoss 71510 :=
  fun _ sh nf nt => exterior_link_bound sh nf nt

theorem base33 (g : Leaves.Gap33) : BaseLoss 33 474 (by decide) := by
  intro F sh nf ex
  have m : Leaves.E0 ∈ allEdges := by rw [allEdges,mem_picks]; decide +kernel
  have ext : Leaves.Exterior F :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨ex,by decide +kernel⟩⟩)
  have le : size 8 F ≤ 8030757 := g F (to_original sh) nf ext
  rw [target33]
  omega

end EMC.General.Near

namespace EMC.Sets
open General
variable {n : Nat}
theorem gap_all (g : Leaves.Gap33) (hn : 33 ≤ n) {F : System n}
    (hu : Uniform F) (nf : NoMatching F) (nc : ¬ThreeCover F) :
    cardinal F + min (binom (n-18) 7) (474 + (n-33)*71510) ≤ B n 8 :=
  Near.any_family (by decide : 33 ≤ 33) (Near.base33 g) Near.loss71510 hn hu nf nc

theorem gap_at_33 (g : Leaves.Gap33) {F : System 33}
    (hu : Uniform F) (nf : NoMatching F) (nc : ¬ThreeCover F) :
    cardinal F ≤ 8030757 := by
  have h := gap_all g (by decide) hu nf nc
  rw [target33,show min (binom (33-18) 7) (474 + (33-33)*71510) = 474 by decide +kernel] at h
  omega

end EMC.Sets

#print axioms EMC.General.Near.loss71510
#print axioms EMC.Sets.gap_all
#print axioms EMC.Sets.gap_at_33
