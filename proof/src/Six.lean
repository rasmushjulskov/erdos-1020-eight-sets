import P1HighBoxes
import P1HighPivot
import P1LowBoxes
import P1LowPivot
import Q1HighBoxes
import Q1HighPivot
import Q1LowBoxes
import Q1LowPivot
import Q0HighBoxes
import Q0HighPivot
import Q0LowBoxes
import Q0LowPivot
import Physical
namespace EMC.U
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
/-! Six conditional finite bounds. Every assumption is displayed. The
five unsettled row classes for each applicable family occur in CoreRows.
All numerical calculations, boxes, counts and branch pivots are proved. -/
def Need (r : Cert) (v : Region) (k n : Nat) (low : Bool) : Prop :=
  ∀ F, Shifted F → NoFour F → 0 < misses F (first 3) → Facts v F →
    Pivot (holes F) k n low → CoreRows r (holes F)

structure Inputs : Prop where
  p1high : Need P1High.cert .p1 2397256 46 false
  p1low : Need P1Low.cert .p1 2397256 46 true
  q1high : Need Q1High.cert .q1 2658888 49 false
  q1low : Need Q1Low.cert .q1 2658888 49 true
  q0high : Need Q0High.cert .q0high 2658888 67 false
  q0low : Need Q0Low.cert .q0low 2658888 67 true

theorem P1High.bound {F : Family} (sh : Shifted F) (nf : NoFour F)
    (facts : Facts .p1 F) (pivot : Pivot (holes F) 2397256 46 false)
    (rows : CoreRows P1High.cert (holes F)) : card F ≤ 8019394 :=
  leaf P1High.checked P1High.boxes_checked P1High.pivot_checked sh nf facts pivot rows

theorem P1Low.bound {F : Family} (sh : Shifted F) (nf : NoFour F)
    (facts : Facts .p1 F) (pivot : Pivot (holes F) 2397256 46 true)
    (rows : CoreRows P1Low.cert (holes F)) : card F ≤ 8021356 :=
  leaf P1Low.checked P1Low.boxes_checked P1Low.pivot_checked sh nf facts pivot rows

theorem Q1High.bound {F : Family} (sh : Shifted F) (nf : NoFour F)
    (facts : Facts .q1 F) (pivot : Pivot (holes F) 2658888 49 false)
    (rows : CoreRows Q1High.cert (holes F)) : card F ≤ 8018766 :=
  leaf Q1High.checked Q1High.boxes_checked Q1High.pivot_checked sh nf facts pivot rows

theorem Q1Low.bound {F : Family} (sh : Shifted F) (nf : NoFour F)
    (facts : Facts .q1 F) (pivot : Pivot (holes F) 2658888 49 true)
    (rows : CoreRows Q1Low.cert (holes F)) : card F ≤ 8030757 :=
  leaf Q1Low.checked Q1Low.boxes_checked Q1Low.pivot_checked sh nf facts pivot rows

theorem Q0High.bound {F : Family} (sh : Shifted F) (nf : NoFour F)
    (facts : Facts .q0high F) (pivot : Pivot (holes F) 2658888 67 false)
    (rows : CoreRows Q0High.cert (holes F)) : card F ≤ 8029762 :=
  leaf Q0High.checked Q0High.boxes_checked Q0High.pivot_checked sh nf facts pivot rows

theorem Q0Low.bound {F : Family} (sh : Shifted F) (nf : NoFour F)
    (facts : Facts .q0low F) (pivot : Pivot (holes F) 2658888 67 true)
    (rows : CoreRows Q0Low.cert (holes F)) : card F ≤ 8028320 :=
  leaf Q0Low.checked Q0Low.boxes_checked Q0Low.pivot_checked sh nf facts pivot rows

theorem shifted_exterior (input : Inputs) {F : Family} (sh : Shifted F) (nf : NoFour F)
    (ext : 0 < misses F (first 3)) : card F ≤ 8030757 := by
  cases p : F P with
  | true =>
    have f : Facts .p1 F := p
    rcases Nat.le_total (100 * holes F 2397256) (46 * 24576) with l | h
    · exact Nat.le_trans (P1Low.bound sh nf f l (input.p1low F sh nf ext f l)) (by decide)
    · exact Nat.le_trans (P1High.bound sh nf f h (input.p1high F sh nf ext f h)) (by decide)
  | false =>
    cases q : F Q with
    | true =>
      have f : Facts .q1 F := ⟨p,q⟩
      rcases Nat.le_total (100 * holes F 2658888) (49 * 24576) with l | h
      · exact Q1Low.bound sh nf f l (input.q1low F sh nf ext f l)
      · exact Nat.le_trans (Q1High.bound sh nf f h (input.q1high F sh nf ext f h)) (by decide)
    | false =>
      have edge := Witness.shifted_A sh ext
      rcases Nat.le_total (100 * holes F 2658888) (67 * 24576) with l | h
      · have f : Facts .q0low F := ⟨p,q,edge,forced_X sh l⟩
        exact Nat.le_trans (Q0Low.bound sh nf f l (input.q0low F sh nf ext f l)) (by decide)
      · have f : Facts .q0high F := ⟨p,q,edge⟩
        exact Nat.le_trans (Q0High.bound sh nf f h (input.q0high F sh nf ext f h)) (by decide)

theorem shifted_bound (input : Inputs) {F : Family} (sh : Shifted F) (nf : NoFour F) :
    card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) := by
  by_cases zero : misses F (first 3) = 0
  · exact covered_case ⟨first 3,by decide +kernel,(Move.miss_zero _ _).mp zero⟩
  · have h := shifted_exterior input sh nf (Nat.pos_of_ne_zero zero)
    exact ⟨by omega,fun _ => by omega,full_card⟩

/-- Reuse the earlier kernel-proved transfer, independently of its
restricted near-cover result and the rank-seven assumption there. -/
theorem unrestricted33 (input : Inputs) (F : Family) (nf : NoFour F) :
    card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) := by
  by_cases h : Covered F
  · exact covered_case h
  · obtain ⟨G,sh,ng,cg,_,ext⟩ := Move.transfer nf h (first 5) (by decide +kernel)
    have bound := shifted_exterior input sh ng ext
    exact ⟨by omega,fun _ => by omega,full_card⟩

end EMC.U
#print EMC.U.CoreRows
#print EMC.U.Need
#print EMC.U.Inputs
#check EMC.U.P1High.bound
#print axioms EMC.U.P1High.bound
#check EMC.U.P1Low.bound
#print axioms EMC.U.P1Low.bound
#check EMC.U.Q1High.bound
#print axioms EMC.U.Q1High.bound
#check EMC.U.Q1Low.bound
#print axioms EMC.U.Q1Low.bound
#check EMC.U.Q0High.bound
#print axioms EMC.U.Q0High.bound
#check EMC.U.Q0Low.bound
#print axioms EMC.U.Q0Low.bound
#check EMC.U.shifted_exterior
#print axioms EMC.U.shifted_exterior
#check EMC.U.shifted_bound
#print axioms EMC.U.shifted_bound
#check EMC.U.unrestricted33
#print axioms EMC.U.unrestricted33
