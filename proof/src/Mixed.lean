import Strict
import Forced

/-! A rank-seven link of a shifted rank-eight family containing the first
exterior cannot contain three disjoint edges outside that exterior. -/
namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def NoThree (F : Fam 33) : Prop :=
  ∀ a b c, InFam 7 F a → InFam 7 F b → InFam 7 F c →
    Apart a b → Apart a c → Apart b c →
    Apart a Leaves.E0 → Apart b Leaves.E0 → Apart c Leaves.E0 → False

def checkThree (a b c : E 33) :=
  valid 7 a && valid 7 b && valid 7 c && apartBit a b && apartBit a c &&
  apartBit b c && apartBit a Leaves.E0 && apartBit b Leaves.E0 && apartBit c Leaves.E0

theorem finish {F : Fam 33} (sh : Shifted 7 F) {L : List (E 33)}
    (abs : Exclusions 7 F L) (cnt : remaining 7 L < B 33 7 - 71509) : size 7 F < B 33 7 - 71509 := by
  rw [remaining_eq L abs] at cnt
  apply Nat.lt_of_le_of_lt _ cnt
  apply (compare_filters _ F _ ?_).1
  intro a ha fa
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨ve,no⟩ := abs e he
  have h : before e a ≠ true := fun h => no (sh _ _ ve ⟨ha,fa⟩ ((before_spec _ _).mp h))
  simp [h]

theorem shorten {F : Fam 33} {L : List (E 33)} (abs : Exclusions 7 F L)
    (K : List (E 33)) (sub : K.Sublist L) : Exclusions 7 F K :=
  fun _ ha => abs _ (sub.subset ha)

theorem four {F : Fam 33} (nf : Free 7 F) {L : List (E 33)} (abs : Exclusions 7 F L)
    (a b c d : E 33) (good : Cone.check 7 a b c d = true)
    (ca : Exclusions 7 F (a::L) → size 7 F < B 33 7 - 71509)
    (cb : Exclusions 7 F (b::L) → size 7 F < B 33 7 - 71509)
    (cc : Exclusions 7 F (c::L) → size 7 F < B 33 7 - 71509)
    (cD : Exclusions 7 F (d::L) → size 7 F < B 33 7 - 71509) : size 7 F < B 33 7 - 71509 := by
  simp only [Cone.check,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,ab⟩,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩ := good
  have add {e : E 33} (ve : valid 7 e = true) (no : F e ≠ true) : Exclusions 7 F (e::L) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨valid_spec ve,no⟩
    · exact abs _ h
  by_cases ma : F a = true
  · by_cases mb : F b = true
    · by_cases mc : F c = true
      · by_cases md : F d = true
        · exact False.elim (nf _ _ _ _ ⟨valid_spec ha,ma⟩ ⟨valid_spec hb,mb⟩ ⟨valid_spec hc,mc⟩
            ⟨valid_spec hd,md⟩ (apartBit_spec ab) (apartBit_spec ac) (apartBit_spec ad)
            (apartBit_spec bc) (apartBit_spec bd) (apartBit_spec cd))
        · exact cD (add hd md)
      · exact cc (add hc mc)
    · exact cb (add hb mb)
  · exact ca (add ha ma)

theorem three {F : Fam 33} (nt : NoThree F) {L : List (E 33)} (abs : Exclusions 7 F L)
    (a b c : E 33) (good : checkThree a b c = true)
    (ca : Exclusions 7 F (a::L) → size 7 F < B 33 7 - 71509)
    (cb : Exclusions 7 F (b::L) → size 7 F < B 33 7 - 71509)
    (cc : Exclusions 7 F (c::L) → size 7 F < B 33 7 - 71509) : size 7 F < B 33 7 - 71509 := by
  simp only [checkThree,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,ab⟩,ac⟩,bc⟩,ae⟩,be⟩,ce⟩ := good
  have add {e : E 33} (ve : valid 7 e = true) (no : F e ≠ true) : Exclusions 7 F (e::L) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨valid_spec ve,no⟩
    · exact abs _ h
  by_cases ma : F a = true
  · by_cases mb : F b = true
    · by_cases mc : F c = true
      · exact False.elim (nt _ _ _ ⟨valid_spec ha,ma⟩ ⟨valid_spec hb,mb⟩ ⟨valid_spec hc,mc⟩
          (apartBit_spec ab) (apartBit_spec ac) (apartBit_spec bc)
          (apartBit_spec ae) (apartBit_spec be) (apartBit_spec ce))
      · exact cc (add hc mc)
    · exact cb (add hb mb)
  · exact ca (add ha ma)

end EMC.General.Mixed
