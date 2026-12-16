import UnionCount
import ReverseShift

namespace EMC.General
open Cone
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat}

def centres3 : Centres n := fun x => decide (x.val < 3)
def firstExterior (hn : 11 ≤ n) : E n :=
  [⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,
   ⟨7,by omega⟩,⟨8,by omega⟩,⟨9,by omega⟩,⟨10,by omega⟩]

theorem first_earlier (hn : 11 ≤ n) {a : E n} (ha : a ∈ edges n 8)
    (miss : star centres3 a ≠ true) : Earlier (firstExterior hn) a := by
  have l := len ha
  have order := sorted_edge ha
  rcases a with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨h,t⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  subst t
  have lo : 3 ≤ a.val := Nat.le_of_not_gt fun h' =>
    miss ((hit _ _).mpr ⟨a,by simp,decide_eq_true h'⟩)
  simp only [sorted,List.pairwise_cons,List.forall_mem_cons] at order
  simp [Earlier,firstExterior]
  omega

def Strict (n : Nat) (e : E n) : Prop :=
  ∀ F : Fam n, Shifted 8 F → Free 8 F → F e = true → size 8 F < B n 8

theorem exact_of_strict (room : 32 ≤ n) (ht : weight (centres3 (n:=n)) = 3)
    (ve : firstExterior (n:=n) (by omega) ∈ edges n 8)
    (strict : Strict n (firstExterior (by omega))) : Exact n 8 := by
  intro F nf
  obtain ⟨G,ng,sg,rev,cl⟩ := shift8 room nf
  have sh := stable cl
  by_cases covers : ∀ a, InFam 8 G a → star centres3 a = true
  · have le : size 8 G ≤ size 8 (star (centres3 (n:=n))) :=
      (compare_filters _ G _ (fun a ha fa => covers a ⟨ha,fa⟩)).1
    rw [star_size _ ht] at le
    exact ⟨by omega,fun eq => rev (fill_cover (sg.trans eq) ht covers),full_size⟩
  · have present : G (firstExterior (by omega)) = true := by
      apply Classical.byContradiction
      intro absent
      apply covers
      intro a ma
      exact Classical.byContradiction fun miss =>
        absent (sh _ _ ve ma (first_earlier (by omega) ma.1 miss))
    have lt := strict G sh ng present
    exact ⟨by omega,fun _ => by omega,full_size⟩

namespace Cone

theorem discard {F : Fam n} (sh : Shifted 8 F) {L : List (E n)}
    (abs : Exclusions 8 F L) (cnt : remaining 8 L < B n 8) : size 8 F < B n 8 := by
  rw [remaining_eq L abs] at cnt
  apply Nat.lt_of_le_of_lt _ cnt
  apply (compare_filters _ F _ ?_).1
  intro a ha fa
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨ve,no⟩ := abs e he
  have h : before e a ≠ true := fun h => no (sh _ _ ve ⟨ha,fa⟩ ((before_spec _ _).mp h))
  simp [h]

theorem force {F : Fam n} {L : List (E n)} {e : E n} (fe : F e = true)
    (abs : Exclusions 8 F (e::L)) : size 8 F < B n 8 :=
  False.elim ((abs e (by simp)).2 fe)

theorem shrink {F : Fam n} {L : List (E n)} (abs : Exclusions 8 F L)
    (K : List (E n)) (sub : K.Sublist L) : Exclusions 8 F K :=
  fun _ ha => abs _ (sub.subset ha)

theorem strict_node {F : Fam n} (nf : Free 8 F) {L : List (E n)} (abs : Exclusions 8 F L)
    (a b c d : E n) (good : check 8 a b c d = true)
    (ca : Exclusions 8 F (a::L) → size 8 F < B n 8)
    (cb : Exclusions 8 F (b::L) → size 8 F < B n 8)
    (cc : Exclusions 8 F (c::L) → size 8 F < B n 8)
    (cD : Exclusions 8 F (d::L) → size 8 F < B n 8) : size 8 F < B n 8 := by
  simp only [check,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,ab⟩,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩ := good
  have add {e : E n} (ve : valid 8 e = true) (no : F e ≠ true) : Exclusions 8 F (e::L) := by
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

end Cone
end EMC.General
