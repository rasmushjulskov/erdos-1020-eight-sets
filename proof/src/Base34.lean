import Link18
import LinkFacts
import Complete

/-! A second route above 33. A weak ceiling on just the shifted 33-point
families containing the first exterior suffices. -/
namespace EMC.Leaves

def Ceiling33 (m : Nat) : Prop :=
  ∀ F : Family, Shifted F → NoFour F → F E0 = true → card F ≤ m

theorem ceiling_of_six (h : Six) : Ceiling33 8030757 := by
  intro F sh nf e
  apply shifted h F sh nf
  have m : E0 ∈ allEdges := by rw [allEdges,mem_picks]; decide +kernel
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr
    ⟨e,by decide +kernel⟩⟩)

end EMC.Leaves

namespace EMC.General
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem exterior_link_bound {G : Fam 33} (sh : Shifted 7 G) (nf : Free 7 G)
    (nt : Mixed.NoThree G) : size 7 G + 71510 ≤ B 33 7 := by
  have lt := Mixed.branch762 sh nf nt (by intro e he; contradiction)
  omega

theorem link_deficit {F : Fam 34} (sh : Shifted 8 F) (nf : Free 8 F)
    (ex : F (inc Leaves.E0) = true) : size 7 (link F) + 71510 ≤ B 33 7 := by
  have cl := closed_of_shifted sh
  exact exterior_link_bound (shifted_link sh) (link_free cl nf (by decide)) (link_no_three cl nf ex)

/-- 8,102,741 is the sum of the triple-star size at 33 and the proved
71,510 loss in its companion link. -/
theorem deficit34 {m d : Nat} (ceil : Leaves.Ceiling33 m) (cost : m + d ≤ 8102741)
    {F : Fam 34} (sh : Shifted 8 F) (nf : Free 8 F)
    (ex : F (inc Leaves.E0) = true) : size 8 F + d ≤ B 34 8 := by
  have hl := link_deficit sh nf ex
  have hd : size 8 (deletion F) ≤ m :=
    ceil (deletion F) (to_original (shifted_deletion sh)) (deletion_free nf) ex
  have s := size_split F 7
  have p := B_pascal 33 7 (by decide)
  change size 8 F = size 8 (deletion F) + size 7 (link F) at s
  change B 34 8 = B 33 8 + B 33 7 at p
  have b : B 33 8 = 8031231 := target33
  omega

theorem deficit_at_first {m d : Nat} (ceil : Leaves.Ceiling33 m) (cost : m + d ≤ 8102741)
    {n : Nat} (hn : 34 ≤ n) {F : Fam n} (sh : Shifted 8 F) (nf : Free 8 F)
    (ex : F (firstExterior (by omega)) = true) : size 8 F + d ≤ B n 8 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  change F (firstExterior (n:=34+k) (Nat.le_trans (by decide : 11 ≤ 34) (Nat.le_add_right 34 k))) = true at ex
  clear hn
  induction k with
  | zero => exact deficit34 ceil cost sh nf ex
  | succ k ih =>
    have hd := ih (shifted_deletion sh) (deletion_free nf) ex
    have hl := seven_from_33 (34+k) (by omega) _ (link_free (closed_of_shifted sh) nf (by omega))
    have s := size_split F 7
    have p := B_pascal (34+k) 7 (by omega)
    change size 8 F = size 8 (deletion F) + size 7 (link F) at s
    change B (34+(k+1)) 8 = B (34+k) 8 + B (34+k) 7 at p
    omega

theorem exterior_deficit {m d : Nat} (ceil : Leaves.Ceiling33 m) (cost : m + d ≤ 8102741)
    {n : Nat} (hn : 34 ≤ n) {F : Fam n} (sh : Shifted 8 F) (nf : Free 8 F)
    {e : E n} (me : InFam 8 F e) (out : star centres3 e ≠ true) :
    size 8 F + d ≤ B n 8 := by
  have valid : ∀ k, ∀ h : 11 ≤ k, firstExterior (n:=k) h ∈ edges k 8 := by
    intro k h
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    change firstExterior (n:=11+l) (Nat.le_add_right 11 l) ∈ edges (11+l) 8
    clear h
    induction l with
    | zero => rw [edges,mem_picks]; decide +kernel
    | succ l ih => exact inc_edge ih
  exact deficit_at_first ceil cost hn sh nf
    (sh _ _ (valid n (by omega)) me (first_earlier (by omega) me.1 out))

theorem branch_deficit (ceil : Leaves.Ceiling33 8075331)
    {n : Nat} (hn : 34 ≤ n) {F : Fam n} (sh : Shifted 8 F) (nf : Free 8 F)
    {e : E n} (me : InFam 8 F e) (out : star centres3 e ≠ true) :
    size 8 F + 27410 ≤ B n 8 :=
  exterior_deficit ceil (by decide) hn sh nf me out

theorem six_deficit (six : Leaves.Six)
    {n : Nat} (hn : 34 ≤ n) {F : Fam n} (sh : Shifted 8 F) (nf : Free 8 F)
    {e : E n} (me : InFam 8 F e) (out : star centres3 e ≠ true) :
    size 8 F + 71984 ≤ B n 8 :=
  exterior_deficit (Leaves.ceiling_of_six six) (by decide) hn sh nf me out

theorem from_weak_33 {m : Nat} (ceil : Leaves.Ceiling33 m) (lt : m < 8102741) :
    ∀ n, 34 ≤ n → Exact n 8 := by
  have strict : Strict 34 (firstExterior (by decide)) := by
    intro F sh nf ex
    have h := deficit34 (d:=1) ceil (by omega) sh nf ex
    omega
  exact raise_exact (by decide) (exact_of_strict (by decide) (by decide +kernel)
    (by rw [edges,mem_picks]; decide +kernel) strict)

end EMC.General

namespace EMC.Sets
open General

theorem classified_from_34 {m : Nat} (ceil : Leaves.Ceiling33 m) (lt : m < 8102741)
    (n : Nat) (hn : 34 ≤ n) : Classified n :=
  classified_of_result n (result_of_lists (exact_max (by omega) (from_weak_33 ceil lt n hn)))

theorem branch_from_34 (ceil : Leaves.Ceiling33 8075331)
    (n : Nat) (hn : 34 ≤ n) : Classified n :=
  classified_from_34 ceil (by decide) n hn

end EMC.Sets
