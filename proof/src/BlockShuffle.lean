import ProfileOrbit

/-! A one-point move from a later block to an earlier one raises the
averaged membership count. The same permutation is used on both sets. -/
namespace Erdos1020.Block
open Four Finset
variable {n k r : ℕ} {F : Family n} {C : Blocks n k}
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
noncomputable section

def slide (p : Profile k) (i j : Fin k) : Profile k := fun l =>
  (p l - if j = l then 1 else 0) + if i = l then 1 else 0

def arc (s p : Profile k) (i j : Fin k) : Prop :=
  i < j ∧ p i < s i ∧ 0 < p j
instance (s p : Profile k) (i j : Fin k) : Decidable (arc s p i j) := by
  unfold arc
  infer_instance

theorem occ_add {a : Edge n} {x : Fin n} (nx : x ∉ a) (t : ℕ) :
    occ (insert x a) t = occ a t + if x.val < t then 1 else 0 := by
  unfold occ cut
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun m => nx (mem_filter.mp m).1)]
  · simp

theorem move_bit (G : Game F r) {x y : Fin n} {a : Edge n} (ny : y ∉ a)
    (nx : x ∉ a) (xy : x < y) : bit F (insert y a) ≤ bit F (insert x a) := by
  unfold bit
  by_cases h : insert y a ∈ F
  · have m : insert x a ∈ F := by
      apply move_earlier G.sh _ _ h
      · rw [card_insert_of_notMem nx,card_insert_of_notMem ny]
      intro t _
      rw [occ_add ny,occ_add nx]
      split_ifs <;> omega
    simp [m,h]
  · simp [h]

theorem strict_label (ordered : Monotone C) {x y : Fin n} (h : C x < C y) : x < y :=
  lt_of_not_ge (fun e => h.not_ge (ordered e))

theorem ordering (ordered : Monotone C) (G : Game F r) {p : Profile k} {i j : Fin k}
    (a : arc (prof C univ) p i j) : count C F p ≤ count C F (slide p i j) := by
  by_cases real : ∃ A, prof C A = p
  · obtain ⟨A,rfl⟩ := real
    obtain ⟨ij,vac,used⟩ := a
    obtain ⟨x,hx,xo⟩ := exists_mem_notMem_of_card_lt_card vac
    obtain ⟨y,hy⟩ := card_pos.mp used
    have xi := ((part_mem C).mp hx).2
    have nx : x ∉ A := fun m => xo ((part_mem C).mpr ⟨m,xi⟩)
    obtain ⟨my,yj⟩ := (part_mem C).mp hy
    let B := A.erase y
    have mx : x ∉ B := fun m => nx (mem_of_mem_erase m)
    have no : y ∉ B := notMem_erase _ _
    have back : insert y B = A := insert_erase my
    have out : prof C (insert x B) = slide (prof C A) i j := by
      funext l
      have m := prof_insert C no l
      rw [back,yj] at m
      rw [prof_insert C mx,xi,slide,m,Nat.add_sub_cancel]
    rw [← out,measured,measured]
    unfold hits
    apply sum_le_sum
    intro σ h
    have le : σ x < σ y := by
      apply strict_label ordered
      rw [(group_mem C).mp h,(group_mem C).mp h,xi,yj]
      exact ij
    rw [← back,map_insert,map_insert]
    exact move_bit G (fun h => no ((mem_map' _).mp h)) (fun h => mx ((mem_map' _).mp h)) le
  · rw [count,dite_eq_right real]
    omega

end
end Erdos1020.Block
#print axioms Erdos1020.Block.ordering
