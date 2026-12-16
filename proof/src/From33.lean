import Base4
import Base5
import Base6
import Base7
import SetFamilies

/-! No lower-rank conjecture is used by this route. Start ranks
5,6,7 on 33 points, since the rank-eight step needs only those sizes. -/
namespace EMC.General
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem up_to_four : ∀ n, 17 ≤ n → Upper n 4 := by
  have r3 := propagate (m:=13) (r:=2) (by decide) (unshift_upper triple_base) pairs
  exact propagate (m:=17) (r:=3) (by decide) (unshift_upper start4)
    (fun n _ => r3 n (by omega))

theorem seven_from_33 : ∀ n, 33 ≤ n → Upper n 7 := by
  have r5 := propagate (m:=33) (r:=4) (by decide) (unshift_upper start5)
    (fun n _ => up_to_four n (by omega))
  have r6 := propagate (m:=33) (r:=5) (by decide) (unshift_upper start6) r5
  exact propagate (m:=33) (r:=6) (by decide) (unshift_upper start7) r6

theorem raise_exact {m : Nat} (hm : 33 ≤ m) (base : Exact m 8) :
    ∀ n, m ≤ n → Exact n 8 := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact base
  | succ k ih =>
    have lower := Nat.le_trans hm (Nat.le_add_right m k)
    exact exact_step lower ih (seven_from_33 _ lower)

theorem from_33 (base : Leaves.Exact33) : ∀ n, 33 ≤ n → Exact n 8 :=
  lift_all base seven_from_33

theorem exact_max {n : Nat} (hn : 33 ≤ n) (h : Exact n 8) :
    Maximum n 8 (value n) ∧ (33 ≤ n → Exact n 8) := by
  have eq : value n = B n 8 := by simp [value,show ¬n ≤ 31 by omega,show n ≠ 32 by omega]
  exact ⟨⟨fun F nf => eq.symm ▸ (h F nf).1,attained n⟩,fun _ => h⟩

theorem all_sizes_of_33 (base : Leaves.Exact33) (n : Nat) :
    Maximum n 8 (value n) ∧ (33 ≤ n → Exact n 8) := by
  by_cases hn : n ≤ 32
  · exact ⟨small _ hn,fun h => False.elim (by omega)⟩
  · exact exact_max (by omega) (from_33 base n (by omega))

theorem all_sizes (leaves : Leaves.Six) (n : Nat) :
    Maximum n 8 (value n) ∧ (33 ≤ n → Exact n 8) :=
  all_sizes_of_33 (Leaves.ofSix leaves) n

end EMC.General

namespace EMC.Sets
open General

def Result (n : Nat) : Prop :=
  Largest n (value n) ∧ (33 ≤ n → ∀ F : System n, Uniform F → NoMatching F →
      (cardinal F = value n ↔ IsTripleStar F))

theorem result_of_lists {n : Nat} (h : Maximum n 8 (value n) ∧ (33 ≤ n → Exact n 8)) :
    Result n := by
  obtain ⟨mx,exactness⟩ := h
  refine ⟨⟨?_,attainment n⟩,?_⟩
  · intro F _ nf
    rw [encoded_count]
    exact mx.1 _ (encoded_free nf)
  · intro hn F hu nf
    have eq : value n = B n 8 := by simp [value,show ¬n ≤ 31 by omega,show n ≠ 32 by omega]
    rw [eq]
    exact (from_exact n (exactness hn) F hu nf).2

theorem all_of_33 (base : Leaves.Exact33) (n : Nat) : Result n :=
  result_of_lists (all_sizes_of_33 base n)

/-- All n, conditional only on the six explicit inequalities on 33 points. -/
theorem conditional (leaves : Leaves.Six) (n : Nat) : Result n :=
  all_of_33 (Leaves.ofSix leaves) n

end EMC.Sets
