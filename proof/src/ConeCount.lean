import RankThree

/-! Count coordinate upper cones by successively relaxing their first
coordinate. With k free initial points, the difference on removing
the next constraint y is exactly C(y,k+1) times the suffix count.
All counts refer to the real sublists, even in the computational proof. -/
namespace EMC.General.Cone
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat}

def ways (xs : E n) (k : Nat) (e : E n) :=
  ((picks xs (k + e.length)).filter (fun a => before e (a.drop k))).length

theorem ways_empty (xs : E n) (k : Nat) : ways xs k [] = binom xs.length k := by
  unfold ways
  simp only [List.length_nil,Nat.add_zero]
  rw [List.filter_eq_self.mpr,picks_length]
  intro a ha
  have eq := ((mem_picks _ _ _).mp ha).2
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq eq)]
  rfl

theorem ways_succ (x : Fin n) (xs : E n) (k : Nat) (e : E n) :
    ways (x::xs) (k+1) e = ways xs (k+1) e + ways xs k e := by
  unfold ways
  rw [Nat.succ_add,picks,List.filter_append,List.length_append,List.filter_map,List.length_map]
  rfl

theorem ways_cons (x y : Fin n) (xs ys : E n) :
    ways (x::xs) 0 (y::ys) =
      ways xs 0 (y::ys) + if y.val ≤ x.val then ways xs 0 ys else 0 := by
  unfold ways
  simp only [List.length_cons,Nat.zero_add,List.drop_zero]
  rw [picks,List.filter_append,List.length_append,List.filter_map,List.length_map]
  by_cases h : y.val ≤ x.val <;> simp [Function.comp_def,before,h]

def low (xs : E n) (y : Fin n) := (xs.filter fun x => decide (x.val < y.val)).length

theorem low_ground (y : Fin n) : low (ground n) y = y.val := by
  induction n with
  | zero => exact Fin.elim0 y
  | succ n ih =>
    refine Fin.lastCases (motive:=fun y => low (ground (n+1)) y = y.val) ?_ ?_ y
    · unfold low ground
      rw [List.finRange_succ_last,List.filter_append,List.filter_map,List.length_append,
        List.length_map,List.filter_eq_self.mpr]
      · simp
      · intro x _
        exact decide_eq_true x.isLt
    · intro x
      unfold low ground
      rw [List.finRange_succ_last,List.filter_append,List.filter_map,List.length_append,
        List.length_map]
      have h := ih x
      unfold low ground at h
      simpa [Function.comp_def,Nat.not_lt_of_ge (Nat.le_of_lt x.isLt)] using h

theorem ways_skip {x y : Fin n} {ys : E n} (xy : x.val < y.val)
    (late : ∀ z ∈ ys, y.val < z.val) (xs : E n) :
    ways (x::xs) 0 ys = ways xs 0 ys := by
  cases ys with
  | nil => rw [ways_empty,ways_empty,binom_zero,binom_zero]
  | cons z zs =>
    have h := late z (by simp)
    rw [ways_cons,ite_eq_right (by omega : ¬z.val ≤ x.val),Nat.add_zero]

theorem relax (xs : E n) (ord : sorted xs) (k : Nat) (y : Fin n) (ys : E n)
    (late : ∀ z ∈ ys, y.val < z.val) :
    ways xs (k+1) ys = ways xs k (y::ys) + binom (low xs y) (k+1) * ways xs 0 ys := by
  induction xs generalizing k with
  | nil => simp [ways,low,Nat.succ_add,picks,binom]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have prev := ih tail k
    rw [ways_succ,prev]
    by_cases h : x.val < y.val
    · have step : low (x::xs) y = low xs y + 1 := by simp [low,h]
      rw [step,binom,Nat.add_mul,ways_skip h late]
      cases k with
      | zero =>
        rw [ways_cons,ite_eq_right (Nat.not_le_of_lt h),binom_zero,Nat.one_mul]
        omega
      | succ k =>
        rw [ways_succ,ih tail k]
        omega
    · have l : low xs y = 0 := by
        unfold low
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        intro z hz
        have := first z hz
        simp; omega
      have l' : low (x::xs) y = 0 := by simpa [low,h] using l
      rw [l,l',binom,Nat.zero_mul,Nat.zero_mul]
      cases k with
      | zero => rw [ways_cons,ite_eq_left (Nat.le_of_not_gt h)]; omega
      | succ k =>
        have p := ih tail k
        rw [l,binom,Nat.zero_mul,Nat.add_zero] at p
        rw [ways_succ,p]
        omega

def volume (k : Nat) : E n → Nat
  | [] => binom n k
  | y::ys => volume (k+1) ys - binom y.val (k+1) * volume 0 ys

theorem volume_eq (e : E n) (ord : sorted e) (k : Nat) :
    volume k e = ways (ground n) k e := by
  induction e generalizing k with
  | nil => rw [volume,ways_empty,ground_len]
  | cons y ys ih =>
    obtain ⟨late,tail⟩ := List.pairwise_cons.mp ord
    have h := relax (ground n) (List.pairwise_lt_finRange n) k y ys late
    rw [low_ground] at h
    rw [volume,ih tail,ih tail,h,Nat.add_sub_cancel]

end EMC.General.Cone
