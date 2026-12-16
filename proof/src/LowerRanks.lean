import DeleteLink

namespace EMC.General
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {n r : Nat}

theorem binom_zero (m : Nat) : binom m 0 = 1 := by cases m <;> rfl
theorem binom_one (m : Nat) : binom m 1 = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [binom,binom_zero,ih]

theorem singleton_apart {a b : E n} (ha : a ∈ edges n 1) (hb : b ∈ edges n 1)
    (ne : a ≠ b) : Apart a b := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (len ha)
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (len hb)
  intro z hz hw
  exact ne (by rw [← List.eq_of_mem_singleton hz,← List.eq_of_mem_singleton hw])

theorem rank_one (hn : 3 ≤ n) : Upper n 1 := by
  intro F nf
  have eq : B n 1 = 3 := by rw [B,binom_one,binom_one]; omega
  rw [eq]
  let L := (edges n 1).filter F
  apply Classical.byContradiction
  intro bad
  have many : 4 ≤ L.length := Nat.lt_of_not_ge bad
  have four : (L.take 4).length = 4 := by simp [Nat.min_eq_left many]
  have nd : (L.take 4).Nodup := ((nd_edges n 1).sublist List.filter_sublist).sublist
    (List.take_sublist _ _)
  have incl : ∀ a ∈ L.take 4, InFam 1 F a :=
    fun a ha => List.mem_filter.mp ((List.take_sublist 4 L).subset ha)
  generalize L.take 4 = xs at four nd incl
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp at four
  subst t
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have ma := incl a (by simp)
  have mb := incl b (by simp)
  have mc := incl c (by simp)
  have md := incl d (by simp)
  exact nf a b c d ma mb mc md (singleton_apart ma.1 mb.1 nd.1.1)
    (singleton_apart ma.1 mc.1 nd.1.2.1) (singleton_apart ma.1 md.1 nd.1.2.2)
    (singleton_apart mb.1 mc.1 nd.2.1.1) (singleton_apart mb.1 md.1 nd.2.1.2)
    (singleton_apart mc.1 md.1 nd.2.2.1)

/-- Coordinate comparison on increasing lists. -/
def before : E n → E n → Bool
  | [], [] => true
  | x::xs, y::ys => decide (x.val ≤ y.val) && before xs ys
  | _, _ => false

theorem before_spec (a b : E n) : before a b = true ↔ Earlier a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [before,Earlier]
  | cons x a ih => cases b <;> simp [before,Earlier,ih]

theorem absent_bound {F : Fam n} (sh : Shifted r F) {e : E n}
    (he : e ∈ edges n r) (no : F e ≠ true) :
    size r F ≤ ((edges n r).filter (fun a => !(before e a))).length := by
  apply (compare_filters _ F _ ?_).1
  intro a ha fa
  have h : before e a ≠ true := fun h => no (sh _ _ he ⟨ha,fa⟩ ((before_spec _ _).mp h))
  simp [h]

theorem pair_base : Upper 13 2 := by
  intro F nf
  obtain ⟨G,ng,sz,cl⟩ := shift nf
  rw [← sz]
  have sh := stable cl
  have test (e : E 13) (he : e ∈ edges 13 2)
      (cnt : ((edges 13 2).filter (fun a => !(before e a))).length ≤ B 13 2)
      (bad : ¬size 2 G ≤ B 13 2) : InFam 2 G e := by
    refine ⟨he,Classical.byContradiction fun no => ?_⟩
    exact bad (Nat.le_trans (absent_bound sh he no) cnt)
  apply Classical.byContradiction
  intro bad
  exact ng _ _ _ _
    (test [0,7] (by decide +kernel) (by decide +kernel) bad)
    (test [1,6] (by decide +kernel) (by decide +kernel) bad)
    (test [2,5] (by decide +kernel) (by decide +kernel) bad)
    (test [3,4] (by decide +kernel) (by decide +kernel) bad)
    (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
    (by simp [Apart]) (by simp [Apart]) (by simp [Apart])

theorem propagate {m : Nat} (room : 4*r+4 ≤ m) (base : Upper m (r+1))
    (lower : ∀ n, m ≤ n → Upper n r) : ∀ n, m ≤ n → Upper n (r+1) := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact base
  | succ k ih => exact upper_step (n:=m+k) (Nat.le_trans room (Nat.le_add_right _ _)) ih (lower _ (Nat.le_add_right _ _))

theorem pairs (n : Nat) (hn : 13 ≤ n) : Upper n 2 :=
  propagate (r:=1) (m:=13) (by decide) pair_base (fun _ _ => rank_one (by omega)) n hn

def ShiftedUpper (n r : Nat) : Prop :=
  ∀ F : Fam n, Shifted r F → Free r F → size r F ≤ B n r

theorem unshift_upper (h : ShiftedUpper n r) : Upper n r := by
  intro F nf
  obtain ⟨G,ng,sz,cl⟩ := shift nf
  rw [← sz]
  exact h G (stable cl) ng

theorem target33 : B 33 8 = 8031231 := by decide +kernel

end EMC.General
