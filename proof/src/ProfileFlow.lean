import ProjectionFibre

/-! Transport coefficients between adjacent profiles without division.
An arbitrary nonnegative weight function is safe. Invalid moves are
assigned zero weight on both sides. -/
namespace Erdos1020.Block
open Four Finset
variable {n k r : ℕ} {F : Family n} {C : Blocks n k}
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
noncomputable section

def possible (s p : Profile k) (i j : Fin k) : Prop :=
  p i < s i ∧ 0 < p j ∧ p j ≤ s j
instance (s p : Profile k) (i j : Fin k) : Decidable (possible s p i j) := by
  unfold possible
  infer_instance

theorem transport {s p : Profile k} {i j : Fin k} (ne : i ≠ j)
    (u : possible s p i j) :
    possible s (slide p i j) j i ∧ slide (slide p i j) j i = p ∧
      ∑ a, slide p i j a = ∑ a, p a := by
  obtain ⟨less,havej,cap⟩ := u
  constructor
  · simp only [possible,slide,ite_eq_right ne,ite_eq_right ne.symm,ite_true]
    omega
  constructor
  · funext a
    unfold slide
    split_ifs <;> subst_vars <;> omega
  · have eq (a : Fin k) : slide p i j a + (if a = j then 1 else 0) =
        p a + (if a = i then 1 else 0) := by
      by_cases ji : a = j
      · subst a
        simp [slide,ne,ne.symm]
        omega
      · simp [slide,ji,Ne.symm ji,eq_comm]
    have z := sum_congr (s₁:=univ) rfl (fun a _ => eq a)
    simpa [sum_add_distrib] using z

def debit (s : Profile k) (w : Profile k → ℕ) (i j : Fin k) (p : Profile k) :=
  if possible s p i j then w p else 0

def credit (s : Profile k) (w : Profile k → ℕ) (i j : Fin k) (q : Profile k) :=
  if possible s q j i then w (slide q j i) else 0

theorem compare_one (ordered : Monotone C) (G : Game F r)
    (w : Profile k → ℕ) {i j : Fin k} (lt : i < j) :
    ∑ p ∈ plans k r, debit (prof C univ) w i j p * count C F p ≤
      ∑ q ∈ plans k r, credit (prof C univ) w i j q * count C F q := by
  let s := prof C univ
  let U a b := (plans k r).filter (fun p => possible s p a b)
  have f {a b} (ne : a ≠ b) (p) (hp : p ∈ U a b) :
      slide p a b ∈ U b a ∧ slide (slide p a b) b a = p := by
    obtain ⟨size,v⟩ := mem_filter.mp hp
    obtain ⟨u,rev,num⟩ := transport ne v
    exact ⟨mem_filter.mpr ⟨(plans_mem _).mpr (num.trans ((plans_mem _).mp size)),u⟩,rev⟩
  simp only [debit,credit,ite_mul,zero_mul,← sum_filter]
  apply le_trans (b:=∑ p ∈ U i j, w p * count C F (slide p i j))
  · apply sum_le_sum
    intro p hp
    obtain ⟨low,high,_⟩ := (mem_filter.mp hp).2
    exact Nat.mul_le_mul_left _ (ordering ordered G ⟨lt,low,high⟩)
  · apply le_of_eq
    refine sum_bij' (fun p _ => slide p i j) (fun q _ => slide q j i)
      (fun p h => (f lt.ne p h).1) (fun q h => (f lt.ne.symm q h).1)
      (fun p h => (f lt.ne p h).2) (fun q h => (f lt.ne.symm q h).2) ?_
    intro p hp
    rw [(f lt.ne p hp).2]

abbrev Flow (k : ℕ) := Fin k → Profile (k+1) → ℕ

def outgoing (s : Profile (k+1)) (w : Flow k) (p : Profile (k+1)) :=
  ∑ i : Fin k, debit s (w i) i.castSucc i.succ p

def incoming (s : Profile (k+1)) (w : Flow k) (p : Profile (k+1)) :=
  ∑ i : Fin k, credit s (w i) i.castSucc i.succ p

theorem compare_all {D : Blocks n (k+1)} (ordered : Monotone D) (G : Game F r)
    (w : Flow k) :
    ∑ p ∈ plans (k+1) r, outgoing (prof D univ) w p * count D F p ≤
      ∑ q ∈ plans (k+1) r, incoming (prof D univ) w q * count D F q := by
  simp only [outgoing,incoming,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun i _ => compare_one ordered G (w i) (i:=i.castSucc) (j:=i.succ) Fin.castSucc_lt_succ

end
end Erdos1020.Block
#print axioms Erdos1020.Block.compare_all
