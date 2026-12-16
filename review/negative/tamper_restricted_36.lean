import ExactStatement

/-! Negative control: increasing the restricted maximum at n = 36 by 1 must fail. -/
theorem tampered_restricted_36 :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin 36)),
      (∀ a ∈ F, a.card = 8) ∧
      ¬ (∃ M : Finset (Finset (Fin 36)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin 36))).Pairwise Disjoint) ∧
      (∀ T : Finset (Fin 36), T.card = 3 → ∃ a ∈ F, Disjoint a T) ∧
      F.card = m} 15895486 := by
  have h := EightFiniteSets.restricted (n := 36) (by decide)
  rw [show Nat.choose 36 8 - Nat.choose (36 - 3) 8 + 1 - Nat.choose (36 - 11) 7 = 15895486
      by decide +kernel] at h
  exact h
