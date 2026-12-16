import ExactStatement

/-! Consumer tests outside the proof graph. State the extremal problem
with Finset membership and pairwise disjointness. No certificate, rank
bound or hypothesis about the family being shifted appears here. -/
namespace ReleaseTests
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def admissible {n : ℕ} (F : Family n) : Prop :=
  (∀ a ∈ F, a.card = 8) ∧
  ¬ (∃ M : Family n, M ⊆ F ∧ M.card = 4 ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint)

def attainable (n : ℕ) : Set ℕ := {m | ∃ F : Family n, admissible F ∧ F.card = m}

theorem exact_cardinality (n : ℕ) :
    IsGreatest (attainable n)
      (if n < 32 then n.choose 8 else if n = 32 then Nat.choose 31 8
       else n.choose 8 - (n-3).choose 8) := by
  simpa only [show n < 32 ↔ n ≤ 31 by omega, attainable, admissible, and_assoc]
    using EightFiniteSets.maximum n

theorem boundaries :
    IsGreatest (attainable 7) 0 ∧ IsGreatest (attainable 8) 1 ∧
    IsGreatest (attainable 31) 7888725 ∧ IsGreatest (attainable 32) 7888725 ∧
    IsGreatest (attainable 33) 8031231 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply (show ∀ n k, (if n < 32 then Nat.choose n 8 else if n = 32 then Nat.choose 31 8
      else Nat.choose n 8 - Nat.choose (n-3) 8) = k → IsGreatest (attainable n) k
      from fun n _ h => h ▸ exact_cardinality n)
    decide +kernel

theorem equality_above_boundary {n : ℕ} (hn : 33 ≤ n) (F : Family n) (h : admissible F) :
    F.card = n.choose 8 - (n-3).choose 8 ↔
      ∃ T : Finset (Fin n), T.card = 3 ∧ ∀ a, a ∈ F ↔ a.card = 8 ∧ ¬ Disjoint a T := by
  simpa only [ite_eq_right (show ¬ n ≤ 31 by omega), ite_eq_right (show n ≠ 32 by omega)]
    using EightFiniteSets.equality F h.1 h.2

theorem gap_at_33 (F : Family 33) (h : admissible F)
    (miss : ∀ T : Finset (Fin 33), T.card = 3 → ∃ a ∈ F, Disjoint a T) :
    F.card + 474 ≤ 8031231 := by
  have bound := Erdos1020.eight_uncovered_33 h.1 h.2 miss
  omega

theorem restricted_at_36 :
    IsGreatest {m : ℕ | ∃ F : Family 36, admissible F ∧
      (∀ T : Finset (Fin 36), T.card = 3 → ∃ a ∈ F, Disjoint a T) ∧ F.card = m} 15895485 := by
  have h := EightFiniteSets.restricted (n := 36) (by decide)
  rw [show Nat.choose 36 8 - Nat.choose (36-3) 8 + 1 - Nat.choose (36-11) 7 = 15895485
      by decide +kernel] at h
  simpa only [admissible, and_assoc] using h

#print axioms exact_cardinality
#print axioms boundaries
#print axioms equality_above_boundary
#print axioms gap_at_33
#print axioms restricted_at_36
end ReleaseTests
