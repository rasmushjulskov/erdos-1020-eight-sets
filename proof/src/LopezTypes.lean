import LopezBridge

/-! Types extracted from Javi López's MIT-licensed sources at
cecc1105fd6f865d55176f30244e2793e35e76ed. The two
types below are explicit hypotheses. This module checks specialization. -/
namespace EMC.U.Projection.Concrete.FromFinset.Source
variable {n : ℕ}
def overlap (F : Finset (Finset (Fin n))) : Prop :=
  ∀ g : Fin 4 → Finset (Fin n), (∀ i, g i ∈ F) →
     ∃ i j : Fin 4, i ≠ j ∧ ∃ p, p ∈ g i ∧ p ∈ g j

def no_three (F : Finset (Finset (Fin n))) : Prop :=
  ∀ C : Finset (Fin n), C.card ≤ 3 → ∃ A ∈ F, ∀ p ∈ A, p ∉ C

def SixStatement : Prop := ∀ {n : ℕ}, 24 ≤ n →
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 6) ∧ overlap F ∧ no_three F ∧ F.card = b}
      (if n ≤ 25 then 100947 else n.choose 6 - (n-3).choose 6 + 1 - (n-9).choose 5)

def SevenStatement : Prop := ∀ n : ℕ,
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 7) ∧ overlap F ∧ F.card = m}
      (if n < 28 then n.choose 7 else
        max ((27 : ℕ).choose 7) (n.choose 7 - (n-3).choose 7))

theorem specialize (six : SixStatement) (seven : SevenStatement) :
    SixAt25 ∧ SevenAt29 :=
  ⟨six (n:=25) (by decide),seven 29⟩

theorem sufficient (six : SixStatement) (seven : SevenStatement) :
    General.Critical.Bound6 ∧ General.Critical.Bound7 :=
  lower (specialize six seven).1 (specialize six seven).2
end EMC.U.Projection.Concrete.FromFinset.Source
#print axioms EMC.U.Projection.Concrete.FromFinset.Source.sufficient
