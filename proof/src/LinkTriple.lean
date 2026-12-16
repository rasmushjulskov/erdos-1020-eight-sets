import CriticalFour

/-! A mixed obstruction at the last point. An edge of the deletion
cannot be disjoint from three disjoint members of the link. Prefix counts
certify this directly, even though the three lifts share the last point. -/
namespace Erdos1020.FourBounds
open Finset Four
variable {n r : ℕ} {F : Family (n+1)}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem deletion_size (g : Game F r) : ∀ a ∈ part F false, a.card = r := by
  intro a ha
  have v := g.uniform _ (mem_part.mp ha)
  simpa [lifted] using v

theorem link_size (g : Game F (r+1)) : ∀ a ∈ part F true, a.card = r := by
  intro a ha
  have v := g.uniform _ (mem_part.mp ha)
  simp [lifted] at v
  exact v

def AvoidsThree (H : Family n) (e : Edge n) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, Disjoint a b → Disjoint a c → Disjoint b c →
    Disjoint a e → Disjoint b e → Disjoint c e → False

theorem low_cut {t : ℕ} (ht : t ≤ n) (j : Bool) (a : Edge n) :
    cut (lifted j a) t ⊆ a.map Fin.castSuccEmb := by
  intro y hy
  obtain ⟨m,ylt⟩ := mem_filter.mp hy
  have ne : y ≠ Fin.last n := fun h => by subst y; change n < t at ylt; omega
  unfold lifted at m
  split at m
  · exact (mem_insert.mp m).resolve_left ne
  exact m

theorem link_avoids (g : Game F r) (cap : 4*r ≤ n+1)
    {e : Edge n} (he : e ∈ part F false) : AvoidsThree (part F true) e := by
  intro a ha b hb c hc ab ac bc ae be ce
  apply g.no4 (mem_part.mp ha) (mem_part.mp hb) (mem_part.mp hc) (mem_part.mp he)
  intro t ht
  by_cases lt : t ≤ n
  · have sep {x y : Edge n} {i j : Bool} (h : Disjoint x y) :
        Disjoint (cut (lifted i x) t) (cut (lifted j y) t) :=
      Disjoint.mono (low_cut lt i x) (low_cut lt j y) ((disjoint_map _).mpr h)
    let A := cut (lifted true a) t
    let B := cut (lifted true b) t
    let C := cut (lifted true c) t
    let D := cut (lifted false e) t
    have d1 : Disjoint A B := sep ab
    have d2 : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨sep ac,sep bc⟩
    have d3 : Disjoint (A ∪ B ∪ C) D :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨sep ae,sep be⟩,sep ce⟩
    change A.card + B.card + C.card + D.card ≤ t
    rw [← card_union_of_disjoint d1,← card_union_of_disjoint d2,← card_union_of_disjoint d3]
    apply le_trans _ (card_range t).le
    apply card_le_card_of_injOn Fin.val
    · intro x hx
      change x ∈ A ∪ B ∪ C ∪ D at hx
      simp only [mem_union] at hx
      rcases hx with ((h|h)|h)|h <;> exact mem_range.mpr (mem_filter.mp h).2
    exact Fin.val_injective.injOn
  · have eq : t = n+1 := by omega
    subst t
    rw [occ_last,occ_last,occ_last,occ_last,g.uniform _ (mem_part.mp ha),
      g.uniform _ (mem_part.mp hb),g.uniform _ (mem_part.mp hc),g.uniform _ (mem_part.mp he)]
    omega

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.link_avoids
