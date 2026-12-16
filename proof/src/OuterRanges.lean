import RestrictedEight

/-! Transform a bound on shifted families with two exterior members
into the sharp ordinary or restricted theorem, at any rank. -/
namespace Erdos1020.Exterior
open Finset Four Four.Next Erdos1020Proof
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n k r d j m : ℕ} {F : Family n}

/-- The two sources of loss are a single exterior member and the
stronger penalty that applies with at least two such members. -/
def Margin (n r j : ℕ) : Prop :=
  ∀ F : Family n, Legal F r → LargeCover F → F.card + j ≤ star n r

def StarResult (n r : ℕ) : Prop :=
  Sharp n r (star n r) ∧ ∀ F : Family n, Legal F r →
    (F.card = star n r ↔ ∃ T : Edge n, T.card = 3 ∧ F = meetFamily T r)

def MixedResult (n r : ℕ) : Prop :=
  NontrivialValue n r (hmBound n r) ∧
  ∀ F : Family n, (Legal F r ∧ LargeCover F) ∧ F.card = hmBound n r ↔ Mixed F r

theorem margin_of_many (hn : 4*(k+1) ≤ n) (h : ManyGap n (k+1) d)
    (pair : d + j ≤ penalty n (k+1)) (one : 1 + j ≤ (n-(k+1+3)).choose k) :
    Margin n (k+1) j := by
  intro F L C
  obtain ⟨G,sz,g,o⟩ := shifted_nontrivial (by omega) (by omega) L C
  by_cases two : 2 ≤ (outs G).card
  · have u := h _ g two
    omega
  · have u := g.outside_cost hn o
    rw [Nat.sub_sub] at u
    omega

theorem stars_of_margin (pos : 0 < j) (hn : 3 ≤ n)
    (h : Margin n r j) : StarResult n r := by
  constructor
  · refine ⟨?_,lowerStar hn r⟩
    intro F u f
    by_cases large : LargeCover F
    · have := h _ ⟨u,f⟩ large
      omega
    exact FourBounds.cover_bound hn u large
  intro F L
  constructor
  · intro full
    have small : ¬LargeCover F := by
      intro c
      have := h _ L c
      omega
    obtain ⟨T,sz,cov⟩ := (Four.large_iff hn).mp small
    exact ⟨T,sz,full_if_covered L.unif sz cov full⟩
  · rintro ⟨T,sz,rfl⟩
    exact meet_count sz

theorem mixed_of_many (hr : 6 ≤ k+1) (hn : 4*(k+1)+2 ≤ n) (hm : m ≤ n)
    (h : ManyGap n (k+1) d) (room : d ≤ (m-(k+1+4)).choose (k+1-2)) :
    MixedResult n (k+1) := by
  have p := exact_hm (k:=k) (by omega) (by omega)
    (ceiling_of_many (k:=k) (by omega) hm h room)
  have clas := mixed_types (by omega) (by omega) (by omega) p
    (form_of_many (k:=k) (by omega) (by omega) hm h room)
  refine ⟨p,?_⟩
  intro F
  have model : Models F (k+1) = Mixed F (k+1) := by
    unfold Models
    split_ifs <;> first | rfl | omega
  have eq : expected n (k+1) = hmBound n (k+1) := by
    unfold expected
    split_ifs <;> first | rfl | omega
  rw [← eq,← model]
  constructor
  · rintro ⟨⟨L,C⟩,high⟩
    exact (clas F L C).mp high
  · intro a
    obtain ⟨L,C,b⟩ := admissible_model (by omega) (by omega) a
    exact ⟨⟨L,C⟩,b⟩

theorem margin_of_mixed (h : MixedResult n r) (pos : 1 ≤ (n-(r+3)).choose (r-1)) :
    Margin n r ((n-(r+3)).choose (r-1) - 1) := by
  intro F L C
  have w := h.1.1 F L C
  unfold hmBound at w
  have ht := card_pos.mpr (show F.Nonempty by
    by_contra no
    exact C ∅ (by simp) (fun _ a => (no ⟨_,a⟩).elim))
  omega

theorem stars_of_mixed (h : MixedResult n (k+1)) (hm : m ≤ n)
    (c : 2 ≤ (m-(k+1+3)).choose k) : StarResult n (k+1) := by
  have big := c.trans (Nat.choose_le_choose k (Nat.sub_le_sub_right hm (k+1+3)))
  have num : 3 ≤ n := by
    by_contra! no
    rw [show n-(k+1+3)=0 by omega] at big
    cases k <;> simp at big
  apply stars_of_margin _ num (margin_of_mixed h (by simpa only [Nat.succ_sub_one] using (show 1 ≤ (n-(k+1+3)).choose k by omega)))
  simpa only [Nat.succ_sub_one] using (show 0 < (n-(k+1+3)).choose k - 1 by omega)

theorem at_boundary (hr : 0 < r)
    (check : (4*r-1).choose r + penalty (4*r) r ≤ star (4*r) r + d) :
    ManyGap (4*r) r d := by
  intro F G _
  exact (Nat.add_le_add_right ((kleitman hr rfl).1 F G.uniform G.free) _).trans check


theorem loose_bound {n k d b : ℕ} (hn : 4*(k+1) ≤ n) (gap : ManyGap n (k+1) d)
    (card : star n (k+1) ≤ b) (test : star n (k+1) + d ≤ b + penalty n (k+1)) :
    Claim n (k+1) b := by
  intro F u free
  by_cases large : LargeCover F
  · obtain ⟨G,sz,g,o⟩ := shifted_nontrivial (by omega) (by omega) ⟨u,free⟩ large
    by_cases two : 2 ≤ (outs G).card
    · have h := gap _ g two
      omega
    · have h := g.outside_cost hn o
      have pos : 1 ≤ (n-(k+1)-3).choose k := Nat.choose_pos (by omega)
      omega
  · exact (FourBounds.cover_bound (by omega) u large).trans card

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.stars_of_margin
#print axioms Erdos1020.Exterior.mixed_of_many
#print axioms Erdos1020.Exterior.at_boundary
