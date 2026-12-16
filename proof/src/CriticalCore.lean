import LinkTriple

/-! Any violation can be trimmed to a one-edge violation before shifting.
A first bad rank would require a large, uncovered deletion and a link
whose size exceeds the difference between the two extremal constructions. -/
namespace Erdos1020.FourBounds
open Finset Four Erdos1020Proof
open EMC.U.Projection.Concrete.FromFinset
variable {r : ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem tight (hr : 3 ≤ r) (bad : ¬ Critical r) :
    ∃ F : Family (4*r+1), Game F r ∧ F.card = star (4*r+1) r + 1 := by
  classical
  unfold Critical at bad
  push Not at bad
  obtain ⟨G,game,_,big⟩ := bad
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq
    (show star (4*r+1) r + 1 ≤ G.card by omega)
  have f : ¬ HasMatching A 4 := by
    rintro ⟨M,incl,c,p⟩
    exact game.free ⟨M,incl.trans sub,c,p⟩
  have u : ∀ a ∈ A, a.card = r := fun a ha => game.uniform a (sub ha)
  obtain ⟨F,eq,v,w,s⟩ := exists_leftShifted_matchingFree A u f
  exact ⟨F,⟨by omega,s,v,w⟩,eq.trans sz⟩

structure Obstruction (r : ℕ) (F : Family (4*r+1)) : Prop where
  game : Game F r
  size : F.card = star (4*r+1) r + 1
  uncovered : LargeCover F
  deletion_large : star (4*r) r < (part F false).card
  deletion_small : (part F false).card ≤ (4*r-1).choose r
  deletion_uncovered : LargeCover (part F false)
  link_large : star (4*r+1) r < (4*r-1).choose r + (part F true).card
  link_small : (part F true).card ≤ star (4*r) (r-1)
  mixed : ∀ e ∈ part F false, AvoidsThree (part F true) e

theorem core {k : ℕ} (hr : 3 ≤ k+1) (previous : Tail k) (bad : ¬ Critical (k+1)) :
    ∃ F : Family (4*(k+1)+1), Obstruction (k+1) F := by
  obtain ⟨F,g,sz⟩ := tight hr bad
  have du := deletion_size g
  have df := part_free g (by omega) false
  have lb := previous (4*(k+1)) (by omega) _ (link_size g) (part_free g (by omega) true)
  have db := (kleitman (r:=k+1) (by omega) rfl).1 _ du df
  have sum := split_card F
  have eq := star_pascal (r:=k) (n:=4*(k+1)) (by omega)
  have high : star (4*(k+1)) (k+1) < (part F false).card := by omega
  refine ⟨F,⟨g,sz,?_,high,db,?_,by omega,lb,fun _ e => link_avoids g (by omega) e⟩⟩
  · by_contra cov
    have := cover_bound (by omega) g.uniform cov
    omega
  · by_contra cov
    exact (Nat.not_le_of_lt high) (cover_bound (by omega) du cov)

theorem no_core {F : Family (4*r+1)} (obs : Obstruction r F) : ¬ Critical r := by
  intro test
  have cap := test F obs.game obs.uncovered
  rw [obs.size] at cap
  omega

theorem through_core (six : SixAt25) (seven : SevenAt29) (hr : 3 ≤ r)
    (test : ∀ t, 9 ≤ t → t ≤ r → ∀ F, ¬ Obstruction t F) : Tail r := by
  induction r, hr using Nat.le_induction with
  | base => exact level3
  | succ r hr ih =>
    by_cases small : r+1 ≤ 8
    · exact through_eight six seven (by omega) small
    have prev := ih (fun t lo hi => test t lo (by omega))
    apply up prev
    apply (boundary_iff (by omega)).mp
    by_contra bad
    obtain ⟨F,h⟩ := core (by omega) prev bad
    exact test (r+1) (by omega) le_rfl F h

theorem full_reduction (six : SixAt25) (seven : SevenAt29) :
    (∀ (r : ℕ), 3 ≤ r → ∀ n : ℕ, r*4-1 ≤ n →
      f n r 4 = max ((r*4-1).choose r) (n.choose r - (n-4+1).choose r)) ↔
    (∀ r : ℕ, 9 ≤ r → ∀ F, ¬ Obstruction r F) := by
  constructor
  · intro all r hr F obs
    exact no_core obs ((reduction six seven).mp all _ hr)
  · intro checks r hr n hn
    exact basic hr (by omega) (through_core six seven hr (fun t h _ => checks _ h) n)

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.core
#print axioms Erdos1020.FourBounds.full_reduction
