import CriticalCore
import CoveredLink
import RestrictedEight

/-! A concrete next case. This file gives necessary conditions for
a counterexample on 37 points, and proves that excluding this one finite
configuration is equivalent to the entire rank-nine value assertion. -/
namespace Erdos1020.FourBounds
open Finset Four Four.Next Exterior
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family 37}

theorem covered_row_nine (o : Obstruction 9 F) (T : Edge 36) (ht : T.card = 3)
    (cov : part F true ⊆ meetFamily T 8) : (part F true).card ≤ 16030080 := by
  have ex : ∃ e ∈ part F false, Disjoint T e := by
    by_contra miss
    apply o.deletion_uncovered T ht.le
    exact fun e h d => miss ⟨e,h,d.symm⟩
  obtain ⟨e,he,de⟩ := ex
  have es : e.card = 9 := deletion_size o.game _ he
  have loss := covered_row (k:=7) ht cov de (o.mixed e he) (by rw [es]; decide)
  rw [es,show (36-(3+9) : ℕ).choose 7 = 346104 by decide +kernel,
    show Four.star 36 (7+1) = 16376184 by decide +kernel] at loss
  omega

/-- The deletion already exceeds its own star. The holes forced by
one exterior give a lower bound on the number of exterior members. -/
theorem deletion_many (o : Obstruction 9 F) :
    (part F false).card + 735471 ≤ 55576180 + (outs (part F false)).card := by
  have gd : Game (part F false) 9 := drop_game (k:=6) o.game (by decide)
  obtain ⟨a,ma,dis⟩ := no_cover o.deletion_uncovered (segment 36 3) (segment_count (by decide))
  have ext : (outs (part F false)).Nonempty := by
    rw [outs_eq gd.uniform]
    exact ⟨a,mem_sdiff.mpr ⟨ma,fun m => (meet_mem.mp m).2 dis⟩⟩
  have h := Game.outside_cost (k:=8) gd (by decide) ext
  rwa [show (36-(8+1)-3 : ℕ).choose 8 = 735471 by decide +kernel,
    show Four.star 36 (8+1) = 55576180 by decide +kernel] at h

theorem marked_nine (o : Obstruction 9 F) :
    (part F true).card + 511632 ≤ 16376184 + (outs (part F true)).card := by
  have dl : 55576180 < (part F false).card :=
    (show 55576180 = Four.star 36 9 by decide +kernel).trans_lt o.deletion_large
  have h := deletion_many o
  have big : sparseLimit 36 6 < (outs (part F false)).card := by
    rw [show sparseLimit 36 6 = 20475 by decide +kernel]
    omega
  have v := marked_link (k:=6) o.game (by decide) (by decide) big
  rwa [show markLoss (36-(6+8)) 6 6 = 511632 by decide +kernel,
    show Four.star 36 (6+2) = 16376184 by decide +kernel] at v

theorem limit_nine (six : SixAt25) (seven : SevenAt29) (o : Obstruction 9 F) :
    (part F true).card ≤ 15881745 := by
  by_cases many : 2 ≤ (outs (part F true)).card
  · have g : Game (part F true) 8 := last_game (k:=6) o.game (by decide)
    have h := pair8_36 six seven _ g many
    rw [show penalty 36 8 = 615296 by decide +kernel,
      show Four.star 36 8 = 16376184 by decide +kernel] at h
    omega
  · have h := marked_nine o
    omega

theorem covered_nine (o : Obstruction 9 F) (T : Edge 36) (ht : T.card = 3)
    (cov : part F true ⊆ meetFamily T 8) : (part F true).card ≤ 15864552 := by
  have g : Game (part F true) 8 := last_game (k:=6) o.game (by decide)
  have no : ¬ (outs (part F true)).Nonempty := by
    intro ext
    have large := (g.has_core (by decide) ext).large (by decide)
    exact large T ht.le (fun _ h => (meet_mem.mp (cov h)).2)
  have h := marked_nine o
  rw [not_nonempty_iff_eq_empty.mp no,card_empty] at h
  omega

theorem exterior_nine (o : Obstruction 9 F) :
    1427680 ≤ (outs F).card := by
  obtain ⟨a,ma,dis⟩ := no_cover o.uncovered (segment 37 3) (segment_count (by decide))
  have ext : (outs F).Nonempty := by
    rw [outs_eq o.game.uniform]
    exact ⟨a,mem_sdiff.mpr ⟨ma,fun m => (meet_mem.mp m).2 dis⟩⟩
  have h := Game.outside_cost (k:=8) o.game (by decide) ext
  rw [show (37-(8+1)-3 : ℕ).choose 8 = 1081575 by decide +kernel,
    show 8+1 = 9 by rfl] at h
  change F.card + 1081575 ≤ Four.star 37 9 + (outs F).card at h
  have sz : F.card = Four.star 37 9 + 1 := o.size
  have u := paired (k:=7) o.game (by decide) (by omega)
  rw [show 7+2 = 9 by rfl,show penalty 37 9 = 1427679 by decide +kernel] at u
  change F.card + 1427679 ≤ Four.star 37 9 + (outs F).card at u
  omega

/-- All indices are zero-based. The deletion and the link are taken at vertex 36. -/
structure Nine (F : Family 37) : Prop where
  obs : Obstruction 9 F
  size : F.card = 71952365
  deletion_min : 56070620 ≤ (part F false).card
  deletion_max : (part F false).card ≤ 70607460
  link_min : 1344905 ≤ (part F true).card
  link_max : (part F true).card ≤ 15881745
  exterior : 1427680 ≤ (outs F).card
  deletion_exterior : 1229911 ≤ (outs (part F false)).card
  mixed_bound : (part F true).card + 511632 ≤ 16376184 + (outs (part F true)).card
  covered : ∀ T : Edge 36, T.card = 3 → part F true ⊆ meetFamily T 8 →
    (part F true).card ≤ 15864552 ∧ 56087813 ≤ (part F false).card

theorem nine_of_bad (six : SixAt25) (seven : SevenAt29) (bad : ¬ Critical 9) :
    ∃ F : Family 37, Nine F := by
  obtain ⟨F,o⟩ := core (k:=8) (by decide) (tail8 six seven) bad
  have top : Four.star 37 9 = 71952364 := by decide +kernel
  have sz : F.card = 71952365 := o.size.trans (congrArg (· + 1) top)
  have small : (part F false).card ≤ 70607460 :=
    o.deletion_small.trans (by decide +kernel)
  have big := limit_nine six seven o
  have split := split_card F
  have h := deletion_many o
  refine ⟨F,⟨o,sz,by omega,small,by omega,big,exterior_nine o,by omega,marked_nine o,?_⟩⟩
  intro T ht cov
  have h := covered_nine o T ht cov
  exact ⟨h,by omega⟩

theorem nine_iff (six : SixAt25) (seven : SevenAt29) :
    (∀ n : ℕ, 35 ≤ n → f n 9 4 = max (Nat.choose 35 9) (n.choose 9 - (n-4+1).choose 9)) ↔
      (∀ F : Family 37, ¬ Nine F) := by
  constructor
  · intro all F bad
    have h := all 37 (by decide)
    rw [show max (Nat.choose 35 9) (Nat.choose 37 9 - (37-4+1 : ℕ).choose 9) = 71952364
      by decide +kernel] at h
    have huge := lower F bad.obs.game.uniform bad.obs.game.free
    rw [h,bad.size] at huge
    omega
  · intro test n hn
    have base : Critical 9 := by
      by_contra no
      obtain ⟨F,bad⟩ := nine_of_bad six seven no
      exact test F bad
    have next := up (r:=8) (tail8 six seven) ((boundary_iff (by decide : 3 ≤ 9)).mp base)
    exact basic (r:=9) (by decide) hn (next n)

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.covered_nine
#print axioms Erdos1020.FourBounds.nine_of_bad
#print axioms Erdos1020.FourBounds.nine_iff
