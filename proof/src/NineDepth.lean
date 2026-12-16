import StripNumbers
import NextNumbers
import NineConstraints
import Beyond09

/-! A counterexample on 37 points would have to pass three successive
packing tests. We also obtain a separate test for 38 points. -/
namespace Erdos1020.FourBounds
open Finset Four Four.Next Erdos1020Proof Exterior
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

theorem wide37 {F : Family 37} (g : Game F 9) (high : 71952364 < F.card) :
    F.card + 2844270 ≤ 71952364 + (outs F).card := by
  have b : star 37 9 = 71952364 := by decide +kernel
  have big : LargeCover F := by
    by_contra cov
    exact high.not_ge ((cover_bound (by decide) g.uniform cov).trans b.le)
  obtain ⟨A,m,d⟩ := no_cover big (segment 37 3) (segment_count (by decide))
  have ext : (outs F).Nonempty := by
    rw [outs_eq g.uniform]
    exact ⟨A,mem_sdiff.mpr ⟨m,fun h => (meet_mem.mp h).2 d⟩⟩
  have h := g.outside_cost (k:=8) (by decide) ext
  change F.card + (37-9-3 : ℕ).choose 8 ≤ star 37 9 + (outs F).card at h
  rw [b,show (37-9-3 : ℕ).choose 8 = 1081575 by decide +kernel] at h
  have k := Block.packed_37_9_5_6 g (by omega)
  rw [b] at k
  have l := Block.packed_37_9_5_7 g (by omega)
  rw [b] at l
  exact b ▸ Block.packed_37_9_5_8 g (by omega)

theorem wide36 {F : Family 37} (q : Nine F) :
    (part F false).card + 1738386 ≤ 55576180 + (outs (part F false)).card := by
  have g : Game (part F false) 9 := drop_game (k:=6) q.obs.game (by decide)
  have e := q.deletion_exterior
  have m := q.deletion_min
  have h := Block.packed_36_9_5_6 g (by omega)
  have b : star 36 9 = 55576180 := by decide +kernel
  rw [b] at h
  exact b ▸ Block.packed_36_9_4_5 g (by omega)

structure DenseNine (F : Family 37) : Prop extends Nine F where
  many : 2844271 ≤ (outs F).card
  filled : Block.Filled F 9 5 8
  lower_exterior : 2232826 ≤ (outs (part F false)).card
  lower_filled : Block.Filled (part F false) 9 4 5
  mixed : (part F true).card + 912798 ≤ 16376184 + (outs (part F true)).card
  sparse_link : (part F true).card ≤ 15762123 ∨
    (part F true).card + 1217064 ≤ 16376184 + (outs (part F true)).card
  cover_limit : ∀ T : Edge 36, T.card = 3 → part F true ⊆ meetFamily T 8 →
    (part F true).card ≤ 15463386 ∧ 56488979 ≤ (part F false).card

theorem deeper {F : Family 37} (q : Nine F) : DenseNine F := by
  have g := q.obs.game
  have sz := q.size
  have big := wide37 g (by omega)
  have low := wide36 q
  have min := q.deletion_min
  have e : 2232826 ≤ (outs (part F false)).card := by omega
  have b : star 36 8 = 16376184 := by decide +kernel
  have c := Block.mixed_36_9_4_5 g (by omega)
  rw [b] at c
  have l : Game (part F true) 8 := last_game (k:=6) g (by decide)
  refine ⟨q,by omega,?_,e,?_,c,?_,?_⟩
  · apply Block.fills g (by decide) (by decide)
    rw [show Block.densePrefix 37 9 5 8 = 2670382 by decide +kernel]
    omega
  · apply Block.fills (drop_game (k:=6) g (by decide)) (by decide) (by decide)
    rw [show Block.densePrefix 36 9 4 5 = 1519045 by decide +kernel]
    omega
  · by_cases s : (part F true).card ≤ 15762123
    · exact Or.inl s
    have d := Block.packed_36_8_4_5 l (by omega)
    rw [b] at d
    exact Or.inr (b ▸ Block.packed_36_8_4_6 l (by omega))
  · intro T ht cov
    have none : ¬ (outs (part F true)).Nonempty := by
      intro ext
      exact (l.has_core (by decide) ext).large (by decide) T ht.le
        (fun _ h => (meet_mem.mp (cov h)).2)
    rw [not_nonempty_iff_eq_empty.mp none,card_empty] at c
    have s := split_card F
    omega

theorem dense_iff (six : SixAt25) (seven : SevenAt29) :
    (∀ n : ℕ, 35 ≤ n → f n 9 4 = max (Nat.choose 35 9) (n.choose 9 - (n-4+1).choose 9)) ↔
      (∀ F : Family 37, ¬ DenseNine F) := by
  rw [nine_iff six seven]
  exact ⟨fun h F x => h F x.toNine,fun h F x => h F (deeper x)⟩

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.wide37
#print axioms Erdos1020.FourBounds.deeper
#print axioms Erdos1020.FourBounds.dense_iff
