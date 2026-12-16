import NineDepth

/-! The 38-point test. Its deletion must itself beat the conjectured
value on 37 points, so we can use all three packing tests on it. -/
namespace Erdos1020.FourBounds
open Finset Four Four.Next Erdos1020Proof Exterior
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {F : Family 38}

theorem wide38 (g : Game F 9) (high : 92404180 < F.card) :
    F.card + 4242078 ≤ 92404180 + (outs F).card := by
  have b : star 38 9 = 92404180 := by decide +kernel
  have big : LargeCover F := by
    by_contra cov
    exact high.not_ge ((cover_bound (by decide) g.uniform cov).trans b.le)
  obtain ⟨A,m,d⟩ := no_cover big (segment 38 3) (segment_count (by decide))
  have ext : (outs F).Nonempty := by
    rw [outs_eq g.uniform]
    exact ⟨A,mem_sdiff.mpr ⟨m,fun h => (meet_mem.mp h).2 d⟩⟩
  have h := g.outside_cost (k:=8) (by decide) ext
  change F.card + (38-9-3 : ℕ).choose 8 ≤ star 38 9 + (outs F).card at h
  rw [b,show (38-9-3 : ℕ).choose 8 = 1562275 by decide +kernel] at h
  have h₂ := paired (k:=7) g (by decide) (by omega)
  change F.card + penalty 38 9 ≤ star 38 9 + (outs F).card at h₂
  rw [b,show penalty 38 9 = 2042975 by decide +kernel] at h₂
  have k := Block.packed_38_9_5_7 g (by omega)
  rw [b] at k
  exact b ▸ Block.packed_38_9_5_8 g (by omega)

structure Test38 (F : Family 38) : Prop where
  game : Game F 9
  size : F.card = 92404181
  exterior : 4242079 ≤ (outs F).card
  filled : Block.Filled F 9 5 8
  deletion_min : 72730129 ≤ (part F false).card
  deletion_max : (part F false).card ≤ 73628232
  deletion_exterior : 3622035 ≤ (outs (part F false)).card
  deletion_filled : Block.Filled (part F false) 9 5 8
  link_min : 18775949 ≤ (part F true).card
  link_max : (part F true).card ≤ 19674052
  mixed : (part F true).card + 1397808 ≤ 20451816 + (outs (part F true)).card
  link_alternative : (part F true).card ≤ 19461969 ∨
    (part F true).card + 1705440 ≤ 20451816 + (outs (part F true)).card
  covered : ∀ T : Edge 37, T.card = 3 → part F true ⊆ meetFamily T 8 →
    (part F true).card ≤ 19054008 ∧ 73350173 ≤ (part F false).card

theorem test38 (six : SixAt25) (seven : SevenAt29) (g : Game F 9)
    (sz : F.card = 92404181) : Test38 F := by
  have del : Game (part F false) 9 := drop_game (k:=6) g (by decide)
  have link : Game (part F true) 8 := last_game (k:=6) g (by decide)
  have s := split_card F
  have b : star 37 8 = 20451816 := by decide +kernel
  have cap := tail8 six seven 37 (by decide) _ link.uniform link.free
  rw [b] at cap
  have dm := wide37 del (by omega)
  have fee := Block.mixed_37_9_5_8 g (by omega)
  rw [b] at fee
  have small : (part F true).card ≤ 19674052 := by
    by_cases two : 2 ≤ (outs (part F true)).card
    · have h := pair8_37 six seven _ link two
      rw [b,show penalty 37 8 = 834900 by decide +kernel] at h
      omega
    · omega
  have prev := loose_bound (k:=8) (b:=73628232) (by decide) (bound9x37 six seven)
    (by decide +kernel) (by decide +kernel) _ del.uniform del.free
  have w := wide38 g (by omega)
  refine ⟨g,sz,by omega,?_,by omega,prev,by omega,?_,by omega,small,fee,?_,?_⟩
  · apply Block.fills g (by decide) (by decide)
    rw [show Block.densePrefix 38 9 5 8 = 3068065 by decide +kernel]
    omega
  · apply Block.fills del (by decide) (by decide)
    rw [show Block.densePrefix 37 9 5 8 = 2670382 by decide +kernel]
    omega
  · by_cases h : (part F true).card ≤ 19461969
    · exact Or.inl h
    have d := Block.packed_37_8_5_8 link (by omega)
    rw [b] at d
    exact Or.inr (b ▸ Block.packed_37_8_4_6 link (by omega))
  · intro T ht cov
    have none : ¬ (outs (part F true)).Nonempty := by
      intro ext
      exact (link.has_core (by decide) ext).large (by decide) T ht.le
        (fun _ h => (meet_mem.mp (cov h)).2)
    rw [not_nonempty_iff_eq_empty.mp none,card_empty] at fee
    omega

theorem test38_iff (six : SixAt25) (seven : SevenAt29) :
    f 38 9 4 = 92404180 ↔ ∀ F : Family 38, ¬ Test38 F := by
  constructor
  · intro eq F t
    have h := lower F t.game.uniform t.game.free
    rw [eq,t.size] at h
    omega
  · intro test
    refine le_antisymm (upper_iff.mpr ?_) ((by decide +kernel :
      92404180 ≤ star 38 9).trans (star_le (by decide)))
    intro G u free
    by_contra no
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show 92404181 ≤ G.card by omega)
    have f : ¬ HasMatching A 4 := by
      rintro ⟨M,incl,c,p⟩
      exact free ⟨M,incl.trans sub,c,p⟩
    have v : ∀ a ∈ A, a.card = 9 := fun a ha => u a (sub ha)
    obtain ⟨F,eq,unif,hm,s⟩ := exists_leftShifted_matchingFree A v f
    exact test F (test38 six seven ⟨by decide,s,unif,hm⟩ (eq.trans sz))

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.wide38
#print axioms Erdos1020.FourBounds.test38
#print axioms Erdos1020.FourBounds.test38_iff
