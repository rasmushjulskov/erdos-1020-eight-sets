import DobleInduccion
import FranjaSiete

/-!
A rank-independent version of the three-witness argument in Javi Lopez's
SeisMejorado and SeisPaso. The rank, the starting loss, the loss available
in the link, and the next loss are all parameters. This permits iteration
even when the previous rank has yet to reach its final bound.
-/
namespace Erdos1020.Exterior
open Finset Four Four.Next Erdos1020Proof
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n k r d e b : ℕ} {F : Family n} {H : Family (n+1)}

theorem drop_game (G : Game H (k+3)) (cap : 4*(k+3) ≤ n) :
    Game (part H false) (k+3) := by
  refine ⟨G.pos,part_shifted G.sh false,?_,part_free G (by omega) false⟩
  intro a ha
  simpa [lifted] using G.uniform _ (mem_part.mp ha)

theorem last_game (G : Game H (k+3)) (cap : 4*(k+3) ≤ n) :
    Game (part H true) (k+2) := by
  refine ⟨by omega,part_shifted G.sh true,?_,part_free G (by omega) true⟩
  intro a ha
  simpa [lifted] using G.uniform _ (mem_part.mp ha)

theorem common_bound (G : Game F (k+3)) (cap : k+5 ≤ n)
    (common : ∀ a ∈ outs F, strip n (k+5) ⊆ a) : (outs F).card ≤ n := by
  let C := strip n (k+5)
  have sz : C.card = k+2 := (strip_count (by omega) cap).trans (by omega)
  have sub : outs F ⊆ (univ : Edge n).image (fun x => insert x C) := by
    intro a ha
    have inc : C ⊆ a := common _ ha
    have t : a.card = k+3 := G.uniform _ (mem_filter.mp ha).1
    obtain ⟨x,hx⟩ := card_eq_one.mp
      (show (a \ C).card = 1 by rw [card_sdiff_of_subset inc,t,sz]; omega)
    exact mem_image.mpr ⟨x,mem_univ _,by rw [← singleton_union,← hx,sdiff_union_of_subset inc]⟩
  exact (card_le_card sub).trans ((card_image_le).trans (by simp))

theorem from_holes {c : ℕ} (G : Game F r) (cap : 3 ≤ n)
    (h : c ≤ (meetFamily (segment n 3) r \ F).card) :
    F.card + c ≤ star n r + (outs F).card := by
  rw [outs_eq G.uniform]
  have p := distance_id F (meetFamily (segment n 3) r)
  rw [meet_count (segment_count cap)] at p
  unfold distance at p
  omega

/-- Two distinct exteriors force two adjacent witnesses by compression. -/
theorem paired (G : Game F (k+2)) (cap : 4*(k+2)+1 ≤ n) (two : 2 ≤ (outs F).card) :
    F.card + penalty n (k+2) ≤ star n (k+2) + (outs F).card := by
  obtain ⟨A,B,a,b,ne,sz⟩ := near_pair G (by omega) two
  obtain ⟨am,ao⟩ := mem_filter.mp a
  obtain ⟨bm,bo⟩ := mem_filter.mp b
  have h := double_holes (t:=n-(k+6)) (k:=k) (outside_avoids _ ao) (outside_avoids _ bo)
    ((G.uniform _ am).trans (G.uniform _ bm).symm) ne (by omega) (by omega)
    (G.blocks am) (G.blocks bm)
  apply from_holes G (by omega)
  have p : penalty n (k+2) = twoLoss (n-(k+6)) k := by
    change (n-(k+5)).choose (k+1) + (n-(k+6)).choose k =
      (n-(k+6)).choose (k+1) + 2*(n-(k+6)).choose k
    rw [show n-(k+5)=n-(k+6)+1 by omega,Nat.choose_succ_succ, Nat.succ_eq_add_one]
    omega
  rw [p]
  exact h

/-- If the deletion has more than n exterior members, at least one of
them misses a point in the initial exterior (r−1)-set. Shifting that member
produces three different witnesses blocking triples in the link. -/
theorem wide_link (G : Game H (k+3)) (cap : 4*(k+3) ≤ n)
    (wide : n < (outs (part H false)).card) :
    (part H true).card + threeLoss (n-(k+7)) k ≤
      star n (k+2) + (outs (part H true)).card := by
  have gd := drop_game G cap
  have aux : ¬ (∀ a ∈ outs (part H false), strip n (k+5) ⊆ a) :=
    fun h => (Nat.not_le_of_lt wide) (common_bound gd (by omega) h)
  push Not at aux
  obtain ⟨a,ma,miss⟩ := aux
  obtain ⟨i,hi,abs⟩ := not_subset.mp miss
  obtain ⟨low,high⟩ := strip_mem.mp hi
  have bl (j : Fin n) (lo : k+4 ≤ j.val) (top : j.val < k+7) :
      Blocks (part H true) ((strip n (k+7)).erase j) :=
    G.blocks_link (by omega) (fill_strip gd (by omega) ma abs low (by omega) top)
  let x : Fin n := ⟨k+4,by omega⟩
  let y : Fin n := ⟨k+5,by omega⟩
  let z : Fin n := ⟨k+6,by omega⟩
  apply from_holes (last_game G cap) (by omega)
  apply triple_holes (t:=n-(k+7)) (k:=k) (x:=x) (y:=y) (z:=z)
    (strip_away (k+7)) (by rw [strip_count (by omega) (by omega)]; omega) (by omega)
    (strip_mem.mpr (by simp [x])) (strip_mem.mpr (by simp [y])) (strip_mem.mpr (by simp [z]))
    (by intro h; have := congrArg Fin.val h; simp [x,y] at this)
    (by intro h; have := congrArg Fin.val h; simp [x,z] at this)
    (by intro h; have := congrArg Fin.val h; simp [y,z] at this)
    (bl x (by simp [x]) (by simp [x])) (bl y (by simp [y]) (by simp [y])) (bl z (by simp [z]) (by simp [z]))

/-- An arithmetic recurrence with three cases. A small exterior is
charged directly. Otherwise a link with two exteriors pays its own penalty,
and a link with at most one exterior uses witnesses in the deletion. -/
theorem advance_by {m cost : ℕ} (cap : 4*(k+3) ≤ n) (base : ManyGap n (k+3) d)
    (prev : ManyGap n (k+2) b) (sparse : m+1 ≤ e)
    (wide : ∀ {H : Family (n+1)}, Game H (k+3) → m < (outs (part H false)).card →
      (part H true).card + cost ≤ star n (k+2) + (outs (part H true)).card)
    (large : twoLoss (n-(k+7)) k + d + b ≤ penalty n (k+2) + e)
    (few : twoLoss (n-(k+7)) k + d + 1 ≤ cost + e) :
    ManyGap (n+1) (k+3) e := by
  intro H G two
  by_cases sm : (outs H).card ≤ m+1
  · exact (paired (k:=k+1) G (by omega) two).trans
      (Nat.add_le_add_left (sm.trans sparse) _)
  have h0 := base _ (drop_game G cap) (deletion_pair (k:=k+2) G (by omega) two)
  have h1 : (part H true).card + twoLoss (n-(k+7)) k + d ≤ star n (k+2) + e := by
    by_cases many : 2 ≤ (outs (part H true)).card
    · have h := prev _ (last_game G cap) many
      omega
    have width : m < (outs (part H false)).card := by
      have u := split_card (outs H)
      rw [← outs_part H false (by omega),← outs_part H true (by omega)] at u
      omega
    have v := wide G width
    omega
  have v := split_card H
  rw [passage cap,star_pascal (r:=k+2) (by omega)]
  change H.card + (penalty n (k+3) + twoLoss (n-(k+7)) k) ≤ star n (k+3) + star n (k+2) + e
  omega

theorem advance (cap : 4*(k+3) ≤ n) (base : ManyGap n (k+3) d)
    (prev : ManyGap n (k+2) b) (sparse : n+1 ≤ e)
    (large : twoLoss (n-(k+7)) k + d + b ≤ penalty n (k+2) + e)
    (few : twoLoss (n-(k+7)) k + d + 1 ≤ threeLoss (n-(k+7)) k + e) :
    ManyGap (n+1) (k+3) e :=
  advance_by cap base prev sparse (fun G w => wide_link G cap w) large few

theorem single_or_many (cap : 4*(k+1) ≤ n) (g : ManyGap n (k+1) d)
    (room : d ≤ (n-(k+1+4)).choose (k+1-2) + e) (one : 1 ≤ e) :
    Omit n (k+1) (k+1+3) e := by
  intro F G ext
  by_cases two : 2 ≤ (outs F).card
  · have h := g F G two
    unfold penalty at h
    omega
  · have h := G.outside_cost cap ext
    rw [Nat.sub_sub] at h
    change F.card + (n-(k+1+3)).choose k ≤ star n (k+1) + e
    omega

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.advance
#print axioms Erdos1020.Exterior.single_or_many
