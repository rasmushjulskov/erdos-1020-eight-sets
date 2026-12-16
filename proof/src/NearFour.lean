import QuantitativeFour
import CriticalExterior

/-! A quantitative result for arbitrary families on 33 points.
A family without any three-point cover loses at least 28,833 edges
inside every four-point star, measured from the conjectured maximum. -/
namespace EMC.FourCover
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open Move in
theorem four_gain {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    {T : Mask} (ht : maskSize T = 4) (cov : Covers F T) : card F + 28833 ≤ 8031231 := by
  obtain ⟨B,nb,cb,sb,mb⟩ := normalize nf nc T 4 (ht.trans (by decide +kernel))
  have covB := (miss_zero B _).mp (mb.trans ((miss_zero _ _).mpr cov))
  let P := fun G : Family => NoFour G ∧ Covers G (first 4) ∧ Private G ∧ card G = card F
  have start : P B := ⟨nb,covB,private_start covB cb,sb⟩
  obtain ⟨H,⟨nh,ch,ph,sh⟩,closed⟩ := terminal (k:=4) P start (by
    rintro G ⟨ng,cg,pg,sg⟩ i j lo lt
    exact ⟨compress_free i j ng,cover_stays cg lt,private_stays pg lo lt,
      (compress_size i j G).trans sg⟩)
  have larger : card H ≤ card (enlarge H) :=
    (compare_filters allEdges H (enlarge H) (by intro a _ ha; simp [enlarge,ha])).1
  let Q := fun G : Family => NoFour G ∧ Covers G (first 4) ∧ Full G ∧ card F ≤ card G
  have initial : Q (enlarge H) := ⟨safe nh ch ph closed,enlarge_cover ch,
    by intro a _ ha; simp [enlarge,ha],by omega⟩
  obtain ⟨G,⟨ng,cg,fg,sz⟩,st⟩ := terminal (k:=0) Q initial (by
    rintro A ⟨na,ca,fa,sa⟩ i j _ lt
    exact ⟨compress_free i j na,cover_stays ca lt,keep_full fa lt,by rw [compress_size];exact sa⟩)
  exact Nat.le_trans (Nat.add_le_add_right sz _) (shifted_four_gain (stable st) ng cg (full_exterior fg))

theorem triple_gain {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    {T : Mask} (ht : maskSize T = 3) : card F + 170544 ≤ 8031231 + misses F T := by
  have pos : 0 < misses F T :=
    Nat.pos_of_ne_zero (fun h => nc ⟨T,ht,(Move.miss_zero F T).mp h⟩)
  obtain ⟨e,he,h⟩ := List.length_filter_pos_iff.mp pos
  obtain ⟨yes,av⟩ := (Bool.and_eq_true _ _).mp h
  have debt := General.Critical.exterior_loss (k:=7) (n:=33) (F:=F) (T:=T) nf ht
    (e:=e) ⟨he,yes⟩ av (by decide +kernel) (by decide +kernel)
  have bin : binom (33-3-(7+1)) 7 = 170544 := by decide +kernel
  have star : General.B 33 (7+1) = 8031231 := by decide +kernel
  have eq : General.Critical.exterior (7+1) F T = misses F T := by
    unfold General.Critical.exterior misses card
    rw [List.filter_filter]
    simp only [Bool.and_comm]
    rfl
  rw [bin,star,eq] at debt
  exact debt

theorem quantitative {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    {T : Mask} (ht : maskSize T = 4) :
    card F + 28833 ≤ 8031231 + misses F T := by
  let H : Family := fun e => F e && Star T e
  have cov : Covers H T := fun _ _ h => ((Bool.and_eq_true _ _).mp h).2
  have free : NoFour H := by
    have sub : ∀ a, Member H a → Member F a :=
      fun _ m => ⟨m.1, ((Bool.and_eq_true _ _).mp m.2).1⟩
    intro a b c d ma mb mc md
    exact nf a b c d (sub a ma) (sub b mb) (sub c mc) (sub d md)
  have identity : card F = card H + misses F T := by
    simpa only [Star, Bool.not_not,H,misses] using split_card F (Star T)
  by_cases three : Covered H
  · obtain ⟨S,hs,c⟩ := three
    have debt := triple_gain nf nc hs
    have less : misses F S ≤ misses F T := by
      apply (compare_filters allEdges _ _ ?_).1
      intro e he yes
      obtain ⟨f,av⟩ := (Bool.and_eq_true _ _).mp yes
      cases t : avoids T e with
      | true => simp [f]
      | false =>
        have := c e he (by simp [H,Star,f,t])
        simp [Star,av] at this
    omega
  · have := four_gain free three ht cov
    omega

theorem exact_near33 {F : Family} (nf : NoFour F) {T : Mask} (ht : maskSize T = 4)
    (near : misses F T ≤ 28832) : card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) := by
  by_cases c : Covered F
  · exact covered_case c
  have h := quantitative nf c ht
  exact ⟨by omega,fun _ => by omega,full_card⟩

end EMC.FourCover
