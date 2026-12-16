import Critical

/-! A member using a label outside a chosen (4r−1)-point pool rules out
a large part of that clique. We count the missing sets by three draws. -/
namespace EMC.General.Critical
open Sampling
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n r : Nat} {F : Fam n}

def outside (r : Nat) (G : Fam n) (pool : E n) :=
  (((edges n r).filter G).filter fun a => !(a.all (mask pool))).length

def tailCount (r : Nat) (G : Fam n) := outside r G ((ground n).take (4*r-1))

theorem clique_account (r : Nat) (G : Fam n) (pool : E n) (sp : pool.Sublist (ground n)) :
    size r G + ((picks pool r).filter fun a => !(G a)).length =
    binom pool.length r + outside r G pool := by
  let T : Centres n := fun i => !(mask pool i)
  have actual : (ground n).filter (fun x => !(T x)) = pool :=
    image_eq (nd_ground _) sp _ (by simp [T,mask])
  have eq : (edges n r).filter (fun a => a.all (mask pool)) = picks pool r := by
    have same : (fun a => a.all (mask pool)) = avoids T := by
      funext a
      simp [T,avoids]
    rw [same,edges,filter_picks,actual]
  have h := complementary ((edges n r).filter G) (fun a => a.all (mask pool))
  have g : ((edges n r).filter G).filter (fun a => a.all (mask pool)) = (picks pool r).filter G := by
    rw [← eq,List.filter_filter,List.filter_filter]
    simp only [Bool.and_comm]
  rw [g] at h
  have hh := complementary (picks pool r) G
  rw [picks_length] at hh
  unfold size outside
  rw [← h, ← hh]
  rw [Nat.add_right_comm]

theorem clique_loss (nf : Free r F) (pool : E n) (sp : pool.Sublist (ground n))
    (room : pool.length + 1 = 4*r)
    (q : 0 < binom (3*r-r) r) (u : 0 < binom (3*r-r-r) r)
    {a : E n} (ma : InFam r F a) (out : ¬ a ⊆ pool) :
    3 * size r F + binom (3*r) r ≤ 3 * (binom pool.length r + outside r F pool) := by
  let common := pool.filter (mask a)
  have hc : common.Sublist a := by
    have eq : (ground n).filter (mask a) = a :=
      image_eq (nd_ground _) (sub ma.1) _ (by simp [mask])
    have h := sp.filter (mask a)
    rw [eq] at h
    exact h
  have few : common.length < a.length := by
    apply Nat.lt_of_not_ge
    intro ge
    have eq := hc.eq_of_length_le ge
    apply out
    rw [← eq]
    exact List.filter_sublist.subset
  let avail := pool.filter fun x => !(mask a x)
  have cover : common.length + avail.length = pool.length := complementary _ _
  rw [len ma.1] at few
  have enough : 3*r ≤ avail.length := by omega
  let xs := avail.take (3*r)
  have xl : xs.length = 3*r := by simp [xs,Nat.min_eq_left enough]
  have xa : xs.Sublist avail := List.take_sublist _ _
  have xp : xs.Sublist pool := xa.trans List.filter_sublist
  have nd := (nd_ground _).sublist (xp.trans sp)
  have valid (x : E n) (hx : x ∈ picks xs r) : x ∈ edges n r ∧ Apart a x := by
    obtain ⟨sx,lx⟩ := (mem_picks _ _ _).mp hx
    refine ⟨(mem_picks _ _ _).mpr ⟨sx.trans (xp.trans sp),lx⟩,?_⟩
    intro z za zx
    have h := (List.mem_filter.mp (xa.subset (sx.subset zx))).2
    simp [mask,za] at h
  have debt := Draws.three_draws nd r (by rw [xl]; exact q) (by rw [xl]; exact u)
    (Draws.loss F) (Draws.loss F) (Draws.loss F) 1 (by
      intro b hb c hc d hd bc bd cd
      obtain ⟨mb,ab⟩ := valid b hb
      obtain ⟨mc,ac⟩ := valid c hc
      obtain ⟨md,ad⟩ := valid d hd
      cases fb : F b <;> cases fc : F c <;> cases fd : F d <;> simp [Draws.loss,fb,fc,fd]
      exact nf _ _ _ _ ma ⟨mb,fb⟩ ⟨mc,fc⟩ ⟨md,fd⟩ ab ac ad bc bd cd)
  have hcount : total (picks xs r) (Draws.loss F) = ((picks xs r).filter (fun a => !(F a))).length := count _ _
  simp only [hcount,picks_length,xl,Nat.mul_one] at debt
  have inc : ((picks xs r).filter fun a => !(F a)).length ≤
      ((picks pool r).filter fun a => !(F a)).length := by
    apply ((picks_nodup nd r).sublist List.filter_sublist).length_le_of_subset
    intro b hb
    obtain ⟨h,f⟩ := List.mem_filter.mp hb
    obtain ⟨s,l⟩ := (mem_picks _ _ _).mp h
    exact List.mem_filter.mpr ⟨(mem_picks _ _ _).mpr ⟨s.trans xp,l⟩,f⟩
  rw [← clique_account _ _ _ sp]
  omega

theorem tail_ceiling (nf : Free r F) (room : 4*r-1 ≤ n) (pos : 0 < r)
    (q : 0 < binom (3*r-r) r) (u : 0 < binom (3*r-r-r) r) (m : Nat)
    (ceiling : binom (4*r-1) r ≤ m)
    (debt : 3 * (binom (4*r-1) r + tailCount r F) ≤ 3*m + binom (3*r) r) :
    size r F ≤ m := by
  let pool := (ground n).take (4*r-1)
  have sp : pool.Sublist (ground n) := List.take_sublist _ _
  have pl : pool.length = 4*r-1 := by simp [pool,ground_len,Nat.min_eq_left room]
  by_cases h : ∀ a, InFam r F a → a ⊆ pool
  · have no : outside r F pool = 0 := by
      unfold outside
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      intro a ha
      have sub' := h _ (List.mem_filter.mp ha)
      have good : a.all (mask pool) = true := List.all_eq_true.mpr (fun x hx => decide_eq_true (sub' hx))
      simp [good]
    have eq := clique_account r F pool sp
    rw [no,pl] at eq
    omega
  · apply Classical.byContradiction
    intro large
    apply h
    intro a ma
    apply Classical.byContradiction
    intro out
    have bound := clique_loss nf pool sp (by omega) q u ma out
    rw [pl] at bound
    change 3 * (binom (4*r-1) r + outside r F pool) ≤ _ at debt
    omega

theorem six_tail {G : Fam 25} (nf : Free 6 G) (low : tailCount 6 G ≤ 6188) :
    size 6 G ≤ 100947 := by
  apply tail_ceiling nf (by decide) (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
  have h : binom (4*6-1) 6 = 100947 := by decide +kernel
  have l : binom (3*6) 6 = 18564 := by decide +kernel
  omega

theorem seven_tail {G : Fam 29} (nf : Free 7 G) (low : tailCount 7 G ≤ 53710) :
    size 7 G ≤ 902980 := by
  apply tail_ceiling nf (by decide) (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
  have h : binom (4*7-1) 7 = 888030 := by decide +kernel
  have l : binom (3*7) 7 = 116280 := by decide +kernel
  omega

theorem eight_tail {G : Fam 33} (nf : Free 8 G) (low : tailCount 8 G ≤ 387189) :
    size 8 G ≤ 8030757 := by
  apply tail_ceiling nf (by decide) (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
  have h : binom (4*8-1) 8 = 7888725 := by decide +kernel
  have l : binom (3*8) 8 = 735471 := by decide +kernel
  omega

end EMC.General.Critical
