import Critical

/-! A complete clique on 4r−1 labels fills the whole family. -/
namespace EMC.General.Critical
open Sampling
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n r : Nat} {F : Fam n}

theorem force_support (nf : Free r F) (pool : E n) (subpool : pool.Sublist (ground n))
    (full : ∀ a ∈ edges n r, a ⊆ pool → F a = true)
    (room : pool.length + 1 = 4*r)
    (p : 0 < binom (3*r) r) (q : 0 < binom (3*r-r) r) (u : 0 < binom (3*r-r-r) r)
    {a : E n} (ma : InFam r F a) : a ⊆ pool := by
  apply Classical.byContradiction
  intro out
  let common := pool.filter (mask a)
  have hc : common.Sublist a := by
    have eq : (ground n).filter (mask a) = a :=
      image_eq (nd_ground _) (sub ma.1) _ (by simp [mask])
    have h := subpool.filter (mask a)
    rw [eq] at h
    exact h
  have few : common.length < a.length := by
    apply Nat.lt_of_not_ge
    intro ge
    have eq := hc.eq_of_length_le ge
    apply out
    rw [← eq]
    exact List.filter_sublist.subset
  let available := pool.filter fun x => !(mask a x)
  have cover : common.length + available.length = pool.length := complementary _ _
  rw [len ma.1] at few
  have enough : 3*r ≤ available.length := by omega
  let xs := available.take (3*r)
  have xl : xs.length = 3*r := by simp [xs,Nat.min_eq_left enough]
  have xa : xs.Sublist available := List.take_sublist _ _
  have xp : xs.Sublist pool := xa.trans List.filter_sublist
  have nd := (nd_ground _).sublist (xp.trans subpool)
  have valid (x : E n) (hx : x ∈ picks xs r) : InFam r F x ∧ Apart a x := by
    obtain ⟨sx,lx⟩ := (mem_picks _ _ _).mp hx
    have legal : x ∈ edges n r := (mem_picks _ _ _).mpr ⟨sx.trans (xp.trans subpool),lx⟩
    refine ⟨⟨legal,full _ legal (sx.trans xp).subset⟩,?_⟩
    intro z za zx
    have h := (List.mem_filter.mp (xa.subset (sx.subset zx))).2
    simp [mask,za] at h
  have impossible := Draws.three_draws nd r (by rw [xl]; exact q) (by rw [xl]; exact u)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 (by
      intro b hb c hc d hd bc bd cd
      obtain ⟨mb,ab⟩ := valid b hb
      obtain ⟨mc,ac⟩ := valid c hc
      obtain ⟨md,ad⟩ := valid d hd
      exact False.elim (nf _ _ _ _ ma mb mc md ab ac ad bc bd cd))
  simp only [const,picks_length,xl,Nat.mul_zero,Nat.mul_one,Nat.zero_add] at impossible
  omega

theorem clique_size (nf : Free r F) (pool : E n) (sp : pool.Sublist (ground n))
    (full : ∀ a ∈ edges n r, a ⊆ pool → F a = true)
    (room : pool.length + 1 = 4*r)
    (p : 0 < binom (3*r) r) (q : 0 < binom (3*r-r) r) (u : 0 < binom (3*r-r-r) r) :
    size r F = binom pool.length r := by
  have supp {a : E n} (ma : InFam r F a) := force_support nf pool sp full room p q u ma
  let T : Centres n := fun i => !(mask pool i)
  have ident (a : E n) : avoids T a = true ↔ a ⊆ pool := by
    simp [avoids,T,mask,List.subset_def]
  have eq : (edges n r).filter F = (edges n r).filter (avoids T) := by
    apply List.filter_congr
    intro a ha
    apply Bool.eq_iff_iff.mpr
    rw [ident]
    exact ⟨fun h => supp ⟨ha,h⟩,full _ ha⟩
  have actual : (ground n).filter (fun x => !(T x)) = pool :=
    image_eq (nd_ground _) sp _ (by simp [T,mask])
  rw [size,eq,edges,filter_picks,actual,picks_length]

theorem six_clique {G : Fam 25} (sh : Shifted 6 G) (nf : Free 6 G)
    (yes : G Z6 = true) : size 6 G = 100947 := by
  let pool := (ground 25).take 23
  have c : ∀ a ∈ edges 25 6, a ⊆ pool → G a = true := by
    intro x hx small
    apply sh _ _ hx ⟨(mem_picks _ _ _).mpr (by decide +kernel),yes⟩
    have l := len hx
    have so := sorted_edge hx
    rcases x with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,t⟩⟩⟩⟩⟩⟩ <;> simp at l
    subst t
    have lo : ∀ i ∈ pool, i.val < 23 := by decide +kernel
    have := lo f (small (by simp))
    simp only [sorted,List.pairwise_cons,List.forall_mem_cons] at so
    simp [Z6,Earlier]
    omega
  exact (clique_size nf pool (List.take_sublist _ _) c (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

theorem seven_clique {G : Fam 29} (sh : Shifted 7 G) (nf : Free 7 G)
    (yes : G Z7 = true) : size 7 G = 888030 := by
  let pool := (ground 29).take 27
  have c : ∀ a ∈ edges 29 7, a ⊆ pool → G a = true := by
    intro x hx small
    apply sh _ _ hx ⟨(mem_picks _ _ _).mpr (by decide +kernel),yes⟩
    have l := len hx
    have so := sorted_edge hx
    rcases x with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
    subst t
    have lo : ∀ i ∈ pool, i.val < 27 := by decide +kernel
    have := lo g (small (by simp))
    simp only [sorted,List.pairwise_cons,List.forall_mem_cons] at so
    simp [Z7,Earlier]
    omega
  exact (clique_size nf pool (List.take_sublist _ _) c (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

def Z8 : E 33 := [23,24,25,26,27,28,29,30]

theorem eight_clique {G : Fam 33} (sh : Shifted 8 G) (nf : Free 8 G)
    (yes : G Z8 = true) : size 8 G = 7888725 := by
  let pool := (ground 33).take 31
  have c : ∀ a ∈ edges 33 8, a ⊆ pool → G a = true := by
    intro x hx small
    apply sh _ _ hx ⟨(mem_picks _ _ _).mpr (by decide +kernel),yes⟩
    have l := len hx
    have so := sorted_edge hx
    rcases x with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨h,t⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
    subst t
    have lo : ∀ i ∈ pool, i.val < 31 := by decide +kernel
    have := lo h (small (by simp))
    simp only [sorted,List.pairwise_cons,List.forall_mem_cons] at so
    simp [Z8,Earlier]
    omega
  exact (clique_size nf pool (List.take_sublist _ _) c (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

end EMC.General.Critical
