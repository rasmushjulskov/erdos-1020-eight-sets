import RankTransfer
import Frontera
import Margen5

/-! Common definitions and induction for four forbidden disjoint sets.
For n ≥ 4r+1 it suffices to establish the three-point-star bound on the
first population at each rank. Below this range the complete family or
the boundary clique is extremal. -/
namespace Erdos1020.FourBounds
open Finset Four Erdos1020Proof
open EMC.U.Projection.Concrete.FromFinset
variable {n r b : ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem upper_iff : f n r 4 ≤ b ↔ Claim n r b := by
  classical
  unfold Erdos1020.f
  generalize hp : (fun H : Finset (Finset (Fin n)) => ¬ H.HasHypergraphMatching 4) = P
  unfold Hypergraph.extremalNumber
  constructor
  · intro h F unif free
    apply le_trans _ h
    apply Finset.le_sup (f := Finset.card)
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _,unif a ha⟩),?_⟩
    rw [← hp]
    exact free
  · intro bound
    apply Finset.sup_le
    intro G hg
    obtain ⟨sub,free⟩ := mem_filter.mp hg
    rw [← hp] at free
    exact bound G (fun a ha => (mem_powersetCard.mp (mem_powerset.mp sub ha)).2) free

theorem lower (F : Family n) (u : ∀ a ∈ F, a.card = r) (h : ¬ HasMatching F 4) :
    F.card ≤ f n r 4 :=
  (upper_iff.mp (le_refl (f n r 4))) F u h

theorem sharp_eq (h : Sharp n r b) : f n r 4 = b := by
  obtain ⟨cap,F,u,hf,sz⟩ := h
  exact le_antisymm (upper_iff.mpr cap) (sz ▸ lower F u hf)

theorem star_le (hn : 3 ≤ n) : star n r ≤ f n r 4 := by
  obtain ⟨F,u,h,e⟩ := lowerStar hn r
  exact e ▸ lower F u h

theorem clique_le (hr : 0 < r) (hn : 4*r-1 ≤ n) : (4*r-1).choose r ≤ f n r 4 := by
  obtain ⟨F,u,h,e⟩ := lowerClique (n:=n) (r:=r) (4*r-1) hn (by omega)
  exact e ▸ lower F u h

theorem basic (hr : 3 ≤ r) (hn : 4*r-1 ≤ n) (claim : 4*r+1 ≤ n → Claim n r (star n r)) :
    f n r 4 = max ((r*4-1).choose r) (n.choose r - (n-4+1).choose r) := by
  rw [Nat.mul_comm r 4,show n-4+1 = n-3 by omega]
  change f n r 4 = max ((4*r-1).choose r) (star n r)
  apply le_antisymm _ (max_le (clique_le (by omega) hn) (star_le (by omega)))
  by_cases large : 4*r+1 ≤ n
  · exact (upper_iff.mpr (claim large)).trans (le_max_right _ _)
  by_cases eq : n = 4*r
  · rw [sharp_eq (kleitman (r:=r) (by omega) eq.symm),eq]
    exact le_max_left _ _
  rw [sharp_eq (small (by omega : n < 4*r)),show n = 4*r-1 by omega]
  exact le_max_left _ _

def Tail (r : ℕ) : Prop := ∀ n ≥ 4*r+1, Claim n r (star n r)

theorem up {r : ℕ} (prev : Tail r) (base : Claim (4*(r+1)+1) (r+1) (star (4*(r+1)+1) (r+1))) :
    Tail (r+1) := by
  apply Four.raise (by omega) (by omega) base
  intro n hn
  exact prev n (by omega)

theorem cover_bound {F : Family n} (hn : 3 ≤ n) (u : ∀ a ∈ F, a.card = r)
    (cov : ¬ LargeCover F) : F.card ≤ star n r := by
  classical
  unfold LargeCover at cov
  push Not at cov
  obtain ⟨C,c,h⟩ := cov
  obtain ⟨T,inc,_,ht⟩ := exists_subsuperset_card_eq (subset_univ C) c
    (by rwa [card_univ,Fintype.card_fin])
  have sub : F ⊆ meetFamily T r := by
    intro a ha
    exact meet_mem.mpr ⟨u a ha,fun d => h a ha (disjoint_of_subset_right inc d)⟩
  exact (card_le_card sub).trans (meet_count ht).le

theorem tail5 : Tail 5 := by
  intro n hn
  apply Four.close (by decide)
  intro F g
  have t := stable5 n hn F g
  omega

theorem tail6 (six : SixAt25) : Tail 6 := by
  apply up (r:=5) tail5
  change Claim 25 6 (star 25 6)
  intro F u f
  by_cases esc : LargeCover F
  · have hs : F.card ≤ 100947 := six.2 ⟨F,u,(Eight.overlap_iff (by decide) u).mpr f,
      Eight.cover_iff.mpr esc,rfl⟩
    exact hs.trans (by decide +kernel)
  exact cover_bound (by decide) u esc

theorem tail7 (six : SixAt25) (seven : SevenAt29) : Tail 7 := by
  apply up (r:=6) (tail6 six)
  change Claim 29 7 (star 29 7)
  intro F u f
  have h : F.card ≤ 902980 := by
    unfold SevenAt29 at seven
    rw [ceiling] at seven
    exact seven.2 ⟨F,u,(Eight.overlap_iff (by decide) u).mpr f,rfl⟩
  exact h.trans (by decide +kernel)

theorem tail8 (six : SixAt25) (seven : SevenAt29) : Tail 8 := by
  intro n hn
  have h := Eight1020Aux six seven n
  apply upper_iff.mp
  rw [h,ite_eq_right (by omega : ¬ n ≤ 31),ite_eq_right (by omega : n ≠ 32)]
  exact le_rfl
where
  Eight1020Aux (s : SixAt25) (t : SevenAt29) (m : ℕ) :
      f m 8 4 = if m ≤ 31 then m.choose 8 else if m = 32 then Nat.choose 31 8
        else m.choose 8 - (m-3).choose 8 :=
    supremum_eq (eight_literal s t m)

theorem through_eight (six : SixAt25) (seven : SevenAt29) (hr : 3 ≤ r) (hi : r ≤ 8) :
    Tail r := by
  have cases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact level3
  · exact level4
  · exact tail5
  · exact tail6 six
  · exact tail7 six seven
  · exact tail8 six seven

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.basic
#print axioms Erdos1020.FourBounds.through_eight
