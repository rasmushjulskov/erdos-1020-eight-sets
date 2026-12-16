import CriticalClique
import CriticalExterior
import CriticalTail

/-! Exact interface to the two 29-point cases and four restricted 25-point cases.
All labels here start at zero. -/
namespace EMC.General.Critical
open Sampling
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem six_near {G : Fam 25} (nf : Free 6 G) (yes : G E6 = true)
    (small : exterior 6 G tri ≤ 2828) : size 6 G ≤ 100947 := by
  have debt := exterior_loss (k:=5) nf (T:=tri) (by decide +kernel)
    (e:=E6) ⟨(mem_picks _ _ _).mpr (by decide +kernel),yes⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bin : binom (25-3-(5+1)) 5 = 4368 := by decide +kernel
  have star : B 25 (5+1) = 102487 := by decide +kernel
  rw [bin,star] at debt
  simp only [Nat.reduceAdd] at debt
  omega

theorem seven_near {G : Fam 29} (nf : Free 7 G) (yes : G E7 = true)
    (small : exterior 7 G tri ≤ 27132) : size 7 G ≤ 902980 := by
  have debt := exterior_loss (k:=6) nf (T:=tri) (by decide +kernel)
    (e:=E7) ⟨(mem_picks _ _ _).mpr (by decide +kernel),yes⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bin : binom (29-3-(6+1)) 6 = 27132 := by decide +kernel
  have star : B 29 (6+1) = 902980 := by decide +kernel
  rw [bin,star] at debt
  simp only [Nat.reduceAdd] at debt
  omega

theorem partition_bound {n r : Nat} {G : Fam n} (nf : Free r G)
    (a : 0 < binom (n-r) r) (b : 0 < binom (n-r-r) r) (c : 0 < binom (n-r-r-r) r) :
    4 * size r G ≤ 3 * binom n r := by
  have le := Draws.four_draws nf a b c
  unfold Draws.loss at le
  rw [count] at le
  have hc : size r G + ((edges n r).filter fun a => !(G a)).length = binom n r :=
    (complementary _ _).trans (edges_len _ _)
  omega

theorem six_link {G : Fam 25} (nf : Free 6 G)
    (small : size 5 (link G) = 0) : size 6 G ≤ 100947 := by
  have b := partition_bound (deletion_free (r:=5) (n:=24) nf)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show binom 24 (5+1) = 134596 by decide +kernel] at b
  rw [size_split G 5]
  omega

theorem seven_link {G : Fam 29} (nf : Free 7 G)
    (small : size 6 (link G) ≤ 14950) : size 7 G ≤ 902980 := by
  have b := partition_bound (deletion_free (r:=6) (n:=28) nf)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show binom 28 (6+1) = 1184040 by decide +kernel] at b
  rw [size_split G 6]
  omega

def A6 : E 25 := [3,4,13,14,19,20]
def B6 : E 25 := [5,6,9,10,17,18]
def C6 : E 25 := [7,8,13,14,17,18]
def Y7 : E 29 := [5,6,13,14,19,20,25]

structure Candidate6 (G : Fam 25) : Prop where
  shifted : Shifted 6 G
  free : Free 6 G
  first : G E6 = true
  absent : G Z6 = false
  exteriorCount : 2829 ≤ exterior 6 G tri
  tail : 6189 ≤ tailCount 6 G
  last : 1 ≤ size 5 (link G)

structure Candidate7 (G : Fam 29) : Prop where
  shifted : Shifted 7 G
  free : Free 7 G
  first : G E7 = true
  absent : G Z7 = false
  exteriorCount : 27133 ≤ exterior 7 G tri
  tail : 53711 ≤ tailCount 7 G
  last : 14951 ≤ size 6 (link G)

theorem candidate6 {G : Fam 25} (sh : Shifted 6 G) (nf : Free 6 G)
    (yes : G E6 = true) (big : 100947 < size 6 G) : Candidate6 G := by
  refine ⟨sh,nf,yes,?_,?_,?_,?_⟩
  · cases h : G Z6 with
    | false => rfl
    | true => have := six_clique sh nf h; omega
  · exact Nat.lt_of_not_ge (fun low => Nat.not_le_of_lt big (six_near nf yes low))
  · exact Nat.lt_of_not_ge (fun low => Nat.not_le_of_lt big (six_tail nf low))
  · exact Nat.lt_of_not_ge (fun low => Nat.not_le_of_lt big (six_link nf (Nat.eq_zero_of_le_zero low)))

theorem candidate7 {G : Fam 29} (sh : Shifted 7 G) (nf : Free 7 G)
    (yes : G E7 = true) (big : 902980 < size 7 G) : Candidate7 G := by
  refine ⟨sh,nf,yes,?_,?_,?_,?_⟩
  · cases h : G Z7 with
    | false => rfl
    | true => have := seven_clique sh nf h; omega
  · exact Nat.lt_of_not_ge (fun low => Nat.not_le_of_lt big (seven_near nf yes low))
  · exact Nat.lt_of_not_ge (fun low => Nat.not_le_of_lt big (seven_tail nf low))
  · exact Nat.lt_of_not_ge (fun low => Nat.not_le_of_lt big (seven_link nf low))

structure Cases : Prop where
  inA : ∀ G, Candidate6 G → G A6 = true → size 6 G ≤ 100947
  outB : ∀ G, Candidate6 G → G A6 = false → G B6 = false → size 6 G ≤ 100947
  inC : ∀ G, Candidate6 G → G A6 = false → G B6 = true → G C6 = true → size 6 G ≤ 100947
  outC : ∀ G, Candidate6 G → G A6 = false → G B6 = true → G C6 = false → size 6 G ≤ 100947
  inY : ∀ G, Candidate7 G → G Y7 = true → size 7 G ≤ 902980
  outY : ∀ G, Candidate7 G → G Y7 = false → size 7 G ≤ 902980

theorem ranks_of_cases (c : Cases) : U.Assembly.Ranks := by
  apply ranks_iff.mpr
  constructor
  · intro G sh nf e
    apply Nat.le_of_not_gt
    intro big
    have d := candidate6 sh nf e big
    apply Nat.not_le_of_lt big
    cases a : G A6 with
    | true => exact c.inA G d a
    | false =>
      cases b : G B6 with
      | false => exact c.outB G d a b
      | true =>
        cases z : G C6 with
        | true => exact c.inC G d a b z
        | false => exact c.outC G d a b z
  · intro G sh nf e
    apply Nat.le_of_not_gt
    intro big
    have d := candidate7 sh nf e big
    apply Nat.not_le_of_lt big
    cases y : G Y7 with
    | true => exact c.inY G d y
    | false => exact c.outY G d y

theorem cases_iff_ranks : Cases ↔ U.Assembly.Ranks := by
  refine ⟨ranks_of_cases,?_⟩
  intro h
  obtain ⟨six,seven⟩ := ranks_iff.mp h
  have s (G) (d : Candidate6 G) := six _ d.shifted d.free d.first
  have t (G) (d : Candidate7 G) := seven _ d.shifted d.free d.first
  exact ⟨fun G d _ => s G d,fun G d _ _ => s G d,fun G d _ _ _ => s G d,
    fun G d _ _ _ => s G d,fun G d _ => t G d,fun G d _ => t G d⟩

end EMC.General.Critical
