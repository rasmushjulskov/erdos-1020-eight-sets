import FiniteEMC

/-! The double-counting identities through three draws are generalized
from Sampling.lean. A fourth draw gives the bound on 32 points. -/
namespace EMC.General.Draws
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {n : Nat}

def inside (a : E n) : Centres n := fun x => decide (x ∈ a)
def rest (xs a : E n) := xs.filter fun x => !(inside a x)
def disj (a b : E n) := avoids (inside a) b

theorem rest_length {xs a : E n} (nd : xs.Nodup) (ha : a.Sublist xs) :
    a.length + (rest xs a).length = xs.length := by
  have h := complementary xs (inside a)
  rw [General.image_eq nd ha (inside a) (by simp [inside])] at h
  exact h

theorem disj_spec (a b : E n) : disj a b = true ↔ Apart a b := by
  simp only [disj, avoids, List.all_eq_true, inside, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun h x hx hy => h x hy hx, fun h x hx hy => h x hy hx⟩

theorem symm (a b : E n) : disj a b = disj b a := by
  apply Bool.eq_iff_iff.mpr
  rw [disj_spec,disj_spec]
  exact ⟨fun h x hx hy => h x hy hx, fun h x hx hy => h x hy hx⟩

theorem neighbours (xs a : E n) (k : Nat) :
    (picks xs k).filter (disj a) = picks (rest xs a) k := filter_picks (inside a) xs k

theorem neighbour_mem {xs a b : E n} {k : Nat} :
    b ∈ picks (rest xs a) k ↔ b ∈ picks xs k ∧ Apart a b := by
  rw [← neighbours, List.mem_filter, disj_spec]

/-- Every k-set has the same number of disjoint k-sets. -/
theorem degree {xs a : E n} {k : Nat} (nd : xs.Nodup) (ha : a ∈ picks xs k) :
    (picks (rest xs a) k).length = binom (xs.length-k) k := by
  obtain ⟨sub, len⟩ := (mem_picks _ _ _).mp ha
  have hl := rest_length nd sub
  rw [picks_length,show (rest xs a).length = xs.length-k by omega]

/-- Sum over ordered disjoint pairs, then reverse the order of summation. -/
theorem regular {xs : E n} (nd : xs.Nodup) (k : Nat) (f : E n → Nat) :
    total (picks xs k) (fun a => total (picks (rest xs a) k) f) =
    binom (xs.length-k) k * total (picks xs k) f := by
  simp only [← neighbours, restricted]
  rw [interchange (picks xs k) (picks xs k) (fun a b => if disj a b then f b else 0), ← mul]
  apply Sampling.congr
  intro b hb
  calc
    _ = total (picks xs k) (fun a => if disj b a then f b else 0) := by
      apply Sampling.congr
      intro a _
      rw [symm a b]
    _ = _ := by
      rw [← restricted _ _ (fun _ => f b), neighbours, const, degree nd hb]

theorem two_draws {xs : E n} (nd : xs.Nodup) (k : Nat)
    (pos : 0 < binom (xs.length-k) k) (f g : E n → Nat) (c L : Nat)
    (h : ∀ a ∈ picks xs k, ∀ b ∈ picks xs k, Apart a b → L ≤ c + f a + g b) :
    (picks xs k).length*L ≤ (picks xs k).length*c + total (picks xs k) f + total (picks xs k) g := by
  let d := binom (xs.length-k) k
  have per : ∀ a ∈ picks xs k, d*L ≤ d*(c + f a) + total (picks (rest xs a) k) g := by
    intro a ha
    have hh := mono (picks (rest xs a) k) (f := fun _ => L) (g := fun b => c + f a + g b)
      (fun b hb => h a ha b (neighbour_mem.mp hb).1 (neighbour_mem.mp hb).2)
    rw [const, add, const, degree nd ha] at hh
    exact hh
  have agg := mono (picks xs k) (f := fun _ => d*L)
    (g := fun a => d*(c+f a) + total (picks (rest xs a) k) g) per
  rw [const, add, mul, add, const, regular nd] at agg
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (binom _ _) _, Nat.mul_assoc]
  exact agg

/-- Uniform three-slot marginal bound, proved just by double counting. -/
theorem three_draws {xs : E n} (nd : xs.Nodup) (k : Nat)
    (pos : 0 < binom (xs.length-k) k) (pos' : 0 < binom (xs.length-k-k) k)
    (f g h : E n → Nat) (L : Nat)
    (bound : ∀ a ∈ picks xs k, ∀ b ∈ picks xs k, ∀ c ∈ picks xs k,
      Apart a b → Apart a c → Apart b c → L ≤ f a + g b + h c) :
    (picks xs k).length*L ≤ total (picks xs k) f + total (picks xs k) g + total (picks xs k) h := by
  let d := binom (xs.length-k) k
  have per : ∀ a ∈ picks xs k, d*L ≤ d*f a + total (picks (rest xs a) k) g +
      total (picks (rest xs a) k) h := by
    intro a ha
    have hd := degree nd ha
    have hn : (rest xs a).Nodup := List.Nodup.sublist List.filter_sublist nd
    have hl := rest_length nd ((mem_picks _ _ _).mp ha).1
    have len := ((mem_picks _ _ _).mp ha).2
    have hp : 0 < binom ((rest xs a).length-k) k := by
      rw [show (rest xs a).length = xs.length-k by omega]
      exact pos'
    have hh := two_draws hn k hp g h (f a) L (by
      intro b hb c hc bc
      obtain ⟨ub,ab⟩ := neighbour_mem.mp hb
      obtain ⟨uc,ac⟩ := neighbour_mem.mp hc
      exact bound a ha b ub c uc ab ac bc)
    rw [hd] at hh
    exact hh
  have agg := mono (picks xs k) (f := fun _ => d*L)
    (g := fun a => d*f a + total (picks (rest xs a) k) g + total (picks (rest xs a) k) h) per
  rw [const, add, add, mul, regular nd, regular nd] at agg
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (binom _ _) _, Nat.mul_assoc]
  exact agg

def loss (F : Fam n) (a : E n) := if !(F a) then 1 else 0

theorem four_draws {r : Nat} {F : Fam n} (nf : Free r F)
    (pos : 0 < binom (n-r) r) (pos' : 0 < binom (n-r-r) r)
    (pos'' : 0 < binom (n-r-r-r) r) :
    binom n r ≤ 4 * total (edges n r) (loss F) := by
  let d := binom (n-r) r
  let f := loss F
  have per : ∀ a ∈ edges n r, d ≤ d*f a + 3*total (picks (rest (ground n) a) r) f := by
    intro a ha
    cases ea : F a with
    | false =>
      have eq : f a = 1 := by simp [f,loss,ea]
      rw [eq,Nat.mul_one]
      omega
    | true =>
      have hl := rest_length (nd_ground n) (sub ha)
      rw [len ha,ground_len] at hl
      have eq : (rest (ground n) a).length = n-r := by omega
      have hd : (picks (rest (ground n) a) r).length = d := by rw [picks_length,eq]
      have h := three_draws (xs:=rest (ground n) a) ((nd_ground n).sublist List.filter_sublist)
        r (by rw [eq]; exact pos') (by rw [eq]; exact pos'') f f f 1 (by
          intro b hb c hc e he bc be ce
          obtain ⟨mb,ab⟩ := neighbour_mem.mp hb
          obtain ⟨mc,ac⟩ := neighbour_mem.mp hc
          obtain ⟨me,ae⟩ := neighbour_mem.mp he
          have no := nf a b c e ⟨ha,ea⟩
          cases eb : F b <;> cases ec : F c <;> cases ee : F e <;>
            simp [f,loss,eb,ec,ee]
          exact no ⟨mb,eb⟩ ⟨mc,ec⟩ ⟨me,ee⟩ ab ac ae bc be ce)
      rw [hd,Nat.mul_one] at h
      omega
  have agg := mono (edges n r) (f:=fun _ => d)
    (g:=fun a => d*f a + 3*total (picks (rest (ground n) a) r) f) per
  rw [const,edges_len,add,mul,mul,edges,regular (nd_ground n),ground_len] at agg
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm, Nat.mul_comm (binom (n-r) r) (binom n r)]
  change binom n r * d ≤ 4 * (d * total (picks (ground n) r) f)
  change binom n r * d ≤ d * total (picks (ground n) r) f + 3 * (d * total (picks (ground n) r) f) at agg
  omega

end EMC.General.Draws

namespace EMC.General
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def Attained (n r m : Nat) : Prop := ∃ F : Fam n, Free r F ∧ size r F = m
def Maximum (n r m : Nat) : Prop :=
  (∀ F : Fam n, Free r F → size r F ≤ m) ∧ Attained n r m

theorem below {n r : Nat} (h : n < 4*r) : Maximum n r (binom n r) := by
  constructor
  · intro F _
    exact Nat.le_trans (List.length_filter_le F (edges n r)) (Nat.le_of_eq (edges_len _ _))
  · refine ⟨fun _ => true,?_,by rw [size,List.filter_eq_self.mpr (by simp),edges_len]⟩
    intro a b c d ma mb mc md ab ac ad bc bd cd
    exact Nat.not_le_of_lt h (four_room ma.1 mb.1 mc.1 md.1 ab ac ad bc bd cd)

theorem at32 : Maximum 32 8 (binom 31 8) := by
  constructor
  · intro F nf
    have le := Draws.four_draws nf (by decide +kernel) (by decide +kernel) (by decide +kernel)
    unfold Draws.loss at le
    rw [count] at le
    have hc : size 8 F + ((edges 32 8).filter fun a => !(F a)).length = binom 32 8 :=
      (complementary _ _).trans (edges_len _ _)
    have h32 : binom 32 8 = 10518300 := by decide +kernel
    have h31 : binom 31 8 = 7888725 := by decide +kernel
    omega
  · let T : Centres 32 := fun x => decide (x.val = 31)
    have len' : ((ground 32).filter fun x => !(T x)).length = 31 := by decide +kernel
    refine ⟨avoids T,?_,by rw [size,edges,filter_picks,picks_length,len']⟩
    intro a b c d ma mb mc md ab ac ad bc bd cd
    let pool := (ground 32).filter fun x => !(T x)
    have sub' {e : E 32} (m : InFam 8 (avoids T) e) : e ⊆ pool :=
      fun x hx => List.mem_filter.mpr ⟨mem_ground _,List.all_eq_true.mp m.2 x hx⟩
    have abc : (a ++ b ++ c).Nodup := add_nd (add_nd (edge_nd ma.1) (edge_nd mb.1) ab)
      (edge_nd mc.1) (by intro x hx; rcases List.mem_append.mp hx with h|h; exact ac x h; exact bc x h)
    have nd := add_nd abc (edge_nd md.1) (by
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (h|h)|h
      · exact ad x h
      · exact bd x h
      · exact cd x h)
    have le := nd.length_le_of_subset (List.append_subset.mpr
      ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨sub' ma,sub' mb⟩,sub' mc⟩,sub' md⟩)
    simp only [List.length_append,len ma.1,len mb.1,len mc.1,len md.1,pool,len'] at le
    omega

theorem sharp {n : Nat} (hn : 3 ≤ n) (r : Nat) : Attained n r (B n r) := by
  obtain ⟨a,nd,l,_⟩ := fresh (n:=n) [] 3 (by simpa)
  have h := (mask_size nd).trans l
  exact ⟨star (mask a),star_free _ h,star_size _ h _⟩

end EMC.General
