import EightSolution

/-!
Reader-facing statement using only Mathlib in its type. In particular
the unknown maximum, matching and family size are all specified here.
-/
namespace EightFiniteSets
open Erdos1020 EMC.U.Projection.Concrete.FromFinset

/-- Among all families of eight-element subsets containing no four
pairwise disjoint members, the following maximum is attained. -/
theorem maximum (n : ℕ) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
      (∀ a ∈ F, a.card = 8) ∧
      ¬ (∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧
      F.card = m}
      (if n ≤ 31 then n.choose 8 else if n = 32 then Nat.choose 31 8
       else n.choose 8 - (n-3).choose 8) := by
  have t := eight_literal Eight.six_certified Eight.seven_certified n
  constructor
  · obtain ⟨F,u,h,e⟩ := t.1
    exact ⟨F,u,(matching_iff u).mp h,e⟩
  · rintro b ⟨F,u,h,rfl⟩
    exact t.2 ⟨F,u,(matching_iff u).mpr h,rfl⟩

/-- Complete list of all maximizers including small ground sets. -/
theorem equality {n : ℕ} (F : Finset (Finset (Fin n)))
    (hu : ∀ a ∈ F, a.card = 8)
    (hf : ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
      (M : Set (Finset (Fin n))).Pairwise Disjoint) :
    F.card = (if n ≤ 31 then n.choose 8 else if n = 32 then Nat.choose 31 8
      else n.choose 8 - (n-3).choose 8) ↔
    (if n ≤ 31 then ∀ a, a ∈ F ↔ a.card = 8
      else if n = 32 then ∃ j : Fin n, ∀ a, a ∈ F ↔ a.card = 8 ∧ j ∉ a
      else ∃ T : Finset (Fin n), T.card = 3 ∧ ∀ a, a ∈ F ↔ a.card = 8 ∧ ¬ Disjoint a T) := by
  rw [← eight_all n]
  exact eight_equality hu hf

/-- A direct numerical version at the critical population. -/
theorem unique_triple_33 (F : Finset (Finset (Fin 33)))
    (hu : ∀ a ∈ F, a.card = 8)
    (hf : ¬ ∃ M : Finset (Finset (Fin 33)), M ⊆ F ∧ M.card = 4 ∧
      (M : Set (Finset (Fin 33))).Pairwise Disjoint)
    (large : 8030758 ≤ F.card) :
    ∃! T : Finset (Fin 33), T.card = 3 ∧ ∀ a ∈ F, ¬ Disjoint a T := by
  have high : Eight.starSize 33 < F.card + Eight.gap 33 := by
    rw [Eight.size33,Eight.gap33]
    omega
  obtain ⟨T,⟨size,sub⟩,unique⟩ := (eight_near (by decide) high).mp ⟨hu,hf⟩
  exact ⟨T,⟨size,fun _ ha => (Eight.mem_star.mp (sub ha)).2⟩,
    fun U h => unique U ⟨h.1,fun a ha => Eight.mem_star.mpr ⟨hu a ha,h.2 a ha⟩⟩⟩

open scoped Classical in
/-- A direct form of the counting formula. Its type needs no definitions
from this development or from the source conjecture. -/
theorem counts {n j : ℕ} (hn : 33 ≤ n) (hj : j <
      (if n = 33 then 474 else if n = 34 then 112101 else if n = 35 then 274870
       else (n-11).choose 7 - 1)) :
    let b := n.choose 8 - (n-3).choose 8
    ((((Finset.univ : Finset (Fin n)).powersetCard 8).powersetCard (b-j)).filter
      (fun F => ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint)).card = n.choose 3 * b.choose j := by
  dsimp only
  refine Eq.trans ?_ (eight_sharp_layers hn hj)
  apply congrArg Finset.card
  ext F
  rw [Eight.layer,Finset.mem_filter,Finset.mem_filter]
  rfl

/-- At the critical population the size of the first uncovered family,
measured downwards from the maximum, lies in the displayed interval. -/
theorem uncovered_boundary :
    ∃ d : ℕ, 474 ≤ d ∧ d ≤ 142506 ∧
      IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin 33)),
        (∀ a ∈ F, a.card = 8) ∧
        ¬ (∃ M : Finset (Finset (Fin 33)), M ⊆ F ∧ M.card = 4 ∧
          (M : Set (Finset (Fin 33))).Pairwise Disjoint) ∧
        (∀ T : Finset (Fin 33), T.card = 3 → ∃ a ∈ F, Disjoint a T) ∧
        F.card = m} (8031231 - d) := by
  obtain ⟨lo,hi⟩ := eight_first_33
  refine ⟨Eight.firstLoss 33,lo,hi,?_,?_⟩
  · obtain ⟨F,⟨u,f,nc⟩,eq⟩ := Eight.first_achieved (by decide : 33 ≤ 33)
    rw [Eight.size33] at eq
    exact ⟨F,u,f,nc,by omega⟩
  · rintro b ⟨F,u,f,nc,rfl⟩
    have q := eight_uncovered_33 u f nc
    have h := Eight.first_le (n:=33) (j:=8031231-F.card) (by decide)
      ⟨F,⟨u,f,nc⟩,by rw [Eight.size33]; omega⟩
    omega

/-- The uniform statement through rank eight, with all population sizes. -/
theorem four_maximum (r n : ℕ) (lo : 3 ≤ r) (hi : r ≤ 8) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
      (∀ a ∈ F, a.card = r) ∧
      ¬ (∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧ F.card = m}
      (if n < 4*r then n.choose r else if n = 4*r then (n-1).choose r
       else n.choose r - (n-3).choose r) := by
  constructor
  · by_cases small : n < 4*r
    · rw [ite_eq_left small]
      exact (Four.small small).2
    rw [ite_eq_right small]
    split
    · next eq => exact (Four.kleitman (by omega : 0 < r) eq.symm).2
    · exact Four.lowerStar (by omega : 3 ≤ n) r
  · rintro b ⟨F,u,f,rfl⟩
    rw [← four_all_sizes r n lo hi]
    exact FourBounds.lower F u f

/-- The exact maximum when every triple misses a member. -/
theorem restricted {n : ℕ} (hn : 36 ≤ n) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
      (∀ a ∈ F, a.card = 8) ∧
      ¬ (∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧
      (∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T) ∧ F.card = m}
      (n.choose 8 - (n-3).choose 8 + 1 - (n-11).choose 7) := by
  have v := eight_restricted hn
  constructor
  · obtain ⟨F,⟨u,f,h⟩,sz⟩ := v.1
    exact ⟨F,u,f,h,sz⟩
  · rintro b ⟨F,u,f,h,rfl⟩
    exact v.2 ⟨F,⟨u,f,h⟩,rfl⟩

/-- All extremizers of the restricted problem. The last condition E ⊆ a
means a = E since both sets have size eight. -/
theorem restricted_equality {n : ℕ} (hn : 36 ≤ n) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, a.card = 8) ∧
      ¬ (∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧
      (∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T) ∧
      F.card = n.choose 8 - (n-3).choose 8 + 1 - (n-11).choose 7) ↔
      ∃ (L : Finset (Fin n)) (x : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ x ∉ L ∧ E.card = 8 ∧ Disjoint E (insert x L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 8 ∧
          (¬ Disjoint a L ∨ (x ∈ a ∧ ¬ Disjoint a E) ∨ E ⊆ a) := by
  have v := eight_restricted_iff hn F
  constructor
  · rintro ⟨u,f,h,sz⟩
    obtain ⟨L,x,E,s,rfl⟩ := v.mp ⟨⟨u,f,h⟩,sz⟩
    exact ⟨L,x,E,s.two,s.separate,Exterior.size_eight s,s.away,fun _ => Four.hybrid_mem⟩
  · rintro ⟨L,x,E,sz,hx,he,d,mem⟩
    have eq : F = Four.hybrid L x E 8 := Finset.ext fun a => (mem a).trans Four.hybrid_mem.symm
    obtain ⟨⟨u,f,m⟩,h⟩ := v.mpr ⟨L,x,E,⟨sz,hx,d,by decide,Or.inl he⟩,eq⟩
    exact ⟨u,f,m,h⟩

open scoped Classical in
/-- Count at the first deficit for which families without a triple
transversal occur. The second summand counts all such families. -/
theorem first_exceptional_count {n : ℕ} (hn : 36 ≤ n) :
    let b := n.choose 8 - (n-3).choose 8
    ((((Finset.univ : Finset (Fin n)).powersetCard 8).powersetCard
      (b + 1 - (n-11).choose 7)).filter
      (fun F => ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint)).card =
      n.choose 3 * b.choose ((n-11).choose 7 - 1) +
        n.choose 2 * ((n-2) * (n-3).choose 8) := by
  dsimp only
  refine Eq.trans ?_ (eight_boundary_count hn)
  apply congrArg Finset.card
  ext F
  rw [Eight.layer,Finset.mem_filter,Finset.mem_filter]
  rfl

/-- At rank nine only the two stated populations are omitted. -/
theorem nine_maximum (n : ℕ) (known : n ≠ 37 ∧ n ≠ 38) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
      (∀ a ∈ F, a.card = 9) ∧
      ¬ (∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧ F.card = m}
      (if n < 36 then n.choose 9 else if n = 36 then Nat.choose 35 9
       else n.choose 9 - (n-3).choose 9) := by
  obtain ⟨cap,exist⟩ := nine_known n known
  refine ⟨exist,?_⟩
  rintro b ⟨F,u,f,rfl⟩
  exact cap F u f

theorem nine_equality {n : ℕ} (hn : 39 ≤ n) (F : Finset (Finset (Fin n)))
    (u : ∀ a ∈ F, a.card = 9)
    (f : ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
      (M : Set (Finset (Fin n))).Pairwise Disjoint) :
    F.card = n.choose 9 - (n-3).choose 9 ↔
      ∃ T : Finset (Fin n), T.card = 3 ∧ ∀ a : Finset (Fin n),
        a ∈ F ↔ a.card = 9 ∧ ¬ Disjoint a T := by
  rw [show (n.choose 9 - (n-3).choose 9) = Four.star n 9 from rfl,
    (nine_classified hn).2 F ⟨u,f⟩]
  constructor
  · rintro ⟨T,sz,rfl⟩
    exact ⟨T,sz,fun _ => Four.meet_mem⟩
  · rintro ⟨T,sz,g⟩
    exact ⟨T,sz,Finset.ext fun a => (g a).trans Four.meet_mem.symm⟩

/-- Upper bounds at the two remaining populations. -/
theorem nine_bounds {n : ℕ} (hn : n = 37 ∨ n = 38) (F : Finset (Finset (Fin n)))
    (u : ∀ a ∈ F, a.card = 9)
    (f : ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
      (M : Set (Finset (Fin n))).Pairwise Disjoint) :
    F.card ≤ if n = 37 then 73628232 else 93302284 := by
  rcases hn with rfl|rfl
  · exact Exterior.upper37 Eight.six_certified Eight.seven_certified F u f
  · exact Exterior.upper38 Eight.six_certified Eight.seven_certified F u f

theorem nine_restricted {n : ℕ} (hn : 42 ≤ n) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
      (∀ a ∈ F, a.card = 9) ∧
      ¬ (∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧
      (∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T) ∧ F.card = m}
      (n.choose 9 - (n-3).choose 9 + 1 - (n-12).choose 8) := by
  obtain ⟨cap,F,L,C,h⟩ :=
    (Exterior.restricted9 Eight.six_certified Eight.seven_certified hn).1
  refine ⟨⟨F,L.unif,L.free,(Exterior.large_iff_no_cover (by omega)).mp C,h⟩,?_⟩
  rintro b ⟨H,u,f,m,rfl⟩
  exact cap H ⟨u,f⟩ ((Exterior.large_iff_no_cover (by omega)).mpr m)

theorem nine_restricted_equality {n : ℕ} (hn : 42 ≤ n) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, a.card = 9) ∧
      ¬ (∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧
      (∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T) ∧
      F.card = n.choose 9 - (n-3).choose 9 + 1 - (n-12).choose 8) ↔
      ∃ (L : Finset (Fin n)) (x : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ x ∉ L ∧ E.card = 9 ∧ Disjoint E (insert x L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 9 ∧
          (¬ Disjoint a L ∨ (x ∈ a ∧ ¬ Disjoint a E) ∨ E ⊆ a) := by
  have v := (Exterior.restricted9 Eight.six_certified Eight.seven_certified hn).2 F
  constructor
  · rintro ⟨u,f,h,sz⟩
    obtain ⟨L,x,E,s,rfl⟩ := v.mp
      ⟨⟨⟨u,f⟩,(Exterior.large_iff_no_cover (by omega)).mpr h⟩,sz⟩
    have d := s.size.resolve_right (by simp)
    exact ⟨L,x,E,s.two,s.separate,d,s.away,fun _ => Four.hybrid_mem⟩
  · rintro ⟨L,x,E,sz,hx,he,d,mem⟩
    have eq : F = Four.hybrid L x E 9 := Finset.ext fun a => (mem a).trans Four.hybrid_mem.symm
    obtain ⟨⟨l,c⟩,h⟩ := v.mpr ⟨L,x,E,⟨sz,hx,d,by decide,Or.inl he⟩,eq⟩
    exact ⟨l.unif,l.free,(Exterior.large_iff_no_cover (by omega)).mp c,h⟩

open scoped Classical in
/-- Count labelled families with exactly m members. At the smallest
allowed size the hybrid families enter for the first time. -/
theorem nine_counts {n m : ℕ} (hn : 42 ≤ n)
    (hm : n.choose 9 - (n-3).choose 9 + 1 - (n-12).choose 8 ≤ m) :
    let b := n.choose 9 - (n-3).choose 9
    ((((Finset.univ : Finset (Fin n)).powersetCard 9).powersetCard m).filter
      (fun F => ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint)).card =
      n.choose 3 * b.choose m + if m = b + 1 - (n-12).choose 8
        then n.choose 2 * ((n-2) * (n-3).choose 9) else 0 := by
  dsimp only
  refine Eq.trans ?_ (Enumeration.count_nine Eight.six_certified Eight.seven_certified hn hm)
  apply congrArg Finset.card
  ext F
  rw [Enumeration.layer,Finset.mem_filter,Finset.mem_filter]
  rfl

open scoped Classical in
theorem nine_counts_early {n m : ℕ} (hn : 39 ≤ n) (hi : n ≤ 41)
    (hm : n.choose 9 - (n-3).choose 9 <
      m + (if n = 39 then 216149 else if n = 40 then 1696160 else 3633641)) :
    ((((Finset.univ : Finset (Fin n)).powersetCard 9).powersetCard m).filter
      (fun F => ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = 4 ∧
        (M : Set (Finset (Fin n))).Pairwise Disjoint)).card =
      n.choose 3 * (n.choose 9 - (n-3).choose 9).choose m := by
  refine Eq.trans ?_ (Enumeration.early_nine Eight.six_certified Eight.seven_certified hn hi hm)
  apply congrArg Finset.card
  ext F
  rw [Enumeration.layer,Finset.mem_filter,Finset.mem_filter]
  rfl

end EightFiniteSets
#check EightFiniteSets.maximum
#check EightFiniteSets.equality
#check EightFiniteSets.unique_triple_33
#print axioms EightFiniteSets.maximum
#print axioms EightFiniteSets.equality
#print axioms EightFiniteSets.unique_triple_33
#check EightFiniteSets.counts
#check EightFiniteSets.uncovered_boundary
#print axioms EightFiniteSets.counts
#print axioms EightFiniteSets.uncovered_boundary
#check EightFiniteSets.four_maximum
#print axioms EightFiniteSets.four_maximum
#check EightFiniteSets.restricted
#print axioms EightFiniteSets.restricted
#check EightFiniteSets.restricted_equality
#print axioms EightFiniteSets.restricted_equality
#check EightFiniteSets.first_exceptional_count
#print axioms EightFiniteSets.first_exceptional_count
#print axioms EightFiniteSets.nine_maximum
#print axioms EightFiniteSets.nine_equality
#print axioms EightFiniteSets.nine_bounds
#print axioms EightFiniteSets.nine_restricted
#print axioms EightFiniteSets.nine_restricted_equality
#print axioms EightFiniteSets.nine_counts
#print axioms EightFiniteSets.nine_counts_early
