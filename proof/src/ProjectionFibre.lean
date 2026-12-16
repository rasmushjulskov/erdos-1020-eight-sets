import ProjectionSum

/-! Exact numbers of source sets with each output profile. A branch
with required points T and optional points in W has a product of
binomial coefficients as its weight. -/
namespace Erdos1020.Block
open Four Finset
variable {n k r : ℕ} (C : Blocks n k) {F : Family n}
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
noncomputable section

def term (s d p : Profile k) : ℕ :=
  if ∀ i, d i ≤ p i then volume s (fun i => p i - d i) else 0

def mass (f : Profile k → ℕ) (r : ℕ) (s d : Profile k) : ℕ :=
  ∑ p ∈ plans k r, term s d p * f p

theorem single_mass {W T : Edge n} {l : ℕ} (sep : Disjoint T W) (sz : T.card + l = r)
    (f : Profile k → ℕ) :
    ∑ a ∈ W.powersetCard l, f (prof C (T ∪ a)) =
      mass f r (prof C W) (prof C T) := by
  have land (a) (ha : a ∈ W.powersetCard l) : prof C (T ∪ a) ∈ plans k r := by
    obtain ⟨inc,ka⟩ := mem_powersetCard.mp ha
    rw [plans_mem,total,card_union_of_disjoint (sep.mono_right inc),ka,sz]
  unfold mass
  rw [← sum_fiberwise_of_maps_to land]
  apply sum_congr rfl
  intro p hp
  have count : ((W.powersetCard l).filter (fun a => prof C (T ∪ a) = p)).card =
      term (prof C W) (prof C T) p := by
    unfold term
    split
    · next h =>
      have num : ∑ i, (p i - prof C T i) = l := by
        rw [sum_tsub_distrib univ (fun i _ => h i),total,(plans_mem p).mp hp]
        omega
      rw [← volume_eq C W (fun i => p i - prof C T i) num]
      apply congrArg Finset.card
      apply filter_congr
      intro a ha
      have dis := sep.mono_right (mem_powersetCard.mp ha).1
      constructor
      · intro e
        funext i
        have u := congrFun e i
        rw [prof_union C dis] at u
        exact (Nat.sub_eq_of_eq_add' u.symm).symm
      · intro e
        funext i
        rw [prof_union C dis,e]
        exact Nat.add_sub_of_le (h i)
    · next h =>
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun a ha => by
        obtain ⟨ma,eq⟩ := mem_filter.mp ha
        apply h
        intro i
        rw [← eq,prof_union C (sep.mono_right (mem_powersetCard.mp ma).1)]
        omega
  rw [← count]
  exact sum_const_nat fun a ha => congrArg f (mem_filter.mp ha).2

theorem pull_mark {W : Edge n} {x : Fin n} (hx : x ∈ W) (f g : Edge n → ℕ) :
    ∑ a ∈ W.powersetCard (r+1), (if x ∈ a then f a else g a) =
      (∑ a ∈ (W.erase x).powersetCard r, f (insert x a)) +
        ∑ a ∈ (W.erase x).powersetCard (r+1), g a := by
  let V := W.erase x
  have avoid {j} {a : Edge n} (ha : a ∈ V.powersetCard j) : x ∉ a :=
    fun m => notMem_erase _ _ ((mem_powersetCard.mp ha).1 m)
  have dis : Disjoint (V.powersetCard (r+1)) ((V.powersetCard r).image (insert x)) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact avoid ha (mem_insert_self _ _)
  have one : Set.InjOn (insert x) (↑(V.powersetCard r) : Set (Edge n)) := by
    intro a ha b hb eq
    simpa [avoid ha,avoid hb] using congrArg (fun c : Edge n => c.erase x) eq
  have splice : W.powersetCard (r+1) =
      V.powersetCard (r+1) ∪ (V.powersetCard r).image (insert x) := by
    have e : insert x V = W := insert_erase hx
    exact (congrArg (powersetCard (r+1)) e.symm).trans (powersetCard_succ_insert (notMem_erase _ _) r)
  rw [splice,sum_union dis,sum_image one,Nat.add_comm]
  apply congrArg₂ Nat.add
  · exact sum_congr rfl fun _ _ => ite_eq_left (mem_insert_self _ _)
  · exact sum_congr rfl fun _ h => ite_eq_right (avoid h)

namespace Sites
variable (s : Sites n)

def row (p : Profile k) : ℕ :=
  term (prof C (s.pool.erase s.x)) (prof C {s.a,s.x}) p +
  term (prof C ((s.pool.erase s.x).erase s.y)) (prof C {s.b,s.y}) p +
  term (prof C (((s.pool.erase s.x).erase s.y).erase s.w)) (prof C {s.c,s.w}) p +
  term (prof C (((s.pool.erase s.x).erase s.y).erase s.w)) (prof C {s.z}) p

theorem profile_sum (g : s.Good C) (f : Profile k → ℕ) :
    ∑ a ∈ s.pool.powersetCard (r+1), f (prof C (s.lift a)) =
      ∑ p ∈ plans k (r+2), s.row C p * f p := by
  let X := s.pool.erase s.x
  let Y := X.erase s.y
  let Z := Y.erase s.w
  have hx : s.x ∈ s.pool := g.clear (by simp [marks])
  have hy : s.y ∈ X := mem_erase.mpr ⟨g.xy.symm,g.clear (by simp [marks])⟩
  have hw : s.w ∈ Y := mem_erase.mpr ⟨g.yw.symm,mem_erase.mpr
    ⟨g.xw.symm,g.clear (by simp [marks])⟩⟩
  have cut (i : Fin n) (hi : i ∈ s.reserved) {A : Edge n} (inc : A ⊆ s.pool)
      {x} (mem : x ∈ A) :
      ∑ a ∈ (A.erase x).powersetCard r, f (prof C (insert i (insert x a))) =
        mass f (r+2) (prof C (A.erase x)) (prof C {i,x}) := by
    have no : i ∉ A := fun m => (mem_sdiff.mp (inc m)).2 hi
    have sep : Disjoint ({i,x} : Edge n) (A.erase x) := disjoint_insert_left.mpr
      ⟨fun h => no (mem_of_mem_erase h),disjoint_singleton_left.mpr (notMem_erase _ _)⟩
    have sz : ({i,x} : Edge n).card + r = r+2 := by
      have ne : i ≠ x := fun e => no (e.symm ▸ mem)
      simp [ne,Nat.add_comm]
    simpa only [insert_union,singleton_union] using single_mass C sep sz f
  have xx : X ⊆ s.pool := erase_subset _ _
  have yy : Y ⊆ s.pool := (erase_subset _ _).trans xx
  have zz : Z ⊆ s.pool := (erase_subset _ _).trans yy
  have last : ∑ a ∈ Z.powersetCard (r+1), f (prof C (insert s.z a)) =
      mass f (r+2) (prof C Z) (prof C {s.z}) := by
    have sep : Disjoint ({s.z} : Edge n) Z := disjoint_singleton_left.mpr
      (fun h => (mem_sdiff.mp (zz h)).2 (by simp [reserved]))
    simpa only [singleton_union] using single_mass C (l:=r+1) (r:=r+2) sep
      (by rw [card_singleton]; omega) f
  have form (a : Edge n) : f (prof C (s.lift a)) =
      if s.x ∈ a then f (prof C (insert s.a a))
      else if s.y ∈ a then f (prof C (insert s.b a))
      else if s.w ∈ a then f (prof C (insert s.c a))
      else f (prof C (insert s.z a)) := by
    unfold lift choice
    split_ifs <;> rfl
  simp_rw [form]
  rw [pull_mark hx,cut _ (by simp [reserved]) (Subset.refl _) hx,
    pull_mark hy,cut _ (by simp [reserved]) xx hy,
    pull_mark hw,cut _ (by simp [reserved]) yy hw,last]
  simp only [mass,row,X,Y,Z,Nat.add_mul,sum_add_distrib,Nat.add_assoc]

end Sites
end
end Erdos1020.Block
#print axioms Erdos1020.Block.Sites.profile_sum
