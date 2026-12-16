import Frontera

/-! Partitions of a finite set into arbitrary blocks, with an explicit
enumeration of occupation numbers. No constancy of membership within
a profile is assumed. -/
namespace Erdos1020.Block
open Four Finset
abbrev Profile (k : ℕ) := Fin k → ℕ
abbrev Blocks (n k : ℕ) := Fin n → Fin k
variable {n k r : ℕ} (C : Blocks n k)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def part (A : Edge n) (i : Fin k) := A.filter (fun x => C x = i)
def prof (A : Edge n) : Profile k := fun i => (part C A i).card
def volume (s p : Profile k) := ∏ i : Fin k, (s i).choose (p i)

theorem part_mem {A : Edge n} {x : Fin n} {i : Fin k} :
    x ∈ part C A i ↔ x ∈ A ∧ C x = i := mem_filter

theorem total (A : Edge n) : ∑ i, prof C A i = A.card := by
  simpa [prof,part] using (sum_fiberwise_of_maps_to (s:=A) (t:=univ) (g:=C)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ)))

theorem part_mono {A B : Edge n} (s : A ⊆ B) (i : Fin k) :
    part C A i ⊆ part C B i := filter_subset_filter _ s

theorem prof_union {A B : Edge n} (h : Disjoint A B) (i : Fin k) :
    prof C (A ∪ B) i = prof C A i + prof C B i := by
  unfold prof part
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

theorem prof_sdiff {A B : Edge n} (h : B ⊆ A) (i : Fin k) :
    prof C (A \ B) i = prof C A i - prof C B i := by
  have e := prof_union C (show Disjoint (A \ B) B from sdiff_disjoint) i
  rw [sdiff_union_of_subset h] at e
  omega

theorem prof_insert {A : Edge n} {x : Fin n} (h : x ∉ A) (i : Fin k) :
    prof C (insert x A) i = prof C A i + if C x = i then 1 else 0 := by
  rw [← union_singleton, prof_union C (disjoint_singleton_right.mpr h)]
  have e : part C {x} i = if C x = i then {x} else ∅ := by
    ext y
    by_cases a : C x = i <;> simp [part,a] <;> grind
  unfold prof
  rw [e]
  split <;> simp

def select (W : Edge n) (p : Profile k) :=
  Fintype.piFinset (fun i => (part C W i).powersetCard (p i))

theorem select_mem {W : Edge n} {p : Profile k} {v : Fin k → Edge n} :
    v ∈ select C W p ↔ ∀ i, v i ⊆ part C W i ∧ (v i).card = p i := by
  simp only [select,Fintype.mem_piFinset,mem_powersetCard]

theorem reunite (A : Edge n) : (univ : Finset (Fin k)).biUnion (part C A) = A := by
  ext x
  simp [part]

theorem recover {W : Edge n} {p : Profile k} {v : Fin k → Edge n}
    (h : v ∈ select C W p) : part C (univ.biUnion v) = v := by
  funext i
  ext x
  rw [part_mem,mem_biUnion]
  constructor
  · rintro ⟨⟨j,_,mem⟩,eq⟩
    have e := ((part_mem C).mp (((select_mem C).mp h j).1 mem)).2
    exact e.symm.trans eq ▸ mem
  · intro mem
    exact ⟨⟨i,mem_univ _,mem⟩,((part_mem C).mp (((select_mem C).mp h i).1 mem)).2⟩

theorem volume_eq (W : Edge n) (p : Profile k) (sz : ∑ i, p i = r) :
    ((W.powersetCard r).filter (fun a => prof C a = p)).card = volume (prof C W) p := by
  have h : (select C W p).card = volume (prof C W) p := by
    simp only [select,Fintype.card_piFinset,card_powersetCard,volume,prof]
  rw [← h]
  refine card_bij' (fun a _ => part C a) (fun v _ => univ.biUnion v) ?_ ?_
    (fun a _ => reunite C a) (fun _ hv => recover C hv)
  · intro a ha
    obtain ⟨mem,eq⟩ := mem_filter.mp ha
    exact (select_mem C).mpr fun i => ⟨part_mono C (mem_powersetCard.mp mem).1 i,
      congrFun eq i⟩
  · intro v hv
    have eq : prof C (univ.biUnion v) = p := by
      funext i
      unfold prof
      rw [recover C hv]
      exact ((select_mem C).mp hv i).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,eq⟩
    · intro x hx
      obtain ⟨j,_,mem⟩ := mem_biUnion.mp hx
      exact ((part_mem C).mp (((select_mem C).mp hv j).1 mem)).1
    · rw [← total C,eq,sz]

/-- All compositions of r into k slots, including zero parts. -/
def plans : (k : ℕ) → ℕ → Finset (Profile k)
  | 0, r => if r = 0 then {fun _ => 0} else ∅
  | k+1, r => ((range (r+1)).sigma fun i => plans k (r-i)).map
    ⟨fun z => Fin.cons z.1 z.2, by
      rintro ⟨x,a⟩ ⟨y,b⟩ h
      have e : x = y := by simpa using congrFun h 0
      have eq : a = b := by funext i; simpa using congrFun h i.succ
      simp only [e,eq]⟩

theorem plans_mem (p : Profile k) : p ∈ plans k r ↔ ∑ i, p i = r := by
  induction k generalizing r with
  | zero =>
    have e : p = fun _ => 0 := by funext i; exact Fin.elim0 i
    by_cases h : r = 0 <;> simp [plans,e,h,eq_comm]
  | succ k ih =>
    rw [plans,mem_map,Fin.sum_univ_succ]
    constructor
    · rintro ⟨⟨i,q⟩,h,rfl⟩
      simp only [mem_sigma,mem_range] at h
      have e : ∑ j, q j = r-i := (ih q).mp h.2
      have z : i < r+1 := h.1
      change (Fin.cons i q : Profile (k+1)) 0 + ∑ j : Fin k, (Fin.cons i q : Profile (k+1)) j.succ = r
      simp only [Fin.cons_zero,Fin.cons_succ,e]
      omega
    · intro h
      refine ⟨⟨p 0,Fin.tail p⟩,mem_sigma.mpr ⟨mem_range.mpr (show p 0 < r+1 by omega),?_⟩,
        Fin.cons_self_tail p⟩
      apply (ih (Fin.tail p)).mpr
      change ∑ i : Fin k, p i.succ = r - p 0
      omega

theorem by_profile (W : Edge n) (f : Profile k → ℕ) :
    ∑ a ∈ W.powersetCard r, f (prof C a) =
      ∑ p ∈ plans k r, volume (prof C W) p * f p := by
  have cover (a) (ha : a ∈ W.powersetCard r) : prof C a ∈ plans k r :=
    (plans_mem _).mpr ((total C a).trans (mem_powersetCard.mp ha).2)
  rw [← sum_fiberwise_of_maps_to cover]
  apply sum_congr rfl
  intro p hp
  rw [← volume_eq C W p ((plans_mem _).mp hp)]
  exact sum_const_nat (fun a ha => congrArg f (mem_filter.mp ha).2)

end Erdos1020.Block
#print axioms Erdos1020.Block.by_profile
