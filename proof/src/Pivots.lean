import SixLeaves

/-! Exact cardinalities of the two physical pivot fibres. -/
namespace EMC.Leaves
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def tag (i : Nat) (x : Point) := block x == i
def group (i : Nat) := points.filter (tag i)
def parts (bs : List Nat) := bs.flatMap group
def counts (bs : List Nat) (a : Edge) := bs.map fun i => (a.filter (tag i)).length
def test (bs p : List Nat) (a : Edge) := counts bs a == p
def product : List Nat → List Nat → Nat
  | [], [] => 1
  | b::bs, k::ks => binom (group b).length k * product bs ks
  | _, _ => 0

def sectionSize (xs : Edge) (r : Nat) (q : Family) := ((picks xs r).filter q).length
def restrict (p : Mask) (k : Nat) (q : Family) : Family :=
  fun a => ((a.filter p).length == k) && q a

theorem section_cons (x : Point) (xs : Edge) (r : Nat) (q : Family) :
    sectionSize (x::xs) (r+1) q =
      sectionSize xs (r+1) q + sectionSize xs r (fun a => q (x::a)) := by
  rw [sectionSize,picks,List.filter_append,List.length_append,List.filter_map,List.length_map]
  rfl

theorem outside_section (ys : Edge) (p : Mask) (off : ∀ x ∈ ys, p x = false)
    (k m : Nat) (q : Family) : sectionSize ys (k+m) (restrict p k q) =
      binom 0 k * sectionSize ys m q := by
  have none {a : Edge} {r : Nat} (ha : a ∈ picks ys r) : a.filter p = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx => by
      have := off x (((mem_picks _ _ _).mp ha).1.subset hx)
      simp [this])
  cases k with
  | zero =>
    rw [Nat.zero_add,binom,Nat.one_mul]
    have eq : ∀ a ∈ picks ys m, restrict p 0 q a = q a :=
      fun a ha => by simp [restrict,none ha]
    exact (compare_filters _ _ _ (fun a ha h => (eq a ha).symm.trans h)).2.mpr eq
  | succ k =>
    rw [binom,Nat.zero_mul,sectionSize,List.filter_eq_nil_iff.mpr]
    · rfl
    intro a ha
    simp [restrict,none ha]

theorem section_product (xs ys : Edge) (p : Mask) (q : Family)
    (onBlock : ∀ x ∈ xs, p x = true) (off : ∀ x ∈ ys, p x = false)
    (invariant : ∀ x ∈ xs, ∀ a, q (x::a) = q a) (k m : Nat) :
    sectionSize (xs ++ ys) (k+m) (restrict p k q) =
      binom xs.length k * sectionSize ys m q := by
  induction xs generalizing k with
  | nil => exact outside_section ys p off k m q
  | cons x xs ih =>
    have px := onBlock x (by simp)
    have qx := invariant x (by simp)
    have prev := ih (fun z hz => onBlock z (by simp [hz]))
      (fun z hz => invariant z (by simp [hz]))
    rw [List.cons_append,List.length_cons]
    cases k with
    | zero =>
      rw [Nat.zero_add,binom,Nat.one_mul]
      cases m with
      | zero => simp [sectionSize,picks_zero,List.filter_cons,restrict]
      | succ m =>
        have no : (fun a => restrict p 0 q (x::a)) = (fun _ => false) := by
          funext a
          simp [restrict,px]
        have h := prev 0
        rw [Nat.zero_add,show binom xs.length 0 = 1 by cases xs <;> rfl,Nat.one_mul] at h
        rw [section_cons,h,no]
        simp [sectionSize]
    | succ k =>
      have eq : (fun a => restrict p (k+1) q (x::a)) = restrict p k q := by
        funext a
        simp [restrict,px,qx]
      have h := prev (k+1)
      rw [Nat.succ_add] at h
      rw [Nat.succ_add,section_cons,eq,h,prev,binom,Nat.add_mul]

theorem on_group {i : Nat} {x : Point} (h : x ∈ group i) : block x = i :=
  beq_iff_eq.mp (List.mem_filter.mp h).2

theorem count_product (bs p : List Nat) (nd : bs.Nodup) (l : bs.length = p.length) :
    sectionSize (parts bs) p.sum (test bs p) = product bs p := by
  induction bs generalizing p with
  | nil => cases p <;> simp [product,parts,sectionSize,picks_zero,test,counts] at *
  | cons i bs ih =>
    cases p with
    | nil => simp at l
    | cons k ks =>
      obtain ⟨ni,nb⟩ := List.nodup_cons.mp nd
      have off : ∀ x ∈ parts bs, tag i x = false := by
        intro x hx
        obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hx
        have ne : j ≠ i := fun e => ni (e ▸ hj)
        simp [tag,on_group hx,ne]
      have inv : ∀ x ∈ group i, ∀ a, test bs ks (x::a) = test bs ks a := by
        intro x hx a
        have eq : counts bs (x::a) = counts bs a := by
          apply List.map_congr_left
          intro j hj
          have ne : i ≠ j := fun e => ni (e ▸ hj)
          simp [tag,on_group hx,ne]
        rw [test,test,eq]
      have eq : test (i::bs) (k::ks) = restrict (tag i) k (test bs ks) := by
        funext a
        apply Bool.eq_iff_iff.mpr
        simp [test,restrict,counts]
      have split : parts (i::bs) = group i ++ parts bs := by simp [parts]
      rw [eq,split,List.sum_cons,section_product (group i) (parts bs) (tag i) (test bs ks)
        (fun _ h => (List.mem_filter.mp h).2) off inv,ih ks nb (Nat.succ.inj l),product]

theorem pivot_sizes : (fiber pivot2827).length = 24576 ∧ (fiber pivot3131).length = 24576 := by
  have pt : parts (List.range 11) = points := by decide +kernel
  have one (p : List Nat) (l : p.length = 11) (s : p.sum = 8)
      (w : product (List.range 11) p = 24576) : (fiber p).length = 24576 := by
    have h := count_product (List.range 11) p (List.nodup_range) (by simp [l])
    rw [pt,s,w] at h
    exact h
  exact ⟨one _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    one _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem thresholds (F : Family) :
    (Low F pivot2827 46 ↔ missingOn F pivot2827 ≤ 11304) ∧
    (High F pivot2827 46 ↔ 11305 ≤ missingOn F pivot2827) ∧
    (Low F pivot3131 67 ↔ missingOn F pivot3131 ≤ 16465) ∧
    (High F pivot3131 67 ↔ 16466 ≤ missingOn F pivot3131) ∧
    (Low F pivot3131 49 ↔ missingOn F pivot3131 ≤ 12042) ∧
    (High F pivot3131 49 ↔ 12043 ≤ missingOn F pivot3131) := by
  unfold Low High
  rw [pivot_sizes.1,pivot_sizes.2]
  omega

end EMC.Leaves
