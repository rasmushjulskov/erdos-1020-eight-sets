import CliqueCap
import AlternativeRows

/-! Local premium calculations.  Labels in a packed edge occupy six
bits each, least significant slot first.  Every decoded edge must
pass the sublist test.  No external count is trusted. -/
namespace EMC.U.Projection.Pricing
open Assembly Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def unpack (n : Nat) : Edge :=
  (List.range 8).map (fun i => Fin.ofNat 33 (n / 64^i % 64))

def legal (e : Edge) : Bool := decide (e.Sublist points ∧ e.length = 8)
theorem edge {e} (h : legal e = true) : e ∈ allEdges :=
  (mem_picks _ _ _).mpr (of_decide_eq_true h)

structure Quote where
  code : Nat
  key : Nat
  volume : Nat
  count : Nat
  base : Nat
  partialOnly : Bool

def check (q : Quote) : Bool :=
  legal (unpack q.code) &&
  size (plan q.key) == 8 && volume (plan q.key) == q.volume &&
  decide (0 < q.volume ∧ q.volume ∣ common ∧ 0 < q.count) &&
  if q.partialOnly then
    extra (unpack q.code) q.key == q.count && known q.key == q.base
  else
    num (later (unpack q.code)) q.key == q.volume && q.count == q.volume && q.base == 0

def Details (q : Quote) : Prop :=
  unpack q.code ∈ allEdges ∧ Normal q.key ∧ (bucket q.key).length = q.volume ∧ 0 < q.count ∧
  (if q.partialOnly then
     extra (unpack q.code) q.key = q.count ∧ known q.key = q.base
   else
     (∀ x ∈ bucket q.key, Earlier (unpack q.code) x) ∧ q.count = q.volume ∧ q.base = 0)

theorem sound {q} (ok : check q = true) : Details q := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h,sz⟩,vol⟩,pos,dvd,count⟩,p⟩ := ok
  have ht := edge h
  have volEq : (bucket q.key).length = q.volume := (realize_length _).trans vol
  have mem : EdgesAt q.key := by
    intro x hx
    obtain ⟨sub,len⟩ := realize_mem hx
    rw [sites_plan] at sub
    exact (mem_picks _ _ _).mpr ⟨sub,len.trans sz⟩
  refine ⟨ht,⟨mem,volEq.symm ▸ pos,by rw [volEq]; exact dvd⟩,volEq,count,?_⟩
  cases b : q.partialOnly <;> simp only [b,Bool.false_eq_true,↓reduceIte,
    Bool.and_eq_true,beq_iff_eq] at p ⊢
  · obtain ⟨⟨all,n⟩,z⟩ := p
    rw [num_eq,← volEq] at all
    refine ⟨?_,n,z⟩
    intro x hx
    have test := List.length_filter_eq_length_iff.mp all x hx
    exact to_earlier ((Witness.length_free ht).trans (Witness.length_free (mem x hx)).symm)
      (Move.sorted_edge ht) (Move.sorted_edge (mem x hx))
      (fun i => of_decide_eq_true (at_point test i))
  · exact p

structure Fixed where
  code : Nat
  target : Nat

def fixed (p : Fixed) : Bool :=
  legal (unpack p.code) && legal (unpack p.target) &&
    testOn (later (unpack p.code)) (unpack p.target)
def Dominates (p : Fixed) : Prop :=
  unpack p.code ∈ allEdges ∧ unpack p.target ∈ allEdges ∧ Earlier (unpack p.code) (unpack p.target)
theorem fixed_sound {p} (ok : fixed p = true) : Dominates p := by
  obtain ⟨⟨x,y⟩,z⟩ := (show (_ ∧ _) ∧ _ from by simpa only [fixed,Bool.and_eq_true] using ok)
  have a := edge x
  have b := edge y
  exact ⟨a,b,to_earlier ((Witness.length_free a).trans (Witness.length_free b).symm)
    (Move.sorted_edge a) (Move.sorted_edge b) (fun i => of_decide_eq_true (at_point z i))⟩
end EMC.U.Projection.Pricing
#print axioms EMC.U.Projection.Pricing.sound
#print axioms EMC.U.Projection.Pricing.fixed_sound
