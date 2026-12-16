import Erdos1020
/-! Micro-distributions for deadline rows. Local labels are zero-based.
The sample is a multiset represented by a list with repetitions. -/
namespace EMC.U.Blocks
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev Pick := List Nat
abbrev Draw := List Pick
structure Slot where
  copies : Nat
  size : Nat
  num : Nat
  den : Nat
  fixed : Option Pick

structure Table where
  b : Nat
  slack : Nat
  slots : List Slot
  sample : List Draw

def domain (b : Nat) (s : Slot) : List Pick :=
  match s.fixed with
  | none => picks (List.range b) s.size
  | some e => [e]

def occ (x : Pick) (t : Nat) := (x.filter (fun z => decide (z < t))).length

def used (slots : List Slot) (xs : Draw) (t : Nat) :=
  total (slots.zip xs) fun p => p.1.copies * occ p.2 t

def validDraw (v : Table) (x : Draw) : Bool :=
  x.length == v.slots.length &&
  (v.slots.zip x).all (fun p => decide (p.2 ∈ domain v.b p.1) &&
    decide (p.2 ∈ picks (List.range v.b) p.1.size)) &&
  (List.range (v.b+1)).all (fun t => decide (used v.slots x t ≤ v.slack + t))

def freq (v : Table) (j : Nat) (x : Pick) := (v.sample.filter (fun r => r[j]? == some x)).length

def marginal (v : Table) (j : Nat) (s : Slot) :=
  decide (0 < s.copies) && decide (0 < s.den) && decide (0 < s.num) &&
    (domain v.b s).all (fun x =>
      decide (freq v j x * s.den * (domain v.b s).length ≤ s.num * v.sample.length))

def check (v : Table) : Bool :=
  decide (0 < v.sample.length) && (total v.slots Slot.copies == 4) &&
   v.sample.all (validDraw v) && v.slots.zipIdx.all (fun p => marginal v p.2 p.1)

structure Good (v : Table) : Prop where
  pos : 0 < v.sample.length
  mult : total v.slots Slot.copies = 4
  length : ∀ x ∈ v.sample, x.length = v.slots.length
  choices : ∀ x ∈ v.sample, ∀ p ∈ v.slots.zip x,
    p.2 ∈ domain v.b p.1 ∧ p.2 ∈ picks (List.range v.b) p.1.size
  deadlines : ∀ x ∈ v.sample, ∀ t, t ≤ v.b → used v.slots x t ≤ v.slack+t
  margins : ∀ p ∈ v.slots.zipIdx, 0 < p.1.copies ∧ 0 < p.1.den ∧ 0 < p.1.num ∧
    ∀ x ∈ domain v.b p.1,
      freq v p.2 x * p.1.den * (domain v.b p.1).length ≤ p.1.num * v.sample.length

theorem sound {v : Table} (ok : check v = true) : Good v := by
  simp only [check,validDraw,marginal,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨⟨⟨pos,mult⟩,draws⟩,marg⟩ := ok
  refine ⟨pos,mult,fun x h => (draws x h).1.1,fun x h => (draws x h).1.2,
    fun x h t le => (draws x h).2 _ (by omega),?_⟩
  intro p h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := marg p h
  exact ⟨a,b,c,d⟩

theorem tables {vs : List Table} (ok : vs.all check = true) : ∀ v ∈ vs, Good v :=
  fun _ h => sound (List.all_eq_true.mp ok _ h)
end EMC.U.Blocks
#print axioms EMC.U.Blocks.sound
