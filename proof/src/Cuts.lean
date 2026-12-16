import Assembly
namespace EMC.U.Cuts
open Shadows
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
/-! Normalized V and W records. A move records the two block indices,
the active coordinate(s) being charged, and a checked shadow-table index.
The adjacent move of an original V row is a one-block comparison. -/
def unitAt (i : Nat) := 8^(10-i)
def digit (k i : Nat) := k / unitAt i % 8
def width (i : Nat) := if i < 3 then 1 else if i < 10 then 4 else 2
def labels := List.range 11
def active (k : Nat) := labels.filter fun i => decide (0 < digit k i ∧ digit k i < width i)
def legal (k : Nat) := decide (k < 8589934592) &&
  labels.all (fun i => decide (digit k i ≤ width i)) && (Sampling.total labels (digit k) == 8)

/-- The digits of the bridge profile are determined by the extremum
of the two prefix count sequences. -/
def bridge (low : Bool) (k j : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | n+1, i, u, v, prev =>
      let a := u + digit k i
      let b := v + digit j i
      let now := if low then max a b else min a b
      (now-prev)*unitAt i + bridge low k j n (i+1) a b now

def src (d : Nat) := d % 16
def dst (d : Nat) := d / 16 % 16
def mode (d : Nat) := d / 256 % 4
def index (d : Nat) := d / 1024
def dest (k d : Nat) := k - unitAt (src d) + unitAt (dst d)
def shape (d : Nat) := shapes[index d]?.getD ⟨0,0,0,0,0⟩
def group (d : Nat) :=
  if mode d = 1 then [src d] else if mode d = 2 then [dst d] else [src d,dst d]

def move (k d : Nat) :=
  let u := src d
  let v := dst d
  let s := shape d
  decide (u < 11) && decide (v < 11) && decide (u ≠ v) && decide (0 < mode d) &&
  decide (0 < digit k u) && decide (digit k v < width v) && decide (index d < shapes.length) &&
  (s.b == if mode d = 2 then 1 else width u) && (s.r == if mode d = 2 then 1 else digit k u) &&
  (s.d == if mode d = 1 then 1 else width v) && (s.s == if mode d = 1 then 0 else digit k v)

def consume : List Nat → List Nat → Bool
  | [], ys => ys.isEmpty
  | x::xs, ys => ys.contains x && consume xs (ys.erase x)

theorem consumed {xs ys} (ok : consume xs ys = true) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [consume] at ok ⊢
  | cons x xs ih =>
    simp only [consume,Bool.and_eq_true,List.contains_iff_mem] at ok
    exact (List.Perm.cons x (ih ok.2)).trans (List.perm_cons_erase ok.1).symm

theorem in_table {k d} (ok : move k d = true) : shape d ∈ shapes := by
  simp only [move,Bool.and_eq_true,decide_eq_true_eq] at ok
  have lt : index d < shapes.length := ok.1.1.1.1.2
  rw [shape,List.getElem?_eq_getElem lt]
  exact List.getElem_mem _

structure Cut where
  k : Nat
  p : Nat
  a : Nat
  ds : List Nat

def check (j : Nat) (low : Bool) (c : Cut) :=
  decide (0 < c.a) && legal c.k && (c.p == bridge low c.k j 11 0 0 0 0) &&
  c.ds.all (move c.k) && consume (c.ds.flatMap group) (active c.k)

structure Good (j : Nat) (low : Bool) (c : Cut) : Prop where
  pos : 0 < c.a
  profile : legal c.k = true
  hinge : c.p = bridge low c.k j 11 0 0 0 0
  moves : ∀ d ∈ c.ds, move c.k d = true
  partition : (c.ds.flatMap group).Perm (active c.k)
  shadows : ∀ d ∈ c.ds, shape d ∈ shapes

theorem spec {j low c} (ok : check j low c = true) : Good j low c := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨p,h⟩,q⟩,m⟩,a⟩ := ok
  exact ⟨p,h,q,m,consumed a,fun d hd => in_table (m d hd)⟩

theorem checked {j low cs} (ok : List.all cs (check j low) = true) :
    ∀ c ∈ cs, Good j low c := fun _ h => spec (List.all_eq_true.mp ok _ h)
end EMC.U.Cuts
#print axioms EMC.U.Cuts.spec
#check EMC.U.Cuts.spec
