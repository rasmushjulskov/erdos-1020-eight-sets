import Peel
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n r k : Nat} {f : Frame n}

def addAll {α : Type} : List α → (α → Option Nat) → Option Nat
  | [],_ => some 0
  | x::xs,g => combine (g x) (addAll xs g)
theorem added {α : Type} {xs : List α} {g : α → Option Nat} {v : Nat}
    (val : α → Nat) (ok : addAll xs g = some v)
    (h : ∀ x ∈ xs, ∀ w, g x = some w → val x = w) :
    total xs val = v := by
  induction xs generalizing v with
  | nil => exact Option.some.inj ok
  | cons x xs ih =>
    rw [addAll] at ok
    simp only [combine,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨l,hl,t,ht,e⟩ := ok
    rw [total,h x (List.mem_cons_self ..) l hl,ih ht (fun y hy => h y (List.mem_cons_of_mem _ hy)),e]

def drops (f : Frame n) (x : Small n) := f.bands.map (fun b => b.step x)
def part (f : Frame n) (k : Nat) (x : Small n) :=
  peel 40 (drops f x) (raw f x) (loose f) k
def byMarks (r : Nat) (f : Frame n) :=
  addAll (ways (marked f) r) fun k =>
    addAll (picks (marked f) k) (part f (r-k))
def multi (i : Nat) :=
  if i < 769 then byMarks 6 (sixAt i) == some (histogram i)
  else byMarks 7 (sevenAt i) == some (histogram i)
end EMC.U.Projection.Concrete.Blocks
