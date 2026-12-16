import AxisCost
namespace EMC.U.Cuts.SingleAxis
open Coordinate Shadows
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false

def slots (_k d : Nat) : List Nat :=
  List.range (if mode d = 1 then width (dst d)
    else if mode d = 2 then width (src d) else 1)

def forward (d : Nat) := decide (src d < dst d)
def select (d : Nat) (b : Edge) (bits : List Nat) : Edge :=
  if forward d then bits.map (fun x => b.getD x 0)
  else bits.reverse.map (fun x => b.reverse.getD x 0)

def fill (d z : Nat) (p : Pair) : Nat → Plan → Edge
  | _, [] => []
  | i, (b,n)::ps =>
    (if i == src d then
      if mode d == 2 then (if p.1.isEmpty then b.erase (b.getD z 0) else b)
      else select d b p.1
    else if i == dst d then
      if mode d == 1 then (if p.2.isEmpty then [] else [b.getD z 0])
      else select d b p.2
    else b.take n) ++ fill d z p (i+1) ps

def physical (k d z : Nat) (p : Pair) : Edge := fill d z p 0 (plan k)
def directed (b : Bool) (x y : Edge) := if b then Order.early x y else Order.early y x
def admissible (k d z : Nat) :=
  let f := physical k d z
  let s := shape d
  ((A s).map f).isPerm (bucket k) &&
  (A s).all (fun x =>
    (A s).all (fun y => !(precedes x y) || directed (forward d) (f x) (f y)) &&
    (B s).all (fun y => !(shadow x y) || directed (forward d) (f x) (f y)))
def check (k d : Nat) :=
  let s := shape d
  let zs := slots k d
  Walk.normal k && Walk.normal (dest k d) &&
  (zs.length > 0) && ((A s).length > 0) && ((B s).length > 0) &&
  common % (zs.length * (A s).length) == 0 &&
  zs.all (admissible k d) &&
  (zs.flatMap (fun z => (B s).map (physical k d z))).isPerm (bucket (dest k d))
def one : Cut → Bool
  | ⟨k,_,_,[d]⟩ => check k d
  | _ => true
end EMC.U.Cuts.SingleAxis
