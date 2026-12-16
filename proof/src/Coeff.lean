import Variation

/- A sparse list represents a signed linear form. An arbitrary regrouping
is sound if it preserves evaluation at every vector. No sortedness premise
or probabilistic equality test is needed. -/
namespace EMC.U.Cuts.Account
open Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
abbrev Entry := Nat × Int
abbrev Terms := List Entry
def total (m : Vector) (xs : Terms) := Z xs fun p => p.2 * (rate m p.1 : Int)
def emit (k : Nat) (a : Int) (xs : Terms) := if a == 0 then xs else (k,a)::xs

def merge : Nat → Terms → Terms → Terms
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | f+1, (i,a)::xs, (j,b)::ys =>
    if i == j then emit i (a+b) (merge f xs ys)
    else if i < j then (i,a) :: merge f xs ((j,b)::ys)
    else (j,b) :: merge f ((i,a)::xs) ys

def plus (xs ys : Terms) := merge (xs.length + ys.length) xs ys
def pairs : List Terms → List Terms
  | a :: b :: xs => plus a b :: pairs xs
  | xs => xs

def combine : Nat → List Terms → Terms
  | 0, xs => xs.flatten
  | _+1, [] => []
  | _+1, [x] => x
  | n+1, x::y::xs => combine n (pairs (x::y::xs))

def moves (c : Cut) : List Nat → List Terms
  | [] => []
  | d :: ds =>
    [(dest c.k d, up (c.a * signed d) 16)] ::
    [(c.k, up (c.a * (-signed d)) 16)] :: moves c ds

def atoms (t : Nat) (b : Bool) (c : Cut) : List Terms :=
  [(c.p,if b then -(c.a : Int) else (c.a : Int))] ::
  [(c.k,if b then up (c.a * (t : Int)) 100 else up (c.a * (-((100-t : Nat) : Int))) 100)] ::
  moves c c.ds

def reduce (t : Nat) (b : Bool) (cs : List Cut) :=
  combine 16 (cs.flatMap (atoms t b))
def fee (t : Nat) (b : Bool) (c : Cut) : Int :=
  if b then 0 else (c.a * (t : Int)) / 100
def column : List Nat → Terms
  | [] => []
  | c::cs => emit (key c) (stream (varS c)) (column cs)
def columns (cs : List (List Nat)) := cs.flatMap column
end EMC.U.Cuts.Account
