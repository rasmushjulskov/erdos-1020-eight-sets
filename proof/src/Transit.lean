import Weights

namespace EMC.U.Assembly.Transit
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false

def axes : List Nat := [0,1,2,3,4,5,6,7,8,9]
def delta (d : Nat) := 7 * 8^d
def cap (d : Nat) := if d == 0 then 2 else if d < 8 then 4 else 1
def canMove (d k : Nat) :=
  let a := k / 8^(d+1) % 8
  let b := k / 8^d % 8
  (0 < a) && (a ≤ cap (d+1)) && (b < cap d)

def site (x : Nat) := x % 4294967296
def amountAt (out : Bool) (x d : Nat) :=
  (x >>> ((if out then 32 else 672) + 64*d)) % 18446744073709551616

def net (x d : Nat) : Int := (amountAt false x d : Int) - amountAt true x d
def usable (x d : Nat) := amountAt true x d == 0 || canMove d (site x)
def good (c x : Nat) : Bool :=
  key c == site x && stream (orderS c) == Z axes (net x) && axes.all (usable x)

def agrees : List Nat → List Nat → Bool
  | [], [] => true
  | c::cs, x::xs => good c x && agrees cs xs
  | _, _ => false

def endKey (out : Bool) (x d : Nat) := if out then site x else site x + delta d
def ticket (out : Bool) (x d : Nat) :=
  endKey out x d + 8589934592 * amountAt out x d

def events (out : Bool) (d : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if amountAt out x d == 0 then events out d xs
    else ticket out x d :: events out d xs

def B : Nat := 158456325028528675187087900672
def encode : List Nat → Nat
  | [] => 0
  | a :: xs => a + B * encode xs

structure Tape where
  word : Nat
  factor : Nat
def tape (xs : List Nat) : Tape := ⟨encode xs, B ^ xs.length⟩
def append (a b : Tape) : Tape := ⟨a.word+a.factor*b.word,a.factor*b.factor⟩
structure Channel where
  debit : Tape
  credit : Tape
def matchTape (xs : List Nat) (t : Tape) :=
  (encode xs == t.word) && (B ^ xs.length == t.factor)
def report (xs : List Nat) (d : Nat) (t : Channel) :=
  matchTape (events true d xs) t.debit && matchTape (events false d xs) t.credit

def audit (cs xs : List Nat) (ts : Nat → Channel) :=
  agrees cs xs && axes.all (fun d => report xs d (ts d))
end EMC.U.Assembly.Transit
