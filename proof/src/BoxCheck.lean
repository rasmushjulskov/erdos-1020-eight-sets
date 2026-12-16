import Literals
namespace EMC.U
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

inductive Region where
  | p1 | q1 | q0high | q0low
  deriving DecidableEq

def dead (r : Edge) (k : Nat) := any3 (against r 1) (against r 2) (against r 3) k

def lower : Region → Nat → Nat
  | .p1, k => dead P k
  | .q1, k => max (num (later P) k) (dead Q k)
  | .q0high, k | .q0low, k => either (later P) (later Q) k

def live : Region → Nat → Nat
  | .p1, k => num (before P) k
  | .q1, k => num (before Q) k
  | .q0high, k => num (before earlyA) k
  | .q0low, k => max (num (before X) k) (num (before earlyA) k)

def colOK (v : Region) (c : Nat) :=
  profileOK c && (lo c == 0 || decide (lo c ≤ lower v (key c))) &&
    (hi c == wt c || decide (wt c ≤ hi c + live v (key c)))

def Facts (v : Region) (F : Family) : Prop :=
  match v with
  | .p1 => F P = true
  | .q1 => F P = false ∧ F Q = true
  | .q0high => F P = false ∧ F Q = false ∧ Member F earlyA
  | .q0low => F P = false ∧ F Q = false ∧ Member F earlyA ∧ Member F X
end EMC.U
