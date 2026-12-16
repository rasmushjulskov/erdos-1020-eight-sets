import Std
/-!
Integer weak duality for a transposed certificate. Each column has a
profile key and a box [L,U] in counts. Row coefficients are already
rounded upwards and constants downwards. No property of the producer
is used by the checker. Validity of each class of inequalities on a
particular family is a separate mathematical obligation.
-/
namespace EMC.U
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Z {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + Z xs f

def D : Int := 100000000000
def H : Int := 2654208

/-- A signed stream has a 16-bit length and 72-bit biased digits. -/
def digits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 4722366482869645213696 + digits n (x / 4722366482869645213696)

def stream (s : Nat) : Int :=
  let n := s % 65536
  (digits n (s / 65536) : Int) - (n * 2361183241434822606848 : Nat)

def skip (s : Nat) : Nat := s / (2 ^ (16 + 72 * (s % 65536)))
def wt (c : Nat) := c % 1048576
def lo (c : Nat) := (c / 1048576) % 1048576
def hi (c : Nat) := (c / 1099511627776) % 1048576
def key (c : Nat) := (c / 1152921504606846976) % 68719476736
def orderS (c : Nat) := c / 79228162514264337593543950336
def deadlineS (c : Nat) := skip (orderS c)
def fixedS (c : Nat) := skip (deadlineS c)
def liftS (c : Nat) := skip (fixedS c)
def varS (c : Nat) := skip (liftS c)
def branchS (c : Nat) := skip (varS c)

def coeff (c : Nat) : Int :=
  stream (orderS c) + stream (deadlineS c) + stream (fixedS c) +
    stream (liftS c) + stream (varS c) + stream (branchS c)
def residual (c : Nat) : Int := D * wt c - coeff c
def endpoint (c : Nat) : Nat := if 0 ≤ residual c then lo c else hi c
def adj (c : Nat) : Int := (residual c * endpoint c) / (wt c : Int)

def valid (c : Nat) : Bool :=
  decide (0 < wt c) && decide (lo c ≤ hi c) && decide (hi c ≤ wt c) &&
    decide ((2654208 / wt c) * wt c = 2654208) && decide (skip (branchS c) = 0)

def sorted : List Nat → Nat → Nat → Bool
  | [], a, b => a == b
  | c::cs, a, b => (a < key c) && valid c && sorted cs (key c) b

def test (cs : List Nat) (a b n w : Nat) (j : Int) : Bool :=
  sorted cs a b && (cs.length == n) && (Z cs (fun c => wt c) == (w : Int)) &&
    (Z cs adj == j)

structure Cert where
  columns : List (List Nat)
  ord : List Nat
  deadline : List Nat
  fixed : List Nat
  lift : List Nat
  variance : List Nat
  branch : List Nat

def T (r : Cert) : Int := Z r.ord stream + Z r.deadline stream + Z r.fixed stream +
    Z r.lift stream + Z r.variance stream + Z r.branch stream

inductive Parts : List (List Nat) → Nat → Nat → Nat → Int → Int → Prop where
  | nil (a) : Parts [] a a 0 0 0
  | cons {xs xss a b c n w j n' w' j'} :
      test xs a b n w j = true → Parts xss b c n' w' j' →
      Parts (xs :: xss) a c (n + n') ((w : Int) + w') (j + j')

structure Checked (r : Cert) (t j : Int) (ub : Nat) : Prop where
  parts : ∃ b, Parts r.columns 0 b 18729 13884156 j
  rhs : T r = t
  round : D * (13884156 - (ub : Int) - 1) < t + j

def Box (r : Cert) (m : Nat → Nat) : Prop :=
  ∀ c ∈ r.columns.flatten, lo c ≤ m (key c) ∧ m (key c) ≤ hi c

def y (m : Nat → Nat) (c : Nat) : Int := (H / wt c) * m (key c)
def Row (r : Cert) (m : Nat → Nat) (s : Nat → Nat) (rhs : List Nat) : Prop :=
  H * Z rhs stream ≤ Z r.columns.flatten (fun c => stream (s c) * y m c)
structure Rows (r : Cert) (m : Nat → Nat) : Prop where
  order : Row r m orderS r.ord
  deadline : Row r m deadlineS r.deadline
  fixed : Row r m fixedS r.fixed
  lift : Row r m liftS r.lift
  variance : Row r m varS r.variance
  branch : Row r m branchS r.branch

def mass (r : Cert) (m : Nat → Nat) : Nat :=
  (r.columns.flatten.map fun c => m (key c)).sum

end EMC.U
