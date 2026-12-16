import Cuts
namespace EMC.U.Cuts
open Assembly
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
/-! Variance cuts with integer coefficients, including rounding of
negative entries. The term in the upper leaf's constant is rounded down. -/
def up (x d : Int) := -((-x)/d)
theorem up_bound (x d : Int) (p : 0 < d) : x ≤ d * up x d := by
  have h := Int.ediv_mul_le (-x) (show d ≠ 0 by omega)
  rw [up,Int.mul_neg,Int.mul_comm]
  omega

theorem up_term (x d : Int) (p : 0 < d) (z : Nat) :
    x*z ≤ d*(up x d * z) := by
  rw [← Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right (up_bound x d p) (Int.natCast_nonneg _)

theorem down_term (x d : Int) (p : 0 < d) (z : Nat) :
    d*((x/d)*z) ≤ x*z := by
  rw [← Int.mul_assoc,Int.mul_comm d]
  exact Int.mul_le_mul_of_nonneg_right (Int.ediv_mul_le x (by omega)) (Int.natCast_nonneg _)

def signed (d : Nat) : Int :=
  if src d < dst d then (shape d).a else -((shape d).a : Int)
def step (k d : Nat) (m : Vector) : Int :=
  signed d * (rate m (dest k d) : Int) + (-signed d) * rate m k
def rounded (k d a : Nat) (m : Vector) : Int :=
  up (a*signed d) 16 * rate m (dest k d) + up (a*(-signed d)) 16 * rate m k

theorem one (k d a : Nat) (m : Vector) :
    (a : Int)*step k d m ≤ 16*rounded k d a m := by
  rw [step,rounded,Int.mul_add,Int.mul_add 16,← Int.mul_assoc,← Int.mul_assoc]
  exact Int.add_le_add (up_term _ _ (by decide) _) (up_term _ _ (by decide) _)

def totalStep (c : Cut) (m : Vector) := Z c.ds (fun d => step c.k d m)
def totalRounded (c : Cut) (m : Vector) := Z c.ds (fun d => rounded c.k d c.a m)
theorem steps (c : Cut) (m : Vector) : (c.a : Int)*totalStep c m ≤ 16*totalRounded c m := by
  rw [totalStep,totalRounded,← zMul,← zMul]
  exact zMono _ (fun d _ => one _ _ _ _)

def low (c : Cut) (t : Nat) (m : Vector) : Int :=
  totalRounded c m - (c.a : Int)*rate m c.p + up (c.a*(t : Int)) 100 * rate m c.k
def high (c : Cut) (t : Nat) (m : Vector) : Int :=
  totalRounded c m + (c.a : Int)*rate m c.p +
    up (c.a*(-((100-t : Nat) : Int))) 100 * rate m c.k - ((c.a*(t : Int))/100)*common

def Agrees (c : Cut) (A B : Vector → Nat) :=
  ∀ m, (B m : Int) - A m = common * totalStep c m

theorem clearedLo {c : Cut} {A B} (h : Agrees c A B) (t : Nat) (m : Vector) :
    (c.a : Int)*Var.lowGap c.p c.k t A B m =
    common * (100*((c.a : Int)*totalStep c m) - 1600*((c.a : Int)*rate m c.p) +
      16*((c.a : Int)*t*rate m c.k)) := by
  have eq := h m
  unfold Var.lowGap
  simp only [Int.natCast_add,Int.natCast_mul]
  have e : (B m : Int) = (A m : Int) + (common : Int) * totalStep c m := by omega
  rw [e]
  grind

theorem clearedHi {c : Cut} {A B} (h : Agrees c A B) (t : Nat) (m : Vector) :
    (c.a : Int)*Var.highGap c.p c.k t A B m =
    common * (100*((c.a : Int)*totalStep c m) + 1600*((c.a : Int)*rate m c.p) +
      16*((c.a : Int)*(-((100-t : Nat) : Int))*rate m c.k) - 16*((c.a : Int)*t*common)) := by
  have eq := h m
  unfold Var.highGap
  simp only [Int.natCast_add,Int.natCast_mul]
  have e : (B m : Int) = (A m : Int) + (common : Int) * totalStep c m := by omega
  rw [e]
  grind

theorem roundedLo {c : Cut} {A B} (h : Agrees c A B) (t : Nat) (m : Vector) :
    (c.a : Int)*Var.lowGap c.p c.k t A B m ≤ ((common*1600 : Nat) : Int) * low c t m := by
  rw [clearedLo h,Int.natCast_mul,Int.mul_assoc (common : Int) (↑(1600 : Nat))]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have x := steps c m
  have y := up_term (c.a*(t : Int)) 100 (by decide) (rate m c.k)
  unfold low
  omega

theorem roundedHi {c : Cut} {A B} (h : Agrees c A B) (t : Nat) (m : Vector) :
    (c.a : Int)*Var.highGap c.p c.k t A B m ≤ ((common*1600 : Nat) : Int) * high c t m := by
  rw [clearedHi h,Int.natCast_mul,Int.mul_assoc (common : Int) (↑(1600 : Nat))]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have x := steps c m
  have y := up_term (c.a * (-((100-t : Nat) : Int))) 100 (by decide) (rate m c.k)
  have z := down_term (c.a*(t : Int)) 100 (by decide) common
  unfold high
  omega
end EMC.U.Cuts
#print axioms EMC.U.Cuts.roundedLo
#print axioms EMC.U.Cuts.roundedHi
