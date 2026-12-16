import FourCover

/-! The 7-to-6 incidence operator on a 28-point set. Adapted from
the Kneser Gram proof in Erdos1020, with new integer vectors and weights.
The identity is proved entrywise by reducing eight finite sums. -/
namespace EMC.Johnson
open Sampling Gram Gram.Color
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def v0 (x : Nat) : Int := ([49,-5,-20,4,67,169,310,490] : List Int)[x]?.getD 0
def H (i j : Nat) : Int :=
  135627700 * (v0 i * v0 j) +
  137592900 * (v1 i * v1 j) +
  3101598864 * (v2 i * v2 j) +
  11225656 * (v3 i * v3 j) +
  2686255 * (v4 i * v4 j) +
  1267259175 * (v5 i * v5 j)

def eval : List Color → Nat → Nat → Nat → Int
  | _, 0, i, j => H i j
  | [], _+1, _, _ => 0
  | c::cs, k+1, i, j =>
    eval cs (k+1) i j + eval cs k (i+left c) (j+right c)

def kernelValue (t : Nat) : Int :=
  12105911497680 * (28 + (if t=7 then 126*1184040 else 0) -
    1184040 * (binom t 6 : Int))

theorem gram_evaluation : ∀ t : Fin 8, eval (blocks t.val) 7 0 0 = kernelValue t.val := by
  decide +kernel

theorem eval_perm {l m : List Color} (p : l.Perm m) (k i j : Nat) :
    eval l k i j = eval m k i j := by
  induction p generalizing k i j with
  | nil => rfl
  | cons _ _ ih => cases k <;> simp only [eval,ih]
  | swap x y xs =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => simp only [eval]; omega
      | succ k =>
        simp only [eval]
        rw [show i + left y + left x = i + left x + left y by omega,
            show j + right y + right x = j + right x + right y by omega]
        omega
  | trans _ _ ih jh => exact (ih _ _ _).trans (jh _ _ _)

theorem eval_correct (a b xs : Edge) (k i j : Nat) :
    eval (xs.map (color a b)) k i j =
      Z (picks xs k) (fun u => H (i+meet a u) (j+meet b u)) := by
  induction xs generalizing k i j with
  | nil => cases k <;> simp [eval,picks,Z,meet]
  | cons x xs ih =>
    cases k with
    | zero => simp [eval,picks,Z,meet]
    | succ k =>
      rw [List.map_cons,eval,picks,zappend,zmap,ih,ih]
      apply congrArg (fun z => Z (picks xs (k+1)) (fun u => H (i+meet a u) (j+meet b u)) + z)
      apply zcongr
      intro u _
      cases ha : inside a x <;> cases hb : inside b x <;>
        simp [meet,color,ha,hb,left,right,Nat.add_assoc,Nat.add_comm]

theorem inner {a b : Edge} (ha : a ∈ U) (hb : b ∈ U) :
    Z U (fun e => H (meet a e) (meet b e)) =
      12105911497680 * (28 + (if a=b then 126*1184040 else 0) -
        1184040 * (binom (meet b a) 6 : Int)) := by
  have h := eval_correct a b Trace.tail 7 0 0
  simp only [Nat.zero_add] at h
  have le : meet b a < 8 := by
    have hl := List.length_filter_le (inside b) a
    have l := Witness.length_free ha
    unfold meet
    omega
  rw [U,← h,eval_perm (color_perm ha hb),gram_evaluation ⟨meet b a,le⟩]
  simp only [kernelValue,full_overlap ha hb]

theorem sos (A : List Edge) (e : Edge) :
    0 ≤ Z A (fun a => Z A (fun b => H (meet a e) (meet b e))) := by
  simp only [H,zadd,zmul,zmul']
  have q0 := square (Z A (fun a => v0 (meet a e)))
  have q1 := square (Z A (fun a => v1 (meet a e)))
  have q2 := square (Z A (fun a => v2 (meet a e)))
  have q3 := square (Z A (fun a => v3 (meet a e)))
  have q4 := square (Z A (fun a => v4 (meet a e)))
  have q5 := square (Z A (fun a => v5 (meet a e)))
  omega

theorem psd (A : List Edge) :
    0 ≤ Z A (fun a => Z A (fun b => Z U (fun e => H (meet a e) (meet b e)))) := by
  have eq : ∀ a, Z A (fun b => Z U (fun e => H (meet a e) (meet b e))) =
      Z U (fun e => Z A (fun b => H (meet a e) (meet b e))) :=
    fun a => zswap A U (fun b e => H (meet a e) (meet b e))
  simp only [eq]
  rw [zswap A U (fun a e => Z A (fun b => H (meet a e) (meet b e)))]
  exact znonneg U fun e _ => sos A e


def common (A : List Edge) :=
  Z A (fun a => Z A (fun b => (binom (meet b a) 6 : Int)))

theorem upper (A : List Edge) (nd : A.Nodup) (sub : A ⊆ U) :
    1184040 * common A ≤ 126*1184040*(A.length : Int) + 28*(A.length : Int)*(A.length : Int) := by
  have row : ∀ a ∈ A, Z A (fun b => Z U (fun e => H (meet a e) (meet b e))) =
      12105911497680 * ((A.length : Int)*28 + 126*1184040 -
        1184040 * Z A (fun b => (binom (meet b a) 6 : Int))) := by
    intro a ha
    rw [zcongr A (fun b hb => inner (sub ha) (sub hb))]
    rw [zmul,zsub,zadd,zconst,zdiag nd ha,zmul]
  have h := psd A
  rw [zcongr A row,zmul,zsub,zconst,zmul] at h
  rw [Int.mul_add,← Int.mul_assoc _ _ 28] at h
  unfold common
  rw [Int.mul_assoc 28]
  omega

end EMC.Johnson
