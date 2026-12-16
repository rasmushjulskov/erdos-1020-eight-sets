import LinkStep
import RankTransfer
import Margen5

/-! Initial losses at the smaller ranks.  The 5-set input is an existing
weighted inequality.  The weaker ordinary bound suffices for this step. -/
namespace EMC.General.LinkStep
open EMC.U.Projection.Concrete
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem five (n : Nat) (hn : 21 ≤ n) : Upper n 5 := by
  intro G nf
  have u := FromFinset.sizes (Lower.uniform 5 G)
  have f := (Erdos1020.Eight.overlap_iff (by decide : 0 < 5) u).mp
    (FromFinset.shared (Lower.free nf))
  obtain ⟨H,eq,v,w,s⟩ := Erdos1020Proof.exists_leftShifted_matchingFree _ u f
  have bound := Four.stable5 n hn H (show Four.Game H 5 from ⟨by decide,s,v,w⟩)
  rw [eq,FromFinset.cardinal (Lower.unique 5 G),Lower.length] at bound
  have ub : size 5 G ≤ Four.star n 5 := by omega
  simpa only [B,FromFinset.binom_eq,Four.star] using ub

theorem six26 (six : Critical.Bound6) : Upper 26 6 := by
  have hr : Upper 25 6 := by
    intro G nf
    rw [show B 25 6 = 102487 by decide +kernel]
    exact Critical.ordinary_of_restricted (Critical.six_iff.mpr six) G (Critical.free_iff.mp nf)
  exact upper_step (n:=25) (r:=5) (by decide) hr (five 25 (by decide))

def roll (m : Nat) (gain : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => roll m gain k + gain (m+k)

def sumG (m : Nat) (gain : Nat → Nat) (n : Nat) := roll m gain (n-m)

theorem accumulate {m r : Nat} {gain : Nat → Nat} (h3 : 8+3*(r+1) ≤ m)
    (h4 : 4*r+4 ≤ m) (base : Upper m (r+1)) (lo : ∀ n, m ≤ n → Loss r n (gain n)) :
    ∀ n, m ≤ n → Loss (r+1) n (sumG m gain n) := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold sumG
  rw [Nat.add_sub_cancel_left]
  clear hn
  induction k with
  | zero => exact zero base
  | succ k ih =>
    rw [roll]
    exact step (n:=m+k) (by omega) (by omega) ih (lo _ (by omega))

def q2 := sumG 14 (fun _ => 1)
def q3 := sumG 17 q2
def q4 := sumG 20 q3
def q5 := sumG 23 q4
def q6 := sumG 26 q5

theorem two : ∀ n, 14 ≤ n → Loss 2 n (q2 n) :=
  accumulate (r:=1) (gain:=fun _ => 1) (by decide) (by decide) (pairs 14 (by decide))
    (fun n _ => loss_one n)
theorem three : ∀ n, 17 ≤ n → Loss 3 n (q3 n) :=
  accumulate (r:=2) (gain:=q2) (by decide) (by decide)
    (propagate (m:=13) (r:=2) (by decide) (unshift_upper triple_base) pairs 17 (by decide))
    (fun n _ => two n (by omega))
theorem four : ∀ n, 20 ≤ n → Loss 4 n (q4 n) :=
  accumulate (r:=3) (gain:=q3) (by decide) (by decide) (up_to_four 20 (by decide))
    (fun n _ => three n (by omega))
theorem five_loss : ∀ n, 23 ≤ n → Loss 5 n (q5 n) :=
  accumulate (r:=4) (gain:=q4) (by decide) (by decide) (five 23 (by decide))
    (fun n _ => four n (by omega))
theorem six_loss (six : Critical.Bound6) : ∀ n, 26 ≤ n → Loss 6 n (q6 n) :=
  accumulate (r:=5) (gain:=q5) (by decide) (by decide) (six26 six)
    (fun n _ => five_loss n (by omega))

theorem seven_loss : Loss 7 33 71510 := fun _ => Near.loss71510

def Rate (r : Nat) := ∀ n, 33 ≤ n → Loss (r+1) n (binom (n-18) r)

theorem raiseRate {r d : Nat} (hr : r ≤ 5) (base : Loss (r+2) 33 d)
    (big : binom 15 (r+1) ≤ d) (lo : Rate r) : Rate (r+1) := by
  intro n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact weaken base big
  | succ k ih =>
    rw [show 33+(k+1)-18=(33+k-18)+1 by omega,
      show binom ((33+k-18)+1) (r+1) = binom (33+k-18) (r+1) + binom (33+k-18) r from rfl]
    exact step (n:=33+k) (r:=r+1) (by omega) (by omega) ih (lo _ (by omega))

theorem seven_rate (six : Critical.Bound6) : Rate 6 := by
  have t0 : Rate 0 := by
    intro n _
    rw [binom_zero]
    exact loss_one n
  have t1 := raiseRate (r:=0) (by decide) (two 33 (by decide)) (by decide +kernel) t0
  have t2 := raiseRate (r:=1) (by decide) (three 33 (by decide)) (by decide +kernel) t1
  have t3 := raiseRate (r:=2) (by decide) (four 33 (by decide)) (by decide +kernel) t2
  have t4 := raiseRate (r:=3) (by decide) (five_loss 33 (by decide)) (by decide +kernel) t3
  have t5 := raiseRate (r:=4) (by decide) (six_loss six 33 (by decide)) (by decide +kernel) t4
  exact raiseRate (r:=5) (by decide) seven_loss (by decide +kernel) t5

end EMC.General.LinkStep
#print axioms EMC.General.LinkStep.seven_rate
