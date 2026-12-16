import NormalizeVar
import Pivot
import OrderTables
namespace EMC.U
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev Vector := Nat → Nat
def common : Nat := 2654208
def rate (m : Vector) (k : Nat) := common / (bucket k).length * m k

def Normal (k : Nat) := EdgesAt k ∧ 0 < (bucket k).length ∧ (bucket k).length ∣ common

theorem normal_col {c} (h : profileOK c = true) (hv : valid c = true) : Normal (key c) := by
  obtain ⟨_,len,mem⟩ := profile_info h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨p,_⟩,_⟩,eq⟩,_⟩ := hv
  exact ⟨fun e he => (mem e he).1,len.symm ▸ p,by rw [len];exact ⟨_,(Nat.mul_comm _ _ |>.trans eq).symm⟩⟩

theorem exact_rate {k} (ok : Normal k) (m : Vector) :
    common * m k = (bucket k).length * rate m k := by
  rw [rate,← Nat.mul_assoc,Nat.mul_div_cancel' ok.2.2]

theorem rate_le {k} (ok : Normal k) (F : Family) : rate (holes F) k ≤ common := by
  have h : holes F k ≤ (bucket k).length := List.length_filter_le _ _
  apply Nat.le_of_mul_le_mul_left _ ok.2.1
  rw [← exact_rate ok,Nat.mul_comm _ common]
  exact Nat.mul_le_mul_left _ h

def To (k l : Nat) := Normal k ∧ Normal l ∧ Order.Dom (bucket k) (bucket l)
theorem To.rates {k l} (path : To k l) {F : Family} (sh : Shifted F) :
    rate (holes F) k ≤ rate (holes F) l := by
  obtain ⟨a,b,dom⟩ := path
  have z := Nat.mul_le_mul_left common (Order.monotone sh a.1 b.1 dom)
  rw [Nat.mul_left_comm common,Nat.mul_left_comm common (bucket k).length,
    exact_rate a,exact_rate b,Nat.mul_left_comm] at z
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left z a.2.1) b.2.1

theorem pivot_lo {F : Family} {k t} (ok : Normal k) (n : (bucket k).length = 24576)
    (p : Pivot (holes F) k t true) : rate (holes F) k * 100 ≤ t * common := by
  have x : 100 * holes F k ≤ t * (bucket k).length := by rw [n]; exact p
  have h := Nat.mul_le_mul_left common x
  rw [Nat.mul_left_comm,exact_rate ok] at h
  apply Nat.le_of_mul_le_mul_left _ ok.2.1
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem pivot_hi {F : Family} {k t} (ok : Normal k) (n : (bucket k).length = 24576)
    (p : Pivot (holes F) k t false) : t * common ≤ rate (holes F) k * 100 := by
  have x : t * (bucket k).length ≤ 100 * holes F k := by rw [n]; exact p
  have h := Nat.mul_le_mul_left common x
  rw [Nat.mul_left_comm common 100,exact_rate ok] at h
  apply Nat.le_of_mul_le_mul_left _ ok.2.1
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

namespace Var
/-- Uniformities and enumerations that must be checked for a variance
cut. They are counting identities for every Boolean marking, regardless
of shiftedness, matching number or the branch of the certificate. -/
structure System (k : Nat) (A B : Vector → Nat) where
  G : List (List Edge)
  out : List Edge → Edge
  matchesGrid : ((grid G).map out).Perm (bucket k)
  cs : ∀ F, List (Comparison F common)
  cost_eq : ∀ F, common*common * cost G (fun u => !(F (out u))) =
      (bucket k).length * (bucket k).length * total (cs F) Comparison.E
  left_eq : ∀ F, total (cs F) left = A (holes F)
  right_eq : ∀ F, total (cs F) right = B (holes F)

variable {j k p t : Nat} {F : Family} {A B : Vector → Nat}

theorem system_bound (s : System k A B) (ok : Normal k) (sh : Shifted F) :
    16*(rate (holes F) k * (common-rate (holes F) k)) + A (holes F) ≤ B (holes F) := by
  rw [← s.left_eq,← s.right_eq]
  exact combine sh s.G s.out k _ (s.cs F) s.matchesGrid ok.2.1 (exact_rate ok _) (s.cost_eq _)

def lowGap (p k t : Nat) (A B : Vector → Nat) (m : Vector) : Int :=
  ((100*B m + 16*(t*rate m k*common) : Nat) : Int) - (16*(rate m p*100*common) + 100*A m : Nat)
def highGap (p k t : Nat) (A B : Vector → Nat) (m : Vector) : Int :=
  ((100*B m + 16*(rate m p*100*common) : Nat) : Int) -
    (16*(t*common*common) + 16*((100-t)*rate m k*common) + 100*A m : Nat)

theorem low_valid (s : System k A B) (toSrc : To p k) (toPivot : To p j)
    (n : (bucket j).length = 24576) (sh : Shifted F) (pv : Pivot (holes F) j t true) :
    0 ≤ lowGap p k t A B (holes F) := by
  have e := Nat.le_trans (Nat.mul_le_mul_right 100 (toPivot.rates sh)) (pivot_lo toPivot.2.1 n pv)
  have h := low_cut (rate_le toSrc.2.1 F) (toSrc.rates sh) e (system_bound s toSrc.2.1 sh)
  exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)

theorem high_valid (s : System k A B) (fromSrc : To k p) (fromPivot : To j p)
    (n : (bucket j).length = 24576) (ht : t ≤ 100) (sh : Shifted F) (pv : Pivot (holes F) j t false) :
    0 ≤ highGap p k t A B (holes F) := by
  have e := Nat.le_trans (pivot_hi fromPivot.1 n pv) (Nat.mul_le_mul_right 100 (fromPivot.rates sh))
  have h := high_cut (fromSrc.rates sh) (rate_le fromSrc.2.1 F) e ht (system_bound s fromSrc.1 sh)
  exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
end Var
end EMC.U
#print axioms EMC.U.To.rates
#print axioms EMC.U.Var.low_valid
#print axioms EMC.U.Var.high_valid
#check EMC.U.Var.low_valid
#check EMC.U.Var.high_valid
