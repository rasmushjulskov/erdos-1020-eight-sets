import BoxSound
namespace EMC.U
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Pivot (m : Nat → Nat) (k t : Nat) (low : Bool) :=
  if low then 100 * m k ≤ t * 24576 else t * 24576 ≤ 100 * m k

def onlyPivot (k c : Nat) :=
  stream (branchS c) == 0 || (key c == k && wt c == 24576)

def weightAt (cs : List Nat) := Z cs (fun c => stream (branchS c))

def pivotCheck (cs : List Nat) (k : Nat) (a : Int) :=
  cs.all (onlyPivot k) && (weightAt cs == a)

inductive PivotParts (k : Nat) : List (List Nat) → Int → Prop where
  | nil : PivotParts k [] 0
  | cons {xs xss a b} : pivotCheck xs k a = true → PivotParts k xss b →
      PivotParts k (xs::xss) (a+b)

theorem PivotParts.spec {k xss a} (ok : PivotParts k xss a) (m : Nat → Nat) :
    Z xss.flatten (fun c => stream (branchS c) * y m c) = a * (108 * m k) := by
  induction ok with
  | nil => simp [Z]
  | @cons xs xss a b h _ ih =>
    simp only [pivotCheck,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.flatten_cons,zAppend,ih,Int.add_mul,← h.2]
    have aux (cs : List Nat) (hv : cs.all (onlyPivot k) = true) :
        Z cs (fun c => stream (branchS c) * y m c) = weightAt cs * (108 * m k) := by
      unfold weightAt
      induction cs with
      | nil => simp [Z]
      | cons c cs ih' =>
        rw [List.all_cons,Bool.and_eq_true] at hv
        rw [Z,Z,Int.add_mul,ih' hv.2]
        have top := hv.1
        simp only [onlyPivot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at top
        rcases top with z|⟨a',b'⟩
        · rw [z,Int.zero_mul,Int.zero_mul]
        · rw [y,b',a',show H / (24576 : Nat) = 108 by decide +kernel]
    rw [aux xs h.1]

structure PivotOK (r : Cert) (k t : Nat) (low : Bool) (a : Int) : Prop where
  parts : PivotParts k r.columns a
  sign : if low then a ≤ 0 else 0 ≤ a
  valid : 100 * (H * Z r.branch stream) ≤ a * ((t : Int) * H)

theorem pivot_row {m : Nat → Nat} {r : Cert} {k t low a}
    (ok : PivotOK r k t low a) (p : Pivot m k t low) : Row r m branchS r.branch := by
  unfold Row
  rw [ok.parts.spec]
  have h : a * ((t : Int) * H) ≤ a * (100 * (108 * m k)) := by
    have sg := ok.sign
    unfold Pivot at p
    unfold H
    cases low
    · simp only [Bool.false_eq_true,↓reduceIte] at sg p
      exact Int.mul_le_mul_of_nonneg_left (by omega) sg
    · simp only [↓reduceIte] at sg p
      exact Int.mul_le_mul_of_nonpos_left sg (by omega)
  rw [Int.mul_left_comm a 100] at h
  exact Int.le_of_mul_le_mul_left (Int.le_trans ok.valid h) (by decide +kernel)

/-- The five row families still requiring a semantic proof. The actual
branch inequality is discharged by the checker above. -/
structure CoreRows (r : Cert) (m : Nat → Nat) : Prop where
  order : Row r m orderS r.ord
  deadline : Row r m deadlineS r.deadline
  fixed : Row r m fixedS r.fixed
  lift : Row r m liftS r.lift
  variance : Row r m varS r.variance

theorem leaf {v : Region} {F : Family} {r : Cert} {t j ub k n low a}
    (ok : Checked r t j ub) (hc : Bounds v r) (br : PivotOK r k n low a)
    (sh : Shifted F) (nf : NoFour F) (facts : Facts v F) (p : Pivot (holes F) k n low)
    (rows : CoreRows r (holes F)) : card F ≤ ub :=
  cert_bound ok hc sh nf facts
    ⟨rows.order,rows.deadline,rows.fixed,rows.lift,rows.variance,pivot_row br p⟩

end EMC.U
#print axioms EMC.U.pivot_row
#print axioms EMC.U.leaf
#check EMC.U.leaf
