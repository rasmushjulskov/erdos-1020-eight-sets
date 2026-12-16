import Runs
namespace EMC.U.Projection.Concrete
open Sampling Std
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {n : Nat}

def representatives (r : Nat) (f : Frame n) :=
  repItems (runs (signature f) (List.finRange n)) r

theorem grouped_sum {f : Frame n} {r : Nat} (h : Valid r f) (g : Nat → Nat) :
    total (ground n r) (fun u => g (code (output f u))) =
      total (representatives r f) (fun z => z.2 * g (code (output f z.1))) := by
  obtain ⟨len,all⟩ := layout (signature f) (List.finRange n)
  have e := compressed (signature f) _ r (fun u => g (code (output f u)))
    (len.symm ▸ List.nodup_finRange n) all
  rw [len] at e
  exact e (fun x hx y hy eq => congrArg g (interchangeable h hx hy eq))

abbrev Totals := TreeMap Nat Nat
def record (f : Frame n) (a : Totals) (z : Small n × Nat) :=
  let j := code (output f z.1)
  a.insert j (a.getD j 0 + z.2)

theorem accumulated (f : Frame n) (xs : List (Small n × Nat)) (a : Totals) (k : Nat) :
    (xs.foldl (record f) a).getD k 0 =
      a.getD k 0 + total xs (fun z => z.2 * (if code (output f z.1) = k then 1 else 0)) := by
  induction xs generalizing a with
  | nil => simp [total]
  | cons z zs ih =>
    rw [List.foldl_cons,ih,total,record,TreeMap.getD_insert]
    simp only [compare_eq_iff_eq]
    split <;> simp_all only [Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_assoc]

def tally (r : Nat) (f : Frame n) : Totals :=
  (representatives r f).foldl (record f) ∅
theorem tally_eq {f : Frame n} {r : Nat} (h : Valid r f) (k : Nat) :
    (tally r f).getD k 0 = multiplicity r f k := by
  have empty : (∅ : Totals).getD k 0 = 0 := by rfl
  rw [tally,accumulated,empty,Nat.zero_add,multiplicity,← Sampling.count]
  simp only [decide_eq_true_eq]
  exact (grouped_sum h (fun i => if i = k then 1 else 0)).symm

def evaluate (r : Nat) (f : Frame n) : Int :=
  let totals := tally r f
  byPages keyPages (fun k => totals.getD k 0)
theorem evaluate_eq {f : Frame n} {r : Nat} (h : Valid r f) :
    evaluate r f = encode keys (frequencies r f) := by
  unfold evaluate
  rw [pages_eq]
  apply congrArg (encode keys)
  funext k
  exact congrArg Int.ofNat (tally_eq h k)

def matchesMap (i : Nat) :=
  let result := if i < 769 then evaluate 6 (sixAt i) else evaluate 7 (sevenAt i)
  result == (histogram i : Int)
def allMaps := (List.range 1012).all matchesMap

theorem from_evaluation (pass : allMaps = true) : Histograms := by
  have agree (i : Nat) (hi : i < 1012) := eq_of_beq
    (List.all_eq_true.mp pass i (List.mem_range.mpr hi))
  constructor
  · intro i hi
    have e := agree i (by omega)
    rw [← evaluate_eq (six_valid i)]
    simpa only [ite_eq_left hi] using e
  · intro i lo hi
    have e := agree i hi
    rw [← evaluate_eq (seven_valid i)]
    simpa only [ite_eq_right (Nat.not_lt.mpr lo)] using e
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.tally_eq
#print axioms EMC.U.Projection.Concrete.from_evaluation
