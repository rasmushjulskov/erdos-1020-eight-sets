import TallyMaps
namespace EMC.U.Projection.Concrete
open Sampling
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {n : Nat} {f : Frame n}

abbrev Sample (n : Nat) := (Small n × Nat) × Nat
def observed (f : Frame n) (x : Sample n) :=
  lookup keyPages x.2 == some (code (output f x.1.1))
def encodedSamples (xs : List (Sample n)) := Z xs (fun x => place x.2 * (x.1.2:Int))

theorem zNatTotal {α : Type} (xs : List α) (g : α → Nat) :
    Z xs (fun i => (g i:Int)) = (total xs g : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Z,total,Int.natCast_add,ih]

theorem sample_eq (f : Frame n) {r : Nat} (h : Valid r f)
    {xs : List (Sample n)} (e : xs.map Prod.fst = representatives r f) (good : xs.all (observed f) = true) :
    evaluate r f = encodedSamples xs := by
  let value := fun (x : Sample n) => delta (code (output f x.1.1)) (x.1.2:Int)
  have terms (k : Nat) : frequencies r f k = Z xs (fun x => value x k) := by
    have old := grouped_sum h (fun i => if i = k then 1 else 0)
    rw [← e,Witness.total_map] at old
    unfold frequencies multiplicity
    rw [← Sampling.count]
    simp only [decide_eq_true_eq]
    rw [old,← zNatTotal]
    apply Pricing.z_equal
    intro x _
    simp only [value,delta,eq_comm (a:=k)]
    split <;> simp
  rw [evaluate_eq h,show frequencies r f = (fun k => Z xs fun x => value x k) from funext terms,
      encode_sum,encodedSamples]
  apply Pricing.z_equal
  intro x hx
  have eq := eq_of_beq (List.all_eq_true.mp good x hx)
  rw [lookup_eq] at eq
  exact single_digit distinct_keys eq _
end EMC.U.Projection.Concrete
