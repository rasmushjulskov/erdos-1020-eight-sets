import BlockCount

/-! Split off the labels examined by a band. If the band keeps only its
first hit, no deletion can occur. The output code then separates into
a fixed summand and the contribution from the unexamined labels. -/
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n}

def price (k : Nat) : Nat := (encode keys (delta k 1)).toNat
theorem nat_digit (k : Nat) : (price k : Int) = encode keys (delta k 1) := by
  apply Int.toNat_of_nonneg
  generalize keys = xs
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [encode]
    exact Int.add_nonneg (by unfold delta; split <;> decide)
      (Int.mul_nonneg (by decide : 0 ≤ radix) ih)

theorem priced : Located price keys 0 := by
  intro i k h
  apply Int.ofNat_inj.mp
  rw [nat_digit,single_digit distinct_keys h,Int.mul_one]
  rfl

theorem payout (h : Valid r f) :
    evaluate r f = (total (ground n r) (fun u => price (code (output f u))) : Int) := by
  let value := fun u => delta (code (output f u)) 1
  have terms (k : Nat) : frequencies r f k = Z (ground n r) (fun u => value u k) := by
    unfold frequencies multiplicity
    rw [← Sampling.count,← zNatTotal]
    apply Pricing.z_equal
    intro x _
    simp only [value,delta,decide_eq_true_eq,eq_comm (a:=k)]
    split <;> simp
  rw [evaluate_eq h,show frequencies r f = (fun k => Z (ground n r) fun x => value x k) from funext terms,
    encode_sum,← zNatTotal]
  exact Pricing.z_equal _ fun _ _ => (nat_digit _).symm

def firstOnly (f : Frame n) := f.bands.all (fun b => !b.multi)
theorem no_debt (h : firstOnly f = true) (u : Small n) {bs : List (Band n)}
    (sub : bs ⊆ f.bands) (e : Edge) : route u bs e = e := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    have off := Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp h b (sub (by simp)))
    have debt : b.debt u = 0 := by
      simp only [Band.debt,Band.hit,off,Bool.false_eq_true,↓reduceIte,List.length_take]
      omega
    change route u bs (latest (b.step u) e) = e
    rw [ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)),latest,Band.step,debt,Nat.sub_zero,
      List.take_append_drop]

def marked (f : Frame n) := (List.finRange n).filter (fun i => decide (i ∈ inspected f))
def other (f : Frame n) := (List.finRange n).filter (fun i => !(decide (i ∈ inspected f)))
theorem cut (f : Frame n) : (marked f ++ other f).Perm (List.finRange n) :=
  List.filter_append_perm _ _

theorem same_marks {x y : Small n} {u : Small n}
    (hy : y ⊆ other f) (p : u.Perm (x++y)) {b : Band n} (hb : b ∈ f.bands) :
    b.bonus u = b.bonus x := by
  have eq : b.marks.filter (fun z => decide (z.1 ∈ u)) = b.marks.filter (fun z => decide (z.1 ∈ x)) := by
    apply List.filter_congr
    intro z hz
    have mem : z.1 ∈ inspected f := List.mem_flatMap.mpr ⟨b,hb,List.mem_map_of_mem hz⟩
    have no : z.1 ∉ y := by
      intro h
      have a := (List.mem_filter.mp (hy h)).2
      simp [mem] at a
    simp [p.mem_iff,List.mem_append,no]
  have same : b.hit u = b.hit x := by rw [Band.hit,Band.hit,eq]
  rw [Band.bonus,Band.bonus,same]

theorem separated (h : Valid r f) (hs : firstOnly f = true) {x y : Small n}
    (hy : y ⊆ other f) {u : Small n} (hu : u ∈ ground n r) (p : u.Perm (x++y)) :
    code (output f u) = code (raw f x) + code (y.map f.free) := by
  have e : f.bands.map (fun b => b.bonus u) = f.bands.map (fun b => b.bonus x) :=
    List.map_congr_left (fun _ hb => same_marks hy p hb)
  rw [output,no_debt hs u (List.Subset.refl _),code,
    perm_total (General.canon_perm (h.distinct.sublist (raw_sub f hu))),raw,raw,
    code,code,Witness.total_append,Witness.total_append,List.flatMap_def,List.flatMap_def,e,
    perm_total (p.map f.free),List.map_append,Witness.total_append]
  omega

theorem reorder (xs : Small n) (p : xs.Perm (List.finRange n)) (r : Nat) (g : Small n → Nat) :
    total (ground n r) g = total (picks xs r) (fun x => g (General.canon x)) := by
  obtain ⟨a,ha⟩ := arrange_list p
  rw [← ha,General.picks_map,Witness.total_map,← perm_total (rename_perm a r) g,Witness.total_map]
  rfl
end EMC.U.Projection.Concrete.Blocks
