import FirstCounts
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {α : Type} {n r : Nat} {f : Frame n}

theorem order_free {s t : List α} (e : s.Perm t) (k : Nat) (g : List α → Nat)
    (inv : ∀ a b, a.Perm b → g a = g b) : total (picks s k) g = total (picks t k) g := by
  induction e generalizing k g with
  | nil => rfl
  | cons a _ ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [picks,picks,Witness.total_append,Witness.total_append,Witness.total_map,Witness.total_map,
        ih _ g inv,ih k _ (fun x y p => inv _ _ (p.cons a))]
  | swap a b l =>
    match k with
    | 0 => rfl
    | 1 =>
      simp only [picks,picks_zero,Witness.total_append,Witness.total_map,total]
      omega
    | k+2 =>
      simp only [picks,Witness.total_append,Witness.total_map]
      rw [Sampling.congr (picks l k) (f:=fun x => g (b::a::x)) (g:=fun x => g (a::b::x))
        (fun x _ => inv _ _ (.swap _ _ _))]
      omega
  | trans _ _ i j => exact (i _ _ inv).trans (j _ _ inv)

def gain (f : Frame n) (x y : Small n) := price (code (output f (General.canon (x++y))))
def paidSum (f : Frame n) (x pool : Small n) (k : Nat) := total (picks pool k) (gain f x)

theorem split_sum (f : Frame n) (x pool : Small n) (k : Nat) {a : Fin n} (ha : a ∈ pool) :
    paidSum f x pool (k+1) =
      paidSum f x (pool.erase a) (k+1) + paidSum f (x++[a]) (pool.erase a) k := by
  have inv (y z : Small n) (p : y.Perm z) : gain f x y = gain f x z := by
    have e : General.mask (x++y) = General.mask (x++z) := by
      funext i
      exact decide_eq_decide.mpr (p.append_left x).mem_iff
    rw [gain,gain,General.canon,General.canon,e]
  rw [paidSum,order_free (List.perm_cons_erase ha) _ _ inv,picks,Witness.total_append,Witness.total_map,
    paidSum,paidSum]
  congr 1
  apply Sampling.congr
  intro y _
  simp only [gain,List.append_assoc,List.cons_append,List.nil_append]

def nextMark (x pool : Small n) : List (Mark n) → Option (Fin n)
  | [] => none
  | (a,_)::ms =>
      if a ∈ x then none else if a ∈ pool then some a else nextMark x pool ms

theorem frozen {x pool u y : Small n} (p : u.Perm (x++y)) (sub : y ⊆ pool)
    {ms : List (Mark n)} (ok : nextMark x pool ms = none) :
    (ms.filter (fun z => decide (z.1 ∈ u))).take 1 = (ms.filter (fun z => decide (z.1 ∈ x))).take 1 := by
  induction ms with
  | nil => rfl
  | cons z ms ih =>
    obtain ⟨a,b⟩ := z
    by_cases h : a ∈ x
    · have ha := p.mem_iff.mpr (List.mem_append.mpr (Or.inl h))
      simp [h,ha]
    · have no : a ∉ pool := by
        intro ha
        simp [nextMark,h,ha] at ok
      have hu : a ∉ u := fun ha => no (sub ((List.mem_append.mp (p.mem_iff.mp ha)).resolve_left h))
      simp only [nextMark,h,no,↓reduceIte] at ok
      simpa only [List.filter_cons,hu,h,decide_false,Bool.false_eq_true,↓reduceIte] using ih ok

def next (f : Frame n) (x pool : Small n) := f.bands.findSome? (fun b => nextMark x pool b.marks)
theorem frozen_all {x pool u y : Small n} (p : u.Perm (x++y)) (sub : y ⊆ pool)
    (hs : firstOnly f = true) (ok : next f x pool = none) {b : Band n} (hb : b ∈ f.bands) :
    b.bonus u = b.bonus x := by
  have h := (List.findSome?_eq_none_iff.mp ok) b hb
  have off := Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp hs b hb)
  have e : b.hit u = b.hit x := by
    simp only [Band.hit,off,Bool.false_eq_true,↓reduceIte]
    exact frozen p sub h
  rw [Band.bonus,Band.bonus,e]
end EMC.U.Projection.Concrete.Blocks
