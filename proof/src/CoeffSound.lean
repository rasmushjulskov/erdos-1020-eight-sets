import Coeff
namespace EMC.U.Cuts.Account
open Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable (m : Vector)
theorem nil : total m [] = 0 := rfl
theorem cons (k : Nat) (a : Int) (xs : Terms) :
    total m ((k,a)::xs) = a * (rate m k : Int) + total m xs := rfl
theorem emit_total (k : Nat) (a : Int) (xs : Terms) :
    total m (emit k a xs) = a * (rate m k : Int) + total m xs := by
  by_cases z : a = 0
  · simp [emit,z]
  · simp [emit,z,cons]
theorem append (xs ys : Terms) : total m (xs++ys) = total m xs + total m ys := zAppend _ _ _
theorem merge_total (n : Nat) (xs ys : Terms) :
    total m (merge n xs ys) = total m xs + total m ys := by
  induction n generalizing xs ys with
  | zero => exact append _ _ _
  | succ n ih =>
    match xs,ys with
    | [],ys => simp [merge,nil]
    | p::xs,[] => simp [merge,nil]
    | (i,a)::xs,(j,b)::ys =>
      rw [merge]
      split
      · next h =>
          have := eq_of_beq h
          subst j
          rw [emit_total,ih,cons,cons,Int.add_mul]
          omega
      · split
        · rw [cons,ih,cons,cons]; omega
        · rw [cons,ih,cons,cons]; omega

theorem plus_total (xs ys : Terms) : total m (plus xs ys) = total m xs + total m ys :=
  merge_total _ _ _ _
theorem pair_total (xs : List Terms) : Z (pairs xs) (total m) = Z xs (total m) := by
  induction xs using pairs.induct with
  | case1 a b xs ih => rw [pairs,Z,plus_total,ih,Z,Z,Int.add_assoc]
  | case2 xs _ => simp_all [pairs]

theorem total_flat {α} (xs : List α) (f : α → Terms) :
    total m (xs.flatMap f) = Z xs (fun x => total m (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,append,ih,Z]

theorem combine_total (n) (xs : List Terms) : total m (combine n xs) = Z xs (total m) := by
  induction n generalizing xs with
  | zero => simpa [combine] using total_flat m xs id
  | succ n ih =>
    match xs with
    | [] => rfl
    | [a] => simp [combine,Z]
    | a::b::xs => rw [combine,ih,pair_total]

theorem move_total (c : Cut) (ds : List Nat) :
    Z (moves c ds) (total m) = Z ds (fun d => rounded c.k d c.a m) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [moves,Z,cons,nil,Int.add_zero,ih,rounded,Int.add_assoc]

theorem atom_total (t : Nat) (b : Bool) (c : Cut) :
    form t b c m = Z (atoms t b c) (total m) - H * fee t b c := by
  cases b <;> simp only [atoms,Z,cons,nil,Int.add_zero,move_total,form,fee,
    Bool.false_eq_true,ite_true,ite_false,high,low,totalRounded,Int.neg_mul]
  · rw [show H = (common : Int) by rfl, Int.mul_comm (common : Int)]; omega
  · omega

theorem zflat {α β} (xs : List α) (f : α → List β) (g : β → Int) :
    Z (xs.flatMap f) g = Z xs (fun x => Z (f x) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,zAppend,ih,Z]

theorem cut_total (t : Nat) (b : Bool) (cs : List Cut) :
    Z cs (fun c => form t b c m) = total m (reduce t b cs) - H * Z cs (fee t b) := by
  rw [reduce,combine_total,zflat]
  induction cs with
  | nil => simp [Z]
  | cons c cs ih => rw [Z,atom_total,ih,Z,Z,Int.mul_add]; omega

theorem y_rate {c : Nat} (h : profileOK c = true) : y m c = (rate m (key c) : Int) := by
  obtain ⟨_,len,_⟩ := profile_info h
  rw [rate,len,Int.natCast_mul,y,show H = (common : Int) by rfl,Int.natCast_ediv]

theorem col_total (xs : List Nat) (ok : ∀ c ∈ xs, profileOK c = true) :
    total m (column xs) = Z xs (fun c => stream (varS c) * y m c) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [column,emit_total,ih (fun d hd => ok d (by simp [hd])),Z,y_rate _ (ok c (by simp))]

theorem col_all (xs : List (List Nat)) (ok : ∀ c ∈ xs.flatten, profileOK c = true) :
    total m (columns xs) = Z xs.flatten (fun c => stream (varS c) * y m c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [columns,List.flatMap_cons,append,List.flatten_cons,zAppend]
    rw [col_total m x (fun d hd => ok d (by simp [hd]))]
    exact congrArg (_ + ·) (ih (fun d hd => ok d (by simp [hd])))

theorem agree {r : Cert} {v : Region} {t : Nat} {b : Bool} {cs : List Cut}
    (ok : Bounds v r) (rhs : Z r.variance stream = Z cs (fee t b))
    (eq : ∀ m, total m (reduce t b cs) = total m (columns r.columns)) :
    transpose r t b cs := by
  intro x
  have hc : Correct r := by
    intro c a
    exact (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp (ok c a)).1)).1
  rw [margin,cut_total,eq x,col_all x _ hc,rhs]
end EMC.U.Cuts.Account
