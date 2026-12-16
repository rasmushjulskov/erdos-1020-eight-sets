import LayoutWord
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def walk : List Lane → Nat → Nat → List Nat
  | [], n, a => if n = 0 then [a] else []
  | b::bs,n,a =>
    if size (b::bs) n = 0 then [] else
    (digits b n).flatMap fun i => walk bs (n-i) (a+i*b.coin)
theorem walk_eq {bs : List Lane} (v : checked bs = true) {n : Nat} (hn : n ≤ 8) (a : Nat) :
    walk bs n a = (codes bs n).map (fun x => a+x) := by
  induction bs generalizing n a with
  | nil => cases n <;> simp [walk,codes]
  | cons b bs ih =>
    rw [walk]
    split
    · rename_i h
      have e := List.eq_nil_of_length_eq_zero ((size_ok v hn).trans h)
      rw [e]; rfl
    · rw [codes,List.map_flatMap]
      apply congrArg (List.flatMap · _)
      funext i
      rw [ih (Bool.and_eq_true_iff.mp v).1 (by omega)]
      simp only [List.map_map,Function.comp_def,Nat.add_assoc]
theorem by_walk {bs : List Lane} (v : checked bs = true) :
    codes bs 8 = walk bs 8 0 := by
  simp [walk_eq v (show 8 ≤ 8 by decide)]
end EMC.U.Projection.Concrete.Blocks
