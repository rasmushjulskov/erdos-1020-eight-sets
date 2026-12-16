import ExactStatement

/-!
Reviewer check for the Formal Conjectures statement of Erdős Problem #1020.
The binders and conclusion below match Google DeepMind, Formal Conjectures,
revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
FormalConjectures/ErdosProblems/1020.lean, lines 73–76, with explicit
restrictions on `r` and `k`. No open conjecture is imported.
-/

namespace Erdos1020

theorem check_1020 (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) (size : r = 8) (forbidden : k = 4) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  let _ := hr
  let _ := hk
  rcases size with rfl
  rcases forbidden with rfl
  exact erdos_1020_8_4 n hrk

theorem check_1020_through_eight (r : ℕ) (hr : 3 ≤ r) (hhi : r ≤ 8)
    (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) (forbidden : k = 4) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  let _ := hk
  rcases forbidden with rfl
  exact four_through_eight r n hr hhi hrk

#check check_1020
#print axioms check_1020
#check check_1020_through_eight
#print axioms check_1020_through_eight
end Erdos1020
