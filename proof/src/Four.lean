import Rates
import Lookup
namespace EMC.U.Four
open Sampling
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
def tabsingle : Table (against P 0) where
  data := [0x1, 0x1, 0x1, 0x1000021, 0x10000210001a1, 0x10000210001a10009a1, 0x10000210001a10009a10019a1, 0x10000210001a10009a10019a10019a1, 0x10000210001a10009a10019a10019a10019a1, 0x10000210001a10009a10019a10019a10019a10019a1, 0x1000011000051000051000051000051000051000051000051]
  ok := by decide +kernel

structure Record where
  k : Nat
  a : Nat
  c : Nat

def check (x : Record) :=
  size (plan x.k) == 8 &&
  decide (x.a*common ≤ x.c * (common / volume (plan x.k) * lookup tabsingle x.k))

theorem sound {x : Record} (ok : check x = true) {F : Family}
    (sh : Shifted F) (nf : NoFour F) :
    x.a*common ≤ x.c * rate (holes F) x.k := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,lookup_eq] at ok
  have bound : num (against P 0) x.k ≤ holes F x.k := by
    rw [num_eq]
    apply (compare_filters _ _ _ ?_).1
    intro e he z
    cases m : F e with
    | false => rfl
    | true =>
      obtain ⟨sub,sz⟩ := realize_mem he
      rw [sites_plan] at sub
      have me : Member F e := ⟨(mem_picks _ _ _).mpr ⟨sub,sz.trans ok.1⟩,m⟩
      exact False.elim (Deadline.no_four sh nf me me me me (by
        intro t; have := test_against z t; omega))
  rw [rate,bucket,realize_length]
  exact Nat.le_trans ok.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound))

theorem sum {xs : List Record} (ok : xs.all check = true) {F : Family}
    (sh : Shifted F) (nf : NoFour F) :
    total xs (fun x => x.a*common) ≤ total xs (fun x => x.c*rate (holes F) x.k) :=
  mono xs (fun _ hx => sound (List.all_eq_true.mp ok _ hx) sh nf)
end EMC.U.Four
#print axioms EMC.U.Four.sound
#print axioms EMC.U.Four.sum
