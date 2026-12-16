import Compact
import ProfileOrder
import FirstTest
import MultiSound

/-! Each finite check is a theorem. The final list is compared directly
with Reuse.outstanding, so an omission or reordering cannot pass. -/
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

theorem single {i : Nat} (h : quick i = true) : matchesMap i = true :=
  quick_sound layout_order h
theorem double {i : Nat} (h : paired i = true) : matchesMap i = true :=
  paired_sound layout_order h
theorem many {i : Nat} (h : multi i = true) : matchesMap i = true :=
  multi_sound layout_order h

theorem more {i : Nat} {xs : List Nat} (one : matchesMap i = true) (rest : xs.all matchesMap = true) :
    (i::xs).all matchesMap = true := by rw [List.all_cons,one,rest]; rfl

theorem empty : ([] : List Nat).all matchesMap = true := rfl
theorem join {xs ys : List Nat} (left : xs.all matchesMap = true) (right : ys.all matchesMap = true) :
    (xs++ys).all matchesMap = true := by rw [List.all_append,left,right]; rfl
end EMC.U.Projection.Concrete.Blocks
