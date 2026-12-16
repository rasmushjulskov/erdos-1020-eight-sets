import Unpack
namespace EMC.U.Projection.Concrete
open Pricing
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

/-! Split verification by the original pages of columns and rows.
Each page is checked against its actual imported definition. -/
def checkChunk (xs ys : List Nat) (d : Nat × Nat) :=
  (xs.map key == ys.map key) && validWidths [xs] &&
  (xs.length == d.1) && decide (encode xs goal = (d.2 : Int))
inductive Columns : List (List Nat) → List (List Nat) → List (Nat × Nat) → Prop
  | nil : Columns [] [] []
  | cons {x y d xs ys ds} : checkChunk x y d = true → Columns xs ys ds →
      Columns (x::xs) (y::ys) (d::ds)

def combinePages : List (Nat × Nat) → Int
  | [] => 0
  | d::ds => d.2 + place d.1 * combinePages ds

theorem Columns.details {xs ys ds} (h : Columns xs ys ds) :
    xs.map (List.map key) = ys.map (List.map key) ∧ validWidths xs = true ∧
    byPages xs goal = combinePages ds := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons x y d xs ys ds a b ih =>
    simp only [checkChunk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
    refine ⟨by rw [List.map_cons,List.map_cons,a.1.1.1,ih.1],?_,?_⟩
    · have u := a.1.1.2
      have v := ih.2.1
      simp only [validWidths,List.all_cons,List.all_nil,Bool.and_true] at u v ⊢
      rw [u,v]; rfl
    · rw [byPages,combinePages,ih.2.2,a.1.2,a.2]

def checkRows (xs : List Entry) (d : Nat × Nat) :=
  xs.all correctRow && decide (Z xs limit = (d.1:Int)) && decide (Z xs word = (d.2:Int))

inductive Rows : List Entry → List (Nat × Nat) → Prop
  | one {x d} : checkRows x d = true → Rows x [d]
  | more {xs ds x d} : Rows xs ds → checkRows x d = true → Rows (xs ++ x) (ds ++ [d])

theorem Rows.details {xs ds} (h : Rows xs ds) :
    xs.all correctRow = true ∧ Z xs limit = Z ds (fun d => d.1) ∧ Z xs word = Z ds (fun d => d.2) := by
  induction h with
  | one a =>
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq] at a
    simp only [Z,Int.add_zero]
    exact ⟨a.1.1,a.1.2,a.2⟩
  | more _ a ih =>
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq] at a
    simp only [List.all_append,ih.1,a.1.1,Bool.and_true,zAppend,Z,Int.add_zero,ih.2.1,ih.2.2,a.1.2,a.2]
    simp

theorem via_pages {C : Cert} {xs : List Entry} {cs ds : List (Nat × Nat)}
    (col : Columns C.columns P1High.cert.columns cs) (row : Rows xs ds)
    (bound : Z ds (fun d => d.1) < radix)
    (agree : combinePages cs = Z ds (fun d => d.2)) (h : Histograms) : Exact C xs := by
  obtain ⟨order,valid,packed⟩ := col.details
  obtain ⟨ok,lo,hi⟩ := row.details
  apply proved h _ _ valid
  · rw [packed,hi,agree]
  · rw [goodWords,ok,lo,decide_eq_true bound];rfl
  · exact beq_iff_eq.mpr order
end EMC.U.Projection.Concrete
