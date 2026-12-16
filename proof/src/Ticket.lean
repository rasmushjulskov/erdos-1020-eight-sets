import Joint
namespace EMC.U.Dispatch
open Blocks
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def firstTable : Blocks.Table := ⟨0,0,[],[]⟩
inductive Bank where
  | leaf : Stages → Bank
  | branch : Nat → Bank → Bank → Bank

def Bank.tables : Bank → Stages
  | .leaf xs => xs
  | .branch _ l r => l.tables ++ r.tables
def Bank.fetch : Bank → Nat → Blocks.Table
  | .leaf xs, i => xs[i]?.getD (local0[0]?.getD firstTable)
  | .branch cut l r, i => if i < cut then l.fetch i else r.fetch (i-cut)

def stock : Bank := (.branch 176 (.branch 85 (.branch 37 (.branch 22 (.branch 12 (.leaf local0) (.leaf local1)) (.branch 3 (.leaf doubles0) (.leaf periodic0))) (.branch 24 (.branch 12 (.leaf periodic1) (.leaf periodic2)) (.branch 12 (.leaf periodic3) (.leaf periodic4)))) (.branch 48 (.branch 24 (.branch 12 (.leaf periodic5) (.leaf periodic6)) (.branch 12 (.leaf periodic7) (.leaf periodic8))) (.branch 24 (.branch 12 (.leaf periodic9) (.leaf periodic10)) (.branch 12 (.leaf periodic11) (.leaf periodic12))))) (.branch 96 (.branch 48 (.branch 24 (.branch 12 (.leaf anchored0) (.leaf anchored1)) (.branch 12 (.leaf anchored2) (.leaf anchored3))) (.branch 24 (.branch 12 (.leaf anchored4) (.leaf anchored5)) (.branch 12 (.leaf anchored6) (.leaf anchored7)))) (.branch 48 (.branch 24 (.branch 12 (.leaf anchored8) (.leaf anchored9)) (.branch 12 (.leaf anchored10) (.leaf anchored11))) (.branch 24 (.branch 12 (.leaf anchored12) (.leaf anchored13)) (.branch 12 (.leaf anchored14) (.leaf anchored15))))))
theorem holds : stock.tables = catalogue := by
  simp only [stock,Bank.tables,catalogue,List.append_assoc]

def pickTable (i : Nat) : Blocks.Table := stock.fetch i
theorem listedPick (i : Nat) : pickTable i ∈ catalogue := by
  have ff : local0[0]?.getD firstTable ∈ catalogue := by
    have e : local0[0]?.getD firstTable ∈ local0 := by
      have h : 0 < local0.length := by decide +kernel
      rw [List.getElem?_eq_getElem h,Option.getD_some]
      exact List.getElem_mem h
    simp only [catalogue,List.mem_append,e,true_or]
  have aux (b : Bank) (sub : b.tables ⊆ catalogue) (j : Nat) : b.fetch j ∈ catalogue := by
    induction b generalizing j with
    | leaf xs =>
      rw [Bank.fetch]
      cases h : xs[j]? with
      | none => exact ff
      | some x => exact sub (List.mem_of_getElem? h)
    | branch k l r ih ig =>
      rw [Bank.fetch]
      split
      · exact ih (fun _ hx => sub (List.mem_append_left _ hx)) _
      · exact ig (fun _ hx => sub (List.mem_append_right _ hx)) _
  exact aux stock (by rw [holds]; exact List.Subset.refl _) i

def read : Nat → Nat → Stages
  | 0, _ => []
  | n+1, x => pickTable (x%512) :: read n (x/512)

theorem listedRead (n x : Nat) : Listed (read n x) := by
  induction n generalizing x with
  | zero => simp [Listed,read]
  | succ n ih =>
    intro v hv
    rw [read,List.mem_cons] at hv
    rcases hv with rfl|h
    · exact listedPick _
    · exact ih _ v h

def verify (v : Region) (start : Nat) (r : Job) : Bool :=
  let vs := read 11 r.ticket
  let ms := (pickTable (r.ticket%512)).slots.map Blocks.Slot.copies
  passes v r vs ms start

theorem verifyAll {v : Region} {rs : List Job} {start : Nat}
    (h : rs.all (verify v start) = true) : All v rs :=
  fun r hr => physical (listedRead 11 r.ticket) (List.all_eq_true.mp h r hr :
    passes v r (read 11 r.ticket) ((pickTable (r.ticket%512)).slots.map Blocks.Slot.copies) start = true)
end EMC.U.Dispatch
#print axioms EMC.U.Dispatch.verifyAll
