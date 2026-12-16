import TallyMaps
namespace EMC.U.Projection.Concrete.Reuse
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
def pairs : List (Nat × Nat) := [(22, 21), (62, 60), (109, 106), (121, 120), (122, 120), (184, 183), (367, 366), (529, 0), (533, 3), (536, 4), (541, 5), (542, 7), (550, 12), (559, 558), (562, 32), (567, 38), (570, 568), (581, 56), (584, 374), (587, 171), (593, 177), (595, 178), (598, 182), (614, 194), (618, 244), (642, 270), (700, 303), (789, 769), (792, 770), (811, 771), (817, 772), (831, 773), (841, 774), (854, 849), (956, 900), (958, 957), (1000, 998), (1009, 900), (1010, 1003), (1011, 1008)]
def select (i : Nat) := (pairs.lookup i).getD i
def valid (i : Nat) :=
  let j := select i
  (j == i) || (select j == j && histogram j == histogram i &&
    if i < 769 then decide (j < 769) && (sixAt j).cap == (sixAt i).cap
    else decide (769 ≤ j ∧ j < 1012))
theorem selected : (List.range 1012).all valid = true := by decide +kernel
def keep := (List.range 1012).filter (fun i => select i == i)
theorem kept : keep.length = 972 := by decide +kernel
end EMC.U.Projection.Concrete.Reuse
