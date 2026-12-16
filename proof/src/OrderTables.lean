import Order
namespace EMC.U.Order
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
def allMoves (b d : Edge) : Bool :=
  (List.range b.length).all (fun i => (List.range d.length).all (fun j => stepOK b d i j))
theorem block0 : allMoves [0] [1] = true := by decide +kernel
theorem block1 : allMoves [1] [2] = true := by decide +kernel
theorem block2 : allMoves [2] [3, 4, 5, 6] = true := by decide +kernel
theorem block3 : allMoves [3, 4, 5, 6] [7, 8, 9, 10] = true := by decide +kernel
theorem block4 : allMoves [7, 8, 9, 10] [11, 12, 13, 14] = true := by decide +kernel
theorem block5 : allMoves [11, 12, 13, 14] [15, 16, 17, 18] = true := by decide +kernel
theorem block6 : allMoves [15, 16, 17, 18] [19, 20, 21, 22] = true := by decide +kernel
theorem block7 : allMoves [19, 20, 21, 22] [23, 24, 25, 26] = true := by decide +kernel
theorem block8 : allMoves [23, 24, 25, 26] [27, 28, 29, 30] = true := by decide +kernel
theorem block9 : allMoves [27, 28, 29, 30] [31, 32] = true := by decide +kernel
def blocks : List (Edge × Edge) := [
  ([0],[1]),
  ([1],[2]),
  ([2],[3, 4, 5, 6]),
  ([3, 4, 5, 6],[7, 8, 9, 10]),
  ([7, 8, 9, 10],[11, 12, 13, 14]),
  ([11, 12, 13, 14],[15, 16, 17, 18]),
  ([15, 16, 17, 18],[19, 20, 21, 22]),
  ([19, 20, 21, 22],[23, 24, 25, 26]),
  ([23, 24, 25, 26],[27, 28, 29, 30]),
  ([27, 28, 29, 30],[31, 32])]
theorem all_moves {b d : Edge} (h : (b,d) ∈ blocks) :
    allMoves b d = true := by
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9

theorem adjacent_blocks {b d : Edge} (hd : (b,d) ∈ blocks) {i j : Nat}
    (hi : i < b.length) (hj : j < d.length) (p q : Plan) :
    Dom (realize (p ++ (b,i+1)::(d,j)::q)) (realize (p ++ (b,i)::(d,j+1)::q)) :=
  adjacent (List.all_eq_true.mp (List.all_eq_true.mp (all_moves hd) _
    (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) p q
end EMC.U.Order
#print axioms EMC.U.Order.adjacent_blocks
#check EMC.U.Order.adjacent_blocks
