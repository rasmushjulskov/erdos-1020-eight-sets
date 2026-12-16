import BlockLayout
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
set_option Elab.async false
theorem part0 : walk tail8 8 0 = page 0 4810 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem part1 : walk tail8 7 16777216 = page 4810 2850 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem part2 : walk tail8 7 134217728 = page 7660 2850 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem part3 : walk tail8 6 150994944 = page 10510 1540 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem part4 : walk tail8 7 1073741824 = page 12050 2850 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem part5 : walk tail8 6 1090519040 = page 14900 1540 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem part6 : walk tail8 6 1207959552 = page 16440 1540 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem part7 : walk tail8 5 1224736768 = keys.drop 17980 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem glue {a b c d : List Nat} (x : a = b) (y : c = d) : a++c = b++d := by rw [x,y]
theorem paste (n m : Nat) : page n m ++ keys.drop (n+m) = keys.drop n := by
  rw [page,← List.drop_drop,List.take_append_drop]
theorem reunited : (((page 0 4810 ++ page 4810 2850) ++ (page 7660 2850 ++ page 10510 1540)) ++ ((page 12050 2850 ++ page 14900 1540) ++ (page 16440 1540 ++ keys.drop 17980))) = keys := by
  simp only [List.append_assoc]
  rw [paste 16440 1540,paste 14900 1540,paste 12050 2850,paste 10510 1540,paste 7660 2850,paste 4810 2850,paste 0 4810]
  rfl
theorem pairRule {b : Lane} {bs : List Lane} {n a : Nat} {xs ys : List Nat}
    (h : b.width = 1) (le : 1 ≤ n) (pos : size (b::bs) n ≠ 0)
    (l : walk bs n a = xs) (r : walk bs (n-1) (a+b.coin) = ys) :
    walk (b::bs) n a = xs ++ ys :=
  (fork h le pos).trans (glue l r)
theorem halves : walk layout 8 0 = (((walk tail8 8 0 ++ walk tail8 7 16777216) ++ (walk tail8 7 134217728 ++ walk tail8 6 150994944)) ++ ((walk tail8 7 1073741824 ++ walk tail8 6 1090519040) ++ (walk tail8 6 1207959552 ++ walk tail8 5 1224736768))) := by
  refine pairRule (by rfl) (by decide) (by decide) ?_ ?_
  all_goals refine pairRule (by rfl) (by decide) (by decide) ?_ ?_
  all_goals refine pairRule (by rfl) (by decide) (by decide) ?_ ?_
  all_goals rfl
theorem layout_order : codes layout 8 = keys :=
  (by_walk layout_checked).trans (halves.trans ((glue (glue (glue part0 part1) (glue part2 part3)) (glue (glue part4 part5) (glue part6 part7))).trans reunited))
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.layout_order
