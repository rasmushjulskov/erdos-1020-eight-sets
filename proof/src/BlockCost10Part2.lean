import BlockCost10Part1

namespace Erdos1020.Block.At41
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem part2x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 0 = 8873160 := by
  decide +kernel

theorem part2x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 1 = 138987502236 := by
  decide +kernel

theorem part2x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 2 = 1075980122186 := by
  decide +kernel

theorem part2x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 3 = 3049792896463 := by
  decide +kernel

theorem part2x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 4 = 2902389345344 := by
  decide +kernel

theorem part2x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 5 = 565156233217 := by
  decide +kernel

theorem part2x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 6 = 46329641415 := by
  decide +kernel

theorem part2x7 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 7 = 1101762573 := by
  decide +kernel

theorem part2x8 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 8 = 3863008 := by
  decide +kernel

theorem piece2 : sectionSum fee 10 2 = 7779750239602 := by
  rw [two_sum]
  change (∑ j ∈ range 9, sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 8 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [part2x0,part2x1,part2x2,part2x3,part2x4,part2x5,part2x6,part2x7,part2x8]

end Erdos1020.Block.At41
#print axioms Erdos1020.Block.At41.piece2
