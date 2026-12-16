import BlockCost10Part2

namespace Erdos1020.Block.At41
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem part3x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 0 = 91354854820 := by
  decide +kernel

theorem part3x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 1 = 1450484779379 := by
  decide +kernel

theorem part3x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 2 = 5208336045210 := by
  decide +kernel

theorem part3x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 3 = 5311154619279 := by
  decide +kernel

theorem part3x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 4 = 2005330891845 := by
  decide +kernel

theorem part3x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 5 = 295095813735 := by
  decide +kernel

theorem part3x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 6 = 15190574468 := by
  decide +kernel

theorem part3x7 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 7 = 189284696 := by
  decide +kernel

theorem piece3 : sectionSum fee 10 3 = 14377136863432 := by
  rw [two_sum]
  change (∑ j ∈ range 8, sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 7 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [part3x0,part3x1,part3x2,part3x3,part3x4,part3x5,part3x6,part3x7]

end Erdos1020.Block.At41
#print axioms Erdos1020.Block.At41.piece3
