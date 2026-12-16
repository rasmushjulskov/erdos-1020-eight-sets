import NinePart2

namespace Erdos1020.Block.At37
open Four Finset
set_option maxHeartbeats 256000000
set_option maxRecDepth 65536

theorem split3x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 6 0 = 250236 := by
  decide +kernel

theorem split3x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 6 1 = 161749384966 := by
  decide +kernel

theorem split3x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 6 2 = 343346671117 := by
  decide +kernel

theorem split3x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 6 3 = 366757700805 := by
  decide +kernel

theorem split3x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 6 4 = 86181703665 := by
  decide +kernel

theorem split3x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 6 5 = 4615346327 := by
  decide +kernel

theorem split3x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 6 6 = 35333880 := by
  decide +kernel

theorem sub3 : sectionSum fee 9 3 = 962686390996 := by
  rw [two_sum]
  change (∑ j ∈ range 7, sectionSum (fun p : Profile 4 => fee (Fin.cons 3 p)) 6 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [split3x0,split3x1,split3x2,split3x3,split3x4,split3x5,split3x6]

end Erdos1020.Block.At37
#print axioms Erdos1020.Block.At37.sub3
