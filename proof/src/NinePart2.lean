import NinePart1

namespace Erdos1020.Block.At37
open Four Finset
set_option maxHeartbeats 256000000
set_option maxRecDepth 65536

theorem split2x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 0 = 203667 := by
  decide +kernel

theorem split2x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 1 = 1652941 := by
  decide +kernel

theorem split2x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 2 = 103961066751 := by
  decide +kernel

theorem split2x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 3 = 133094491077 := by
  decide +kernel

theorem split2x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 4 = 48211452685 := by
  decide +kernel

theorem split2x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 5 = 2192315979 := by
  decide +kernel

theorem split2x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 6 = 129 := by
  decide +kernel

theorem split2x7 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 7 = 0 := by
  decide +kernel

theorem sub2 : sectionSum fee 9 2 = 287461183229 := by
  rw [two_sum]
  change (∑ j ∈ range 8, sectionSum (fun p : Profile 4 => fee (Fin.cons 2 p)) 7 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [split2x0,split2x1,split2x2,split2x3,split2x4,split2x5,split2x6,split2x7]

end Erdos1020.Block.At37
#print axioms Erdos1020.Block.At37.sub2
