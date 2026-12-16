import NinePrices
import ProfileSplit

namespace Erdos1020.Block.At37
open Four Finset
set_option maxHeartbeats 256000000
set_option maxRecDepth 65536

def fee := excess blocks samples routing 1000000

theorem split0x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 0 = 14819 := by
  decide +kernel

theorem split0x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 1 = 114896 := by
  decide +kernel

theorem split0x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 2 = 115782 := by
  decide +kernel

theorem split0x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 3 = 36069 := by
  decide +kernel

theorem split0x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 4 = 10417 := by
  decide +kernel

theorem split0x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 5 = 2161 := by
  decide +kernel

theorem split0x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 6 = 127 := by
  decide +kernel

theorem split0x7 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 7 = 0 := by
  decide +kernel

theorem split0x8 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 8 = 0 := by
  decide +kernel

theorem split0x9 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 9 = 0 := by
  decide +kernel

theorem sub0 : sectionSum fee 9 0 = 294271 := by
  rw [two_sum]
  change (∑ j ∈ range 10, sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 9 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [split0x0,split0x1,split0x2,split0x3,split0x4,split0x5,split0x6,split0x7,split0x8,split0x9]

end Erdos1020.Block.At37
#print axioms Erdos1020.Block.At37.sub0
