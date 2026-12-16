import BlockCost10Data

namespace Erdos1020.Block.At41
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem part0x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 0 = 732797 := by
  decide +kernel

theorem part0x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 1 = 5075588 := by
  decide +kernel

theorem part0x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 2 = 11091096 := by
  decide +kernel

theorem part0x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 3 = 6742968831 := by
  decide +kernel

theorem part0x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 4 = 8400883072 := by
  decide +kernel

theorem part0x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 5 = 3107013951 := by
  decide +kernel

theorem part0x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 6 = 7924008 := by
  decide +kernel

theorem part0x7 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 7 = 13187 := by
  decide +kernel

theorem part0x8 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 8 = 251 := by
  decide +kernel

theorem part0x9 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 9 = 0 := by
  decide +kernel

theorem part0x10 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 10 = 0 := by
  decide +kernel

theorem piece0 : sectionSum fee 10 0 = 18275702781 := by
  rw [two_sum]
  change (∑ j ∈ range 11, sectionSum (fun p : Profile 4 => fee (Fin.cons 0 p)) 10 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [part0x0,part0x1,part0x2,part0x3,part0x4,part0x5,part0x6,part0x7,part0x8,part0x9,part0x10]

end Erdos1020.Block.At41
#print axioms Erdos1020.Block.At41.piece0
