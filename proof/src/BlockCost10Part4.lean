import BlockCost10Part3

namespace Erdos1020.Block.At41
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem part4x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 4 p)) 6 0 = 214332704345 := by
  decide +kernel

theorem part4x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 4 p)) 6 1 = 2298862024523 := by
  decide +kernel

theorem part4x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 4 p)) 6 2 = 4031127828768 := by
  decide +kernel

theorem part4x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 4 p)) 6 3 = 2410118518525 := by
  decide +kernel

theorem part4x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 4 p)) 6 4 = 565155760425 := by
  decide +kernel

theorem part4x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 4 p)) 6 5 = 49095329085 := by
  decide +kernel

theorem part4x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 4 p)) 6 6 = 1174050985 := by
  decide +kernel

theorem piece4 : sectionSum fee 10 4 = 9569866216656 := by
  rw [two_sum]
  change (∑ j ∈ range 7, sectionSum (fun p : Profile 4 => fee (Fin.cons 4 p)) 6 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [part4x0,part4x1,part4x2,part4x3,part4x4,part4x5,part4x6]
theorem piece5 : sectionSum fee 10 5 = 2548028067082 := by decide +kernel
theorem piece6 : sectionSum fee 10 6 = 292055415679 := by decide +kernel
theorem piece7 : sectionSum fee 10 7 = 13149477760 := by decide +kernel

end Erdos1020.Block.At41
#print axioms Erdos1020.Block.At41.piece7
