import BlockCost10Part0

namespace Erdos1020.Block.At41
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem part1x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 0 = 3977073 := by
  decide +kernel

theorem part1x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 1 = 20579753 := by
  decide +kernel

theorem part1x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 2 = 120993644636 := by
  decide +kernel

theorem part1x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 3 = 454568560793 := by
  decide +kernel

theorem part1x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 4 = 657191517743 := by
  decide +kernel

theorem part1x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 5 = 234565400375 := by
  decide +kernel

theorem part1x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 6 = 22053153141 := by
  decide +kernel

theorem part1x7 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 7 = 414894787 := by
  decide +kernel

theorem part1x8 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 8 = 7899831 := by
  decide +kernel

theorem part1x9 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 9 = 0 := by
  decide +kernel

theorem piece1 : sectionSum fee 10 1 = 1489819628132 := by
  rw [two_sum]
  change (∑ j ∈ range 10, sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 9 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [part1x0,part1x1,part1x2,part1x3,part1x4,part1x5,part1x6,part1x7,part1x8,part1x9]

end Erdos1020.Block.At41
#print axioms Erdos1020.Block.At41.piece1
