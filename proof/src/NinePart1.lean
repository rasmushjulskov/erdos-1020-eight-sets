import NinePart0

namespace Erdos1020.Block.At37
open Four Finset
set_option maxHeartbeats 256000000
set_option maxRecDepth 65536

theorem split1x0 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 0 = 96779 := by
  decide +kernel

theorem split1x1 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 1 = 722497 := by
  decide +kernel

theorem split1x2 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 2 = 773165 := by
  decide +kernel

theorem split1x3 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 3 = 314883857 := by
  decide +kernel

theorem split1x4 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 4 = 69923 := by
  decide +kernel

theorem split1x5 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 5 = 2366584035 := by
  decide +kernel

theorem split1x6 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 6 = 268 := by
  decide +kernel

theorem split1x7 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 7 = 0 := by
  decide +kernel

theorem split1x8 :
    sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 8 = 0 := by
  decide +kernel

theorem sub1 : sectionSum fee 9 1 = 2683130524 := by
  rw [two_sum]
  change (∑ j ∈ range 9, sectionSum (fun p : Profile 4 => fee (Fin.cons 1 p)) 8 j) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [split1x0,split1x1,split1x2,split1x3,split1x4,split1x5,split1x6,split1x7,split1x8]

end Erdos1020.Block.At37
#print axioms Erdos1020.Block.At37.sub1
