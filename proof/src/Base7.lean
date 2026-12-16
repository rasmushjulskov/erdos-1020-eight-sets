import Seven04

namespace EMC.General

theorem start7 : ShiftedUpper 33 7 := by
  intro F sh nf
  exact Tree7.branch373 sh nf (by intro e he; contradiction)

end EMC.General
