import AfterOrder
import P1HighRoutes
import P1LowRoutes
import Q1HighRoutes
import Q1LowRoutes
import Q0HighRoutes
import Q0LowRoutes

namespace EMC.U.Assembly

theorem sixRoutes : SixRoutes :=
  ⟨P1High.routed,P1Low.routed,Q1High.routed,Q1Low.routed,Q0High.routed,Q0Low.routed⟩

theorem AfterOrder.complete (h : AfterOrder) : Work := h.combine sixRoutes

theorem AfterOrder.bound (h : AfterOrder) (a : Ranks) (F : Family) (nf : NoFour F) :
    card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) := bound33 a h.complete F nf

end EMC.U.Assembly
#print EMC.U.Assembly.AfterOrder
#check EMC.U.Assembly.sixRoutes
#print axioms EMC.U.Assembly.sixRoutes
#check EMC.U.Assembly.AfterOrder.complete
#print axioms EMC.U.Assembly.AfterOrder.complete
#check EMC.U.Assembly.AfterOrder.bound
#print axioms EMC.U.Assembly.AfterOrder.bound
