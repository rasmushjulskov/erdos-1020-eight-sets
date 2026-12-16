import BlockCost16Part0

namespace Erdos1020.Block.At65
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 3 → ℕ)
    (h0 : sectionSum f 16 0 = 18842522370)
    (h1 : sectionSum f 16 1 = 261837536769)
    (h2 : sectionSum f 16 2 = 1513085356448)
    (h3 : sectionSum f 16 3 = 4857822966048)
    (h4 : sectionSum f 16 4 = 98212327390605096)
    (h5 : sectionSum f 16 5 = 2023159778005770192)
    (h6 : sectionSum f 16 6 = 6028810975161621560)
    (h7 : sectionSum f 16 7 = 8720795306346541392)
    (h8 : sectionSum f 16 8 = 7196926027729893094)
    (h9 : sectionSum f 16 9 = 3752633763845938150)
    (h10 : sectionSum f 16 10 = 1271323318824871312)
    (h11 : sectionSum f 16 11 = 285649825823704992)
    (h12 : sectionSum f 16 12 = 41990335669386884)
    (h13 : sectionSum f 16 13 = 3913925757150400)
    (h14 : sectionSum f 16 14 = 217684510369128)
    (h15 : sectionSum f 16 15 = 6413832255984)
    (h16 : sectionSum f 16 16 = 74613000000) :
    ∑ p ∈ plans 3 16, f p = 29423646409099489819 := by
  rw [split_sum]
  change (∑ i ∈ range 17, sectionSum f 16 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]

theorem total : totalExcess blocks samples routing 1000000 16 = 29423646409099489819 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10 piece11 piece12 piece13 piece14 piece15 piece16

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 29423646409099489819) (base : u = 420922111735336842330) :
    t ≤ 450345758144436 := by omega

theorem bound (lower : Claim 61 15 47996719625093) {F : Family 65} (G : Game F 16) :
    F.card ≤ 450345758144436 :=
  combine (projection (r:=14) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At65
#print axioms Erdos1020.Block.At65.bound
