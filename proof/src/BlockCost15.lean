import BlockCost15Part0

namespace Erdos1020.Block.At61
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 3 → ℕ)
    (h0 : sectionSum f 15 0 = 275661506)
    (h1 : sectionSum f 15 1 = 1521451681)
    (h2 : sectionSum f 15 2 = 2123148308)
    (h3 : sectionSum f 15 3 = 2316875010779342)
    (h4 : sectionSum f 15 4 = 101763267232538500)
    (h5 : sectionSum f 15 5 = 454261398909689840)
    (h6 : sectionSum f 15 6 = 921617709477188880)
    (h7 : sectionSum f 15 7 = 966959381412837552)
    (h8 : sectionSum f 15 8 = 591248449995772608)
    (h9 : sectionSum f 15 9 = 226416529821771900)
    (h10 : sectionSum f 15 10 = 55530686115713380)
    (h11 : sectionSum f 15 11 = 8679596909306960)
    (h12 : sectionSum f 15 12 = 840087785425616)
    (h13 : sectionSum f 15 13 = 47407913723624)
    (h14 : sectionSum f 15 14 = 1383247001560)
    (h15 : sectionSum f 15 15 = 15504000000) :
    ∑ p ∈ plans 3 15, f p = 3329682793256011257 := by
  rw [split_sum]
  change (∑ i ∈ range 16, sectionSum f 15 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]

theorem total : totalExcess blocks samples routing 1000000 15 = 3329682793256011257 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10 piece11 piece12 piece13 piece14 piece15

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 3329682793256011257) (base : u = 44667036831837303534) :
    t ≤ 47996719625093 := by omega

theorem bound (lower : Claim 57 14 5113754155769) {F : Family 61} (G : Game F 15) :
    F.card ≤ 47996719625093 :=
  combine (projection (r:=13) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At61
#print axioms Erdos1020.Block.At61.bound
