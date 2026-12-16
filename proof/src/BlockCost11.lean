import BlockCost11Part0

namespace Erdos1020.Block.At45
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 4 → ℕ)
    (h0 : sectionSum f 11 0 = 71867232)
    (h1 : sectionSum f 11 1 = 779903161782)
    (h2 : sectionSum f 11 2 = 34289643013569)
    (h3 : sectionSum f 11 3 = 93688334242713)
    (h4 : sectionSum f 11 4 = 131149475922551)
    (h5 : sectionSum f 11 5 = 92810899624383)
    (h6 : sectionSum f 11 6 = 32292696886638)
    (h7 : sectionSum f 11 7 = 5705339872520)
    (h8 : sectionSum f 11 8 = 502315389645)
    (h9 : sectionSum f 11 9 = 20261111550)
    (h10 : sectionSum f 11 10 = 306067993)
    (h11 : sectionSum f 11 11 = 1000000) :
    ∑ p ∈ plans 4 11, f p = 391239248160576 := by
  rw [split_sum]
  change (∑ i ∈ range 12, sectionSum f 11 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

theorem total : totalExcess blocks samples routing 1000000 11 = 391239248160576 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10 piece11

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 391239248160576) (base : u = 5904521722249392) :
    t ≤ 6295760970 := by omega

theorem bound (lower : Claim 41 10 678275096) {F : Family 45} (G : Game F 11) :
    F.card ≤ 6295760970 :=
  combine (projection (r:=9) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At45
#print axioms Erdos1020.Block.At45.bound
