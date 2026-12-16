import BlockCost13Part1

namespace Erdos1020.Block.At53
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 4 → ℕ)
    (h0 : sectionSum f 13 0 = 44596220)
    (h1 : sectionSum f 13 1 = 9344688578022)
    (h2 : sectionSum f 13 2 = 855068094990748)
    (h3 : sectionSum f 13 3 = 3963447712582728)
    (h4 : sectionSum f 13 4 = 8617365068960309)
    (h5 : sectionSum f 13 5 = 9554425726759721)
    (h6 : sectionSum f 13 6 = 5393018624197358)
    (h7 : sectionSum f 13 7 = 1691536487869026)
    (h8 : sectionSum f 13 8 = 302731135692453)
    (h9 : sectionSum f 13 9 = 30549934231765)
    (h10 : sectionSum f 13 10 = 1653863894410)
    (h11 : sectionSum f 13 11 = 43263266787)
    (h12 : sectionSum f 13 12 = 440743160)
    (h13 : sectionSum f 13 13 = 1000000) :
    ∑ p ∈ plans 4 13, f p = 30419185087362707 := by
  rw [split_sum]
  change (∑ i ∈ range 14, sectionSum f 13 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]

theorem total : totalExcess blocks samples routing 1000000 13 = 30419185087362707 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10 piece11 piece12 piece13

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 30419185087362707) (base : u = 514501804965567363) :
    t ≤ 544920990052 := by omega

theorem bound (lower : Claim 49 12 58534273371) {F : Family 53} (G : Game F 13) :
    F.card ≤ 544920990052 :=
  combine (projection (r:=11) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At53
#print axioms Erdos1020.Block.At53.bound
