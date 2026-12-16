import BlockCost14Part0

namespace Erdos1020.Block.At57
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 3 → ℕ)
    (h0 : sectionSum f 14 0 = 406174618)
    (h1 : sectionSum f 14 1 = 5220759643)
    (h2 : sectionSum f 14 2 = 25602351965)
    (h3 : sectionSum f 14 3 = 511446901821290)
    (h4 : sectionSum f 14 4 = 15113935684261418)
    (h5 : sectionSum f 14 5 = 63829489234552990)
    (h6 : sectionSum f 14 6 = 115092278442289466)
    (h7 : sectionSum f 14 7 = 102576994854689158)
    (h8 : sectionSum f 14 8 = 52703461065999744)
    (h9 : sectionSum f 14 9 = 16571928643128716)
    (h10 : sectionSum f 14 10 = 3223328550302432)
    (h11 : sectionSum f 14 11 = 379997742075588)
    (h12 : sectionSum f 14 12 = 25693963124544)
    (h13 : sectionSum f 14 13 = 886606731024)
    (h14 : sectionSum f 14 14 = 11628000000) :
    ∑ p ∈ plans 3 14, f p = 370029484546262596 := by
  rw [split_sum]
  change (∑ i ∈ range 15, sectionSum f 14 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

theorem total : totalExcess blocks samples routing 1000000 14 = 370029484546262596 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10 piece11 piece12 piece13 piece14

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 370029484546262596) (base : u = 4743724671223237888) :
    t ≤ 5113754155769 := by omega

theorem bound (lower : Claim 53 13 544920990052) {F : Family 57} (G : Game F 14) :
    F.card ≤ 5113754155769 :=
  combine (projection (r:=12) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At57
#print axioms Erdos1020.Block.At57.bound
