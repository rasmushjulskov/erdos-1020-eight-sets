import BlockCost17Part0

namespace Erdos1020.Block.At69
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 3 → ℕ)
    (h0 : sectionSum f 17 0 = 41004767086)
    (h1 : sectionSum f 17 1 = 533537111144)
    (h2 : sectionSum f 17 2 = 3071933712294)
    (h3 : sectionSum f 17 3 = 10180901369872)
    (h4 : sectionSum f 17 4 = 497661919027621278)
    (h5 : sectionSum f 17 5 = 13011953009437630697)
    (h6 : sectionSum f 17 6 = 44662191208063561543)
    (h7 : sectionSum f 17 7 = 73504422189384961038)
    (h8 : sectionSum f 17 8 = 69930226655031675660)
    (h9 : sectionSum f 17 9 = 42138644941185294060)
    (h10 : sectionSum f 17 10 = 16914989293851767860)
    (h11 : sectionSum f 17 11 = 4604019616327469520)
    (h12 : sectionSum f 17 12 = 848707634307416520)
    (h13 : sectionSum f 17 13 = 104179831280203070)
    (h14 : sectionSum f 17 14 = 8221136474505570)
    (h15 : sectionSum f 17 15 = 391439832830820)
    (h16 : sectionSum f 17 16 = 9965153606250)
    (h17 : sectionSum f 17 17 = 100947000000) :
    ∑ p ∈ plans 3 17, f p = 266225632767682504282 := by
  rw [split_sum]
  change (∑ i ∈ range 18, sectionSum f 17 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]

theorem total : totalExcess blocks samples routing 1000000 17 = 266225632767682504282 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10 piece11 piece12 piece13 piece14 piece15 piece16 piece17

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 266225632767682504282) (base : u = 3960047872379376300600) :
    t ≤ 4226273505147058 := by omega

theorem bound (lower : Claim 65 16 450345758144436) {F : Family 69} (G : Game F 17) :
    F.card ≤ 4226273505147058 :=
  combine (projection (r:=15) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At69
#print axioms Erdos1020.Block.At69.bound
