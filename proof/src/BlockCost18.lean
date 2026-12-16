import BlockCost18Part0

namespace Erdos1020.Block.At73
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 3 → ℕ)
    (h0 : sectionSum f 18 0 = 0)
    (h1 : sectionSum f 18 1 = 0)
    (h2 : sectionSum f 18 2 = 0)
    (h3 : sectionSum f 18 3 = 0)
    (h4 : sectionSum f 18 4 = 2456904137333887780)
    (h5 : sectionSum f 18 5 = 84981810191086780356)
    (h6 : sectionSum f 18 6 = 326680294807412580111)
    (h7 : sectionSum f 18 7 = 601403833696756182642)
    (h8 : sectionSum f 18 8 = 652478443788529521900)
    (h9 : sectionSum f 18 9 = 450451871079967728400)
    (h10 : sectionSum f 18 10 = 209872594156132760490)
    (h11 : sectionSum f 18 11 = 67586603416685825472)
    (h12 : sectionSum f 18 12 = 15126778664888052162)
    (h13 : sectionSum f 18 13 = 2334506193557118000)
    (h14 : sectionSum f 18 14 = 243266989457895150)
    (h15 : sectionSum f 18 15 = 16479779368859840)
    (h16 : sectionSum f 18 16 = 679870870408917)
    (h17 : sectionSum f 18 17 = 15114117586392)
    (h18 : sectionSum f 18 18 = 134596000000) :
    ∑ p ∈ plans 3 18, f p = 2413634082020761187612 := by
  rw [split_sum]
  change (∑ i ∈ range 19, sectionSum f 18 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]

theorem total : totalExcess blocks samples routing 1000000 18 = 2413634082020761187612 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10 piece11 piece12 piece13 piece14 piece15 piece16 piece17 piece18

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 2413634082020761187612) (base : u = 37253920517836987593662) :
    t ≤ 39667554599857748 := by omega

theorem bound (lower : Claim 69 17 4226273505147058) {F : Family 73} (G : Game F 18) :
    F.card ≤ 39667554599857748 :=
  combine (projection (r:=16) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At73
#print axioms Erdos1020.Block.At73.bound
