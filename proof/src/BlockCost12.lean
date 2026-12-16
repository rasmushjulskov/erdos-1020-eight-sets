import BlockCost12Part1

namespace Erdos1020.Block.At49
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 4 → ℕ)
    (h0 : sectionSum f 12 0 = 102562)
    (h1 : sectionSum f 12 1 = 958947153510)
    (h2 : sectionSum f 12 2 = 115259806410650)
    (h3 : sectionSum f 12 3 = 547575472111366)
    (h4 : sectionSum f 12 4 = 1155589064698266)
    (h5 : sectionSum f 12 5 = 1040962876192734)
    (h6 : sectionSum f 12 6 = 461433839642341)
    (h7 : sectionSum f 12 7 = 109892409884267)
    (h8 : sectionSum f 12 8 = 14157143847396)
    (h9 : sectionSum f 12 9 = 951642869076)
    (h10 : sectionSum f 12 10 = 30308224290)
    (h11 : sectionSum f 12 11 = 370691928)
    (h12 : sectionSum f 12 12 = 1000000) :
    ∑ p ∈ plans 4 12, f p = 3446811882828386 := by
  rw [split_sum]
  change (∑ i ∈ range 13, sectionSum f 12 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]

theorem total : totalExcess blocks samples routing 1000000 12 = 3446811882828386 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10 piece11 piece12

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 3446811882828386) (base : u = 55087461488471130) :
    t ≤ 58534273371 := by omega

theorem bound (lower : Claim 45 11 6295760970) {F : Family 49} (G : Game F 12) :
    F.card ≤ 58534273371 :=
  combine (projection (r:=10) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At49
#print axioms Erdos1020.Block.At49.bound
