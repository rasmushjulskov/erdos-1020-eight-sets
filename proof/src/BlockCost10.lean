import BlockCost10Part5

namespace Erdos1020.Block.At41
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem all_pieces (f : Profile 5 → ℕ)
    (h0 : sectionSum f 10 0 = 18275702781)
    (h1 : sectionSum f 10 1 = 1489819628132)
    (h2 : sectionSum f 10 2 = 7779750239602)
    (h3 : sectionSum f 10 3 = 14377136863432)
    (h4 : sectionSum f 10 4 = 9569866216656)
    (h5 : sectionSum f 10 5 = 2548028067082)
    (h6 : sectionSum f 10 6 = 292055415679)
    (h7 : sectionSum f 10 7 = 13149477760)
    (h8 : sectionSum f 10 8 = 176406784)
    (h9 : sectionSum f 10 9 = 0)
    (h10 : sectionSum f 10 10 = 0) :
    ∑ p ∈ plans 5 10, f p = 36088258017908 := by
  rw [split_sum]
  change (∑ i ∈ range 11, sectionSum f 10 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

theorem total : totalExcess blocks samples routing 1000000 10 = 36088258017908 :=
  all_pieces fee piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7 piece8 piece9 piece10

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 36088258017908) (base : u = 642186838440408) :
    t ≤ 678275096 := by omega

theorem bound (lower : Claim 37 9 73628232) {F : Family 41} (G : Game F 10) :
    F.card ≤ 678275096 :=
  combine (projection (r:=8) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At41
#print axioms Erdos1020.Block.At41.bound
