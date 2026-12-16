import NinePart9

namespace Erdos1020.Block.At37
open Four Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem tenth (f : Profile 5 → ℕ)
    (h0 : sectionSum f 9 0 = 294271)
    (h1 : sectionSum f 9 1 = 2683130524)
    (h2 : sectionSum f 9 2 = 287461183229)
    (h3 : sectionSum f 9 3 = 962686390996)
    (h4 : sectionSum f 9 4 = 1471815374533)
    (h5 : sectionSum f 9 5 = 921848655923)
    (h6 : sectionSum f 9 6 = 257752181635)
    (h7 : sectionSum f 9 7 = 32539031362)
    (h8 : sectionSum f 9 8 = 1690007282)
    (h9 : sectionSum f 9 9 = 26541865) :
    ∑ p ∈ plans 5 9, f p = 3938502791620 := by
  rw [split_sum]
  change (∑ i ∈ range 10, sectionSum f 9 i) = _
  simp only [sum_range_succ,sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

theorem total : totalExcess blocks samples routing 1000000 9 = 3938502791620 :=
  tenth fee sub0 sub1 sub2 sub3 sub4 sub5 sub6 sub7 sub8 sub9

theorem combine {u v t : ℕ} (ub : 1000000 * t ≤ u + v)
    (cost : v = 3938502791620) (base : u = 69689730036771) :
    t ≤ 73628232 := by omega

theorem bound (lower : Claim 33 8 8031231) {F : Family 37} (G : Game F 9) :
    F.card ≤ 73628232 :=
  combine (projection (r:=7) ordered G (by decide) lower ready routing 1000000) total base_price

end Erdos1020.Block.At37
#print axioms Erdos1020.Block.At37.total
#print axioms Erdos1020.Block.At37.bound
