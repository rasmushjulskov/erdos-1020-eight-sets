import SliceExcess
import SliceValue33_9_8
import SlicePeak37

/-! A large excess in the deletion of the last label forces a larger
exterior family. We also give the corresponding estimate on 33 points
throughout the range down to the clique on 31 points. -/
namespace Erdos1020.Slice
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

theorem deletion36 {F : Family 36} (game : Game F 9) (ex : (outs F).Nonempty)
    (big : 56070620 ≤ F.card) : 6871598 ≤ (outs F).card := by
  have b : star 36 9 = 55576180 := by decide +kernel
  have h := margin_count (δ:=494440) (z:=6871597) (a:=6871597) (b:=6377157)
    game (by decide) ex (by rw [show 8+1=9 by rfl,b]; omega) Value33_9_8.gram_cert Value33_9_8.sign
    (by decide +kernel) (by constructor <;> decide +kernel) (by intro lt; omega)
  omega

theorem deletion37 {F : Family 37} (game : Game F 9) (ex : (outs F).Nonempty)
    (big : 72730129 ≤ F.card) : 9414269 ≤ (outs F).card := by
  have b : star 37 9 = 71952364 := by decide +kernel
  have h := margin_count (δ:=777765) (z:=9414268) (a:=9414268) (b:=8636503)
    game (by decide) ex (by rw [show 8+1=9 by rfl,b]; omega) Peak37.gram_cert Peak37.sign
    (by decide +kernel) (by constructor <;> decide +kernel) (by intro lt; omega)
  omega

theorem through_clique {F : Family 33} (game : Game F 8) (ex : (outs F).Nonempty)
    (big : 7888725 ≤ F.card) : 736430 ≤ (outs F).card := by
  have b : star 33 8 = 8031231 := by decide +kernel
  have h := game.outside_cost (k:=7) (by decide) ex
  change F.card + (33-8-3 : ℕ).choose 7 ≤ star 33 8 + (outs F).card at h
  rw [b,show (33-8-3 : ℕ).choose 7 = 170544 by decide +kernel] at h
  have q := paired (k:=6) game (by decide) (by omega)
  change F.card + penalty 33 8 ≤ star 33 8 + (outs F).card at q
  rw [b,show penalty 33 8 = 224808 by decide +kernel] at q
  have step := fun (a z : ℤ) => margin_count (δ:=-142506) (z:=z) (a:=a) (b:=a+142506)
    game (by decide) ex (by rw [show 7+1=8 by rfl,b]; omega) Value30_8_7.gram_cert Value30_8_7.sign (by decide +kernel)
  have s1 := step 82302 367241 (by constructor <;> decide +kernel) (by intro; omega)
  have s2 := step 367242 683191 (by constructor <;> decide +kernel) (by intro; omega)
  have s3 := step 683192 732194 (by constructor <;> decide +kernel) (by intro; omega)
  have s4 := step 732195 736114 (by constructor <;> decide +kernel) (by intro; omega)
  have s5 := step 736115 736405 (by constructor <;> decide +kernel) (by intro; omega)
  have s6 := step 736406 736427 (by constructor <;> decide +kernel) (by intro; omega)
  have s7 := step 736428 736428 (by constructor <;> decide +kernel) (by intro; omega)
  have s8 := step 736429 736429 (by constructor <;> decide +kernel) (by intro; omega)
  omega

end Erdos1020.Slice
#print axioms Erdos1020.Slice.deletion36
#print axioms Erdos1020.Slice.deletion37
#print axioms Erdos1020.Slice.through_clique
