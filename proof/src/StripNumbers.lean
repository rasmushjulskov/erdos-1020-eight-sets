import StripTotal

/-! Finite linear combinations of uniform permutation inequalities.
The witness sets and the coefficients are checked by the kernel. -/
namespace Erdos1020.Block
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

theorem packed_37_9_5_6 {F : Family 37} (G : Game F 9)
    (wide : 905542 < (outs F).card) :
    F.card + 2455446 ≤ star 37 9 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 9 5 6 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 37 9 5 6 = 905542 by decide +kernel]
      exact wide)
  let M := (group (grid 37 9 5 6)).card
  let x := misses F 9 9 5 6
  have h0 : M ≤ x 0 + x 3 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 0) (q:=marked 9 3) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,18,19,20,21,22,23,24,25} {1,12,13,14,26,27,28,29,30} {2,15,16,17,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 2 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 1) (q:=marked 9 2) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,12,18,19,20,21,22,23,24} {1,13,14,25,26,27,28,29,30} {2,15,16,17,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 2 + x 2 + x 2 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 2) (q:=marked 9 2) (t:=marked 9 2)
      {3,4,5,6,7,8,9,10,11} {0,12,13,18,19,20,21,22,23} {1,14,15,24,25,26,27,28,29} {2,16,17,30,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=3) G (by decide) (by decide) 9 5 6
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 37 9 9 5 6 0 = 226746 by decide +kernel,
      show multiplicity 37 9 9 5 6 1 = 1511640 by decide +kernel,
      show multiplicity 37 9 9 5 6 2 = 3662820 by decide +kernel,
      show multiplicity 37 9 9 5 6 3 = 4186080 by decide +kernel]
  change M * 2455446 ≤ 0 + 226746 * x 0 + 1511640 * x 1 + 3662820 * x 2 + 4186080 * x 3
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 226746 h0) (Nat.add_le_add (Nat.mul_le_mul_left 1511640 h1) (Nat.mul_le_mul_left 717060 h2)))
  omega

theorem packed_37_9_5_7 {F : Family 37} (G : Game F 9)
    (wide : 1617022 < (outs F).card) :
    F.card + 2712996 ≤ star 37 9 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 9 5 7 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 37 9 5 7 = 1617022 by decide +kernel]
      exact wide)
  let M := (group (grid 37 9 5 7)).card
  let x := misses F 9 9 5 7
  have h0 : M ≤ x 0 + x 3 + x 4 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 0) (q:=marked 9 3) (t:=marked 9 4)
      {3,4,5,6,7,8,9,10,11} {0,19,20,21,22,23,24,25,26} {1,12,13,14,27,28,29,30,31} {2,15,16,17,18,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 3 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 1) (q:=marked 9 3) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,12,19,20,21,22,23,24,25} {1,13,14,15,26,27,28,29,30} {2,16,17,18,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 2 + x 2 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 2) (q:=marked 9 2) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,12,13,19,20,21,22,23,24} {1,14,15,25,26,27,28,29,30} {2,16,17,18,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=4) G (by decide) (by decide) 9 5 7
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 37 9 9 5 7 0 = 131274 by decide +kernel,
      show multiplicity 37 9 9 5 7 1 = 1050192 by decide +kernel,
      show multiplicity 37 9 9 5 7 2 = 3063060 by decide +kernel,
      show multiplicity 37 9 9 5 7 3 = 4241160 by decide +kernel,
      show multiplicity 37 9 9 5 7 4 = 3029400 by decide +kernel]
  change M * 2712996 ≤ 0 + 131274 * x 0 + 1050192 * x 1 + 3063060 * x 2 + 4241160 * x 3 + 3029400 * x 4
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 131274 h0) (Nat.add_le_add (Nat.mul_le_mul_left 1050192 h1) (Nat.mul_le_mul_left 1531530 h2)))
  omega

theorem packed_37_9_5_8 {F : Family 37} (G : Game F 9)
    (wide : 2670382 < (outs F).card) :
    F.card + 2844270 ≤ star 37 9 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 9 5 8 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 37 9 5 8 = 2670382 by decide +kernel]
      exact wide)
  let M := (group (grid 37 9 5 8)).card
  let x := misses F 9 9 5 8
  have h0 : M ≤ x 0 + x 4 + x 4 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 0) (q:=marked 9 4) (t:=marked 9 4)
      {3,4,5,6,7,8,9,10,11} {0,20,21,22,23,24,25,26,27} {1,12,13,14,15,28,29,30,31} {2,16,17,18,19,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 3 + x 4 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 1) (q:=marked 9 3) (t:=marked 9 4)
      {3,4,5,6,7,8,9,10,11} {0,12,20,21,22,23,24,25,26} {1,13,14,15,27,28,29,30,31} {2,16,17,18,19,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 2 + x 2 + x 4 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 2) (q:=marked 9 2) (t:=marked 9 4)
      {3,4,5,6,7,8,9,10,11} {0,12,13,20,21,22,23,24,25} {1,14,15,26,27,28,29,30,31} {2,16,17,18,19,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h3 : M ≤ x 2 + x 3 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 2) (q:=marked 9 3) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,12,13,20,21,22,23,24,25} {1,14,15,16,26,27,28,29,30} {2,17,18,19,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=4) G (by decide) (by decide) 9 5 8
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 37 9 9 5 8 0 = 72930 by decide +kernel,
      show multiplicity 37 9 9 5 8 1 = 700128 by decide +kernel,
      show multiplicity 37 9 9 5 8 2 = 2450448 by decide +kernel,
      show multiplicity 37 9 9 5 8 3 = 4084080 by decide +kernel,
      show multiplicity 37 9 9 5 8 4 = 3534300 by decide +kernel]
  change M * 2844270 ≤ 0 + 72930 * x 0 + 700128 * x 1 + 2450448 * x 2 + 4084080 * x 3 + 3534300 * x 4
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 72930 h0) (Nat.add_le_add (Nat.mul_le_mul_left 700128 h1) (Nat.add_le_add (Nat.mul_le_mul_left 379236 h2) (Nat.mul_le_mul_left 1691976 h3))))
  omega

theorem packed_36_9_5_6 {F : Family 36} (G : Game F 9)
    (wide : 791395 < (outs F).card) :
    F.card + 1603134 ≤ star 36 9 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 9 5 6 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 36 9 5 6 = 791395 by decide +kernel]
      exact wide)
  let M := (group (grid 36 9 5 6)).card
  let x := misses F 9 9 5 6
  have h0 : M ≤ x 0 + x 3 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 0) (q:=marked 9 3) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,18,19,20,21,22,23,24,25} {1,12,13,14,26,27,28,29,30} {2,15,16,17,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 2 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 1) (q:=marked 9 2) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,12,18,19,20,21,22,23,24} {1,13,14,25,26,27,28,29,30} {2,15,16,17,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 2 + x 2 + x 2 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 2) (q:=marked 9 2) (t:=marked 9 2)
      {3,4,5,6,7,8,9,10,11} {0,12,13,18,19,20,21,22,23} {1,14,15,24,25,26,27,28,29} {2,16,17,30,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=3) G (by decide) (by decide) 9 5 6
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 36 9 9 5 6 0 = 131274 by decide +kernel,
      show multiplicity 36 9 9 5 6 1 = 954720 by decide +kernel,
      show multiplicity 36 9 9 5 6 2 = 2506140 by decide +kernel,
      show multiplicity 36 9 9 5 6 3 = 3084480 by decide +kernel]
  change M * 1603134 ≤ 0 + 131274 * x 0 + 954720 * x 1 + 2506140 * x 2 + 3084480 * x 3
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 131274 h0) (Nat.add_le_add (Nat.mul_le_mul_left 954720 h1) (Nat.mul_le_mul_left 517140 h2)))
  omega

theorem packed_36_9_4_5 {F : Family 36} (G : Game F 9)
    (wide : 1519045 < (outs F).card) :
    F.card + 1738386 ≤ star 36 9 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 9 4 5 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 36 9 4 5 = 1519045 by decide +kernel]
      exact wide)
  let M := (group (grid 36 9 4 5)).card
  let x := misses F 9 9 4 5
  have h0 : M ≤ x 0 + x 2 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 0) (q:=marked 9 2) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,17,18,19,20,21,22,23,24} {1,12,13,25,26,27,28,29,30} {2,14,15,16,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 2 + x 2 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 1) (q:=marked 9 2) (t:=marked 9 2)
      {3,4,5,6,7,8,9,10,11} {0,12,17,18,19,20,21,22,23} {1,13,14,24,25,26,27,28,29} {2,15,16,30,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=3) G (by decide) (by decide) 9 4 5
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 36 9 9 4 5 0 = 226746 by decide +kernel,
      show multiplicity 36 9 9 4 5 1 = 1511640 by decide +kernel,
      show multiplicity 36 9 9 4 5 2 = 3662820 by decide +kernel,
      show multiplicity 36 9 9 4 5 3 = 4186080 by decide +kernel]
  change M * 1738386 ≤ 0 + 226746 * x 0 + 1511640 * x 1 + 3662820 * x 2 + 4186080 * x 3
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 226746 h0) (Nat.mul_le_mul_left 1511640 h1))
  omega

theorem mixed_36_9_4_5 {F : Family 37} (G : Game F 9)
    (wide : 1519045 < (outs (Four.part F false)).card) :
    (Four.part F true).card + 912798 ≤ star 36 8 + (outs (Four.part F true)).card := by
  have sm := drop_game (k:=6) G (by decide)
  have link := last_game (k:=6) G (by decide)
  have bl : ∀ e ∈ Four.part F false, Four.Blocks (Four.part F true) e :=
    fun _ m => G.blocks_link (n:=36) (by decide) m
  have full : Filled (Four.part F false) 9 4 5 :=
    fills sm (by decide) (by decide) (by
      rw [show densePrefix 36 9 4 5 = 1519045 by decide +kernel]
      exact wide)
  let M := (group (grid 36 9 4 5)).card
  let x := misses (Four.part F true) 8 9 4 5
  have h0 : M ≤ x 0 + x 2 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 2) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10,11} {0,17,18,19,20,21,22,23} {1,12,13,24,25,26,27,28} {2,14,15,16,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 1 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 1) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10,11} {0,12,17,18,19,20,21,22} {1,13,23,24,25,26,27,28} {2,14,15,16,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 1 + x 2 + x 2 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 2) (t:=marked 8 2)
      {3,4,5,6,7,8,9,10,11} {0,12,17,18,19,20,21,22} {1,13,14,23,24,25,26,27} {2,15,16,28,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=3) link (by decide) (by decide) 9 4 5
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 36 8 9 4 5 0 = 151164 by decide +kernel,
      show multiplicity 36 8 9 4 5 1 = 813960 by decide +kernel,
      show multiplicity 36 8 9 4 5 2 = 1569780 by decide +kernel,
      show multiplicity 36 8 9 4 5 3 = 1395360 by decide +kernel]
  change M * 912798 ≤ 0 + 151164 * x 0 + 813960 * x 1 + 1569780 * x 2 + 1395360 * x 3
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 151164 h0) (Nat.add_le_add (Nat.mul_le_mul_left 52326 h1) (Nat.mul_le_mul_left 709308 h2)))
  omega

end Erdos1020.Block
#print axioms Erdos1020.Block.packed_37_9_5_6
#print axioms Erdos1020.Block.packed_37_9_5_7
#print axioms Erdos1020.Block.packed_37_9_5_8
#print axioms Erdos1020.Block.packed_36_9_5_6
#print axioms Erdos1020.Block.packed_36_9_4_5
#print axioms Erdos1020.Block.mixed_36_9_4_5
