import StripTotal

/-! Finite linear combinations of uniform permutation inequalities.
The witness sets and the coefficients are checked by the kernel. -/
namespace Erdos1020.Block
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

theorem packed_38_9_5_7 {F : Family 38} (G : Game F 9)
    (wide : 1848385 < (outs F).card) :
    F.card + 4120962 ≤ star 38 9 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 9 5 7 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 38 9 5 7 = 1848385 by decide +kernel]
      exact wide)
  let M := (group (grid 38 9 5 7)).card
  let x := misses F 9 9 5 7
  have h0 : M ≤ x 0 + x 3 + x 4 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 0) (q:=marked 9 3) (t:=marked 9 4)
      {3,4,5,6,7,8,9,10,11} {0,19,20,21,22,23,24,25,26} {1,12,13,14,27,28,29,30,31} {2,15,16,17,18,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 2 + x 4 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 1) (q:=marked 9 2) (t:=marked 9 4)
      {3,4,5,6,7,8,9,10,11} {0,12,19,20,21,22,23,24,25} {1,13,14,26,27,28,29,30,31} {2,15,16,17,18,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 1 + x 3 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 1) (q:=marked 9 3) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,12,19,20,21,22,23,24,25} {1,13,14,15,26,27,28,29,30} {2,16,17,18,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h3 : M ≤ x 2 + x 2 + x 3 :=
    strip_row (r:=9) bl (by decide) full (p:=marked 9 2) (q:=marked 9 2) (t:=marked 9 3)
      {3,4,5,6,7,8,9,10,11} {0,12,13,19,20,21,22,23,24} {1,14,15,25,26,27,28,29,30} {2,16,17,18,31,32,33,34,35}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=4) G (by decide) (by decide) 9 5 7
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 38 9 9 5 7 0 = 226746 by decide +kernel,
      show multiplicity 38 9 9 5 7 1 = 1662804 by decide +kernel,
      show multiplicity 38 9 9 5 7 2 = 4476780 by decide +kernel,
      show multiplicity 38 9 9 5 7 3 = 5755860 by decide +kernel,
      show multiplicity 38 9 9 5 7 4 = 3837240 by decide +kernel]
  change M * 4120962 ≤ 0 + 226746 * x 0 + 1662804 * x 1 + 4476780 * x 2 + 5755860 * x 3 + 3837240 * x 4
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 226746 h0) (Nat.add_le_add (Nat.mul_le_mul_left 13953 h1) (Nat.add_le_add (Nat.mul_le_mul_left 1648850 h2) (Nat.mul_le_mul_left 2231413 h3))))
  omega

theorem packed_38_9_5_8 {F : Family 38} (G : Game F 9)
    (wide : 3068065 < (outs F).card) :
    F.card + 4242078 ≤ star 38 9 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 9 5 8 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 38 9 5 8 = 3068065 by decide +kernel]
      exact wide)
  let M := (group (grid 38 9 5 8)).card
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
  rw [show multiplicity 38 9 9 5 8 0 = 131274 by decide +kernel,
      show multiplicity 38 9 9 5 8 1 = 1145664 by decide +kernel,
      show multiplicity 38 9 9 5 8 2 = 3675672 by decide +kernel,
      show multiplicity 38 9 9 5 8 3 = 5654880 by decide +kernel,
      show multiplicity 38 9 9 5 8 4 = 4544100 by decide +kernel]
  change M * 4242078 ≤ 0 + 131274 * x 0 + 1145664 * x 1 + 3675672 * x 2 + 5654880 * x 3 + 4544100 * x 4
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 131274 h0) (Nat.add_le_add (Nat.mul_le_mul_left 1145664 h1) (Nat.add_le_add (Nat.mul_le_mul_left 710532 h2) (Nat.mul_le_mul_left 2254608 h3))))
  omega

theorem mixed_37_9_5_8 {F : Family 38} (G : Game F 9)
    (wide : 2670382 < (outs (Four.part F false)).card) :
    (Four.part F true).card + 1397808 ≤ star 37 8 + (outs (Four.part F true)).card := by
  have sm := drop_game (k:=6) G (by decide)
  have link := last_game (k:=6) G (by decide)
  have bl : ∀ e ∈ Four.part F false, Four.Blocks (Four.part F true) e :=
    fun _ m => G.blocks_link (n:=37) (by decide) m
  have full : Filled (Four.part F false) 9 5 8 :=
    fills sm (by decide) (by decide) (by
      rw [show densePrefix 37 9 5 8 = 2670382 by decide +kernel]
      exact wide)
  let M := (group (grid 37 9 5 8)).card
  let x := misses (Four.part F true) 8 9 5 8
  have h0 : M ≤ x 0 + x 4 + x 4 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 4) (t:=marked 8 4)
      {3,4,5,6,7,8,9,10,11} {0,20,21,22,23,24,25,26} {1,12,13,14,15,27,28,29} {2,16,17,18,19,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 3 + x 4 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 3) (t:=marked 8 4)
      {3,4,5,6,7,8,9,10,11} {0,12,20,21,22,23,24,25} {1,13,14,15,26,27,28,29} {2,16,17,18,19,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 2 + x 2 + x 4 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 2) (q:=marked 8 2) (t:=marked 8 4)
      {3,4,5,6,7,8,9,10,11} {0,12,13,20,21,22,23,24} {1,14,15,25,26,27,28,29} {2,16,17,18,19,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h3 : M ≤ x 2 + x 3 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 2) (q:=marked 8 3) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10,11} {0,12,13,20,21,22,23,24} {1,14,15,16,25,26,27,28} {2,17,18,19,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=4) link (by decide) (by decide) 9 5 8
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 37 8 9 5 8 0 = 58344 by decide +kernel,
      show multiplicity 37 8 9 5 8 1 = 445536 by decide +kernel,
      show multiplicity 37 8 9 5 8 2 = 1225224 by decide +kernel,
      show multiplicity 37 8 9 5 8 3 = 1570800 by decide +kernel,
      show multiplicity 37 8 9 5 8 4 = 1009800 by decide +kernel]
  change M * 1397808 ≤ 0 + 58344 * x 0 + 445536 * x 1 + 1225224 * x 2 + 1570800 * x 3 + 1009800 * x 4
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 58344 h0) (Nat.add_le_add (Nat.mul_le_mul_left 445536 h1) (Nat.add_le_add (Nat.mul_le_mul_left 331296 h2) (Nat.mul_le_mul_left 562632 h3))))
  omega

theorem packed_37_8_4_6 {F : Family 37} (G : Game F 8)
    (wide : 570933 < (outs F).card) :
    F.card + 1705440 ≤ star 37 8 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 8 4 6 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 37 8 4 6 = 570933 by decide +kernel]
      exact wide)
  let M := (group (grid 37 8 4 6)).card
  let x := misses F 8 8 4 6
  have h0 : M ≤ x 0 + x 3 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 3) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10} {0,17,18,19,20,21,22,23} {1,11,12,13,24,25,26,27} {2,14,15,16,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 2 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 2) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10} {0,11,17,18,19,20,21,22} {1,12,13,23,24,25,26,27} {2,14,15,16,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 2 + x 2 + x 2 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 2) (q:=marked 8 2) (t:=marked 8 2)
      {3,4,5,6,7,8,9,10} {0,11,12,17,18,19,20,21} {1,13,14,22,23,24,25,26} {2,15,16,27,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=3) G (by decide) (by decide) 8 4 6
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 37 8 8 4 6 0 = 232560 by decide +kernel,
      show multiplicity 37 8 8 4 6 1 = 1162800 by decide +kernel,
      show multiplicity 37 8 8 4 6 2 = 2093040 by decide +kernel,
      show multiplicity 37 8 8 4 6 3 = 1744200 by decide +kernel]
  change M * 1705440 ≤ 0 + 232560 * x 0 + 1162800 * x 1 + 2093040 * x 2 + 1744200 * x 3
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 232560 h0) (Nat.add_le_add (Nat.mul_le_mul_left 1162800 h1) (Nat.mul_le_mul_left 310080 h2)))
  omega

theorem packed_36_8_4_5 {F : Family 36} (G : Game F 8)
    (wide : 279081 < (outs F).card) :
    F.card + 1116288 ≤ star 36 8 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 8 4 5 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 36 8 4 5 = 279081 by decide +kernel]
      exact wide)
  let M := (group (grid 36 8 4 5)).card
  let x := misses F 8 8 4 5
  have h0 : M ≤ x 0 + x 2 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 2) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10} {0,16,17,18,19,20,21,22} {1,11,12,23,24,25,26,27} {2,13,14,15,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 1 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 1) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10} {0,11,16,17,18,19,20,21} {1,12,22,23,24,25,26,27} {2,13,14,15,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 1 + x 2 + x 2 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 2) (t:=marked 8 2)
      {3,4,5,6,7,8,9,10} {0,11,16,17,18,19,20,21} {1,12,13,22,23,24,25,26} {2,14,15,27,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=3) G (by decide) (by decide) 8 4 5
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 36 8 8 4 5 0 = 232560 by decide +kernel,
      show multiplicity 36 8 8 4 5 1 = 1046520 by decide +kernel,
      show multiplicity 36 8 8 4 5 2 = 1674432 by decide +kernel,
      show multiplicity 36 8 8 4 5 3 = 1220940 by decide +kernel]
  change M * 1116288 ≤ 0 + 232560 * x 0 + 1046520 * x 1 + 1674432 * x 2 + 1220940 * x 3
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 232560 h0) (Nat.add_le_add (Nat.mul_le_mul_left 162792 h1) (Nat.mul_le_mul_left 720936 h2)))
  omega

theorem packed_36_8_4_6 {F : Family 36} (G : Game F 8)
    (wide : 502227 < (outs F).card) :
    F.card + 1217064 ≤ star 36 8 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 8 4 6 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 36 8 4 6 = 502227 by decide +kernel]
      exact wide)
  let M := (group (grid 36 8 4 6)).card
  let x := misses F 8 8 4 6
  have h0 : M ≤ x 0 + x 3 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 3) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10} {0,17,18,19,20,21,22,23} {1,11,12,13,24,25,26,27} {2,14,15,16,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 2 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 2) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10} {0,11,17,18,19,20,21,22} {1,12,13,23,24,25,26,27} {2,14,15,16,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 2 + x 2 + x 2 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 2) (q:=marked 8 2) (t:=marked 8 2)
      {3,4,5,6,7,8,9,10} {0,11,12,17,18,19,20,21} {1,13,14,22,23,24,25,26} {2,15,16,27,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=3) G (by decide) (by decide) 8 4 6
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 36 8 8 4 6 0 = 151164 by decide +kernel,
      show multiplicity 36 8 8 4 6 1 = 813960 by decide +kernel,
      show multiplicity 36 8 8 4 6 2 = 1569780 by decide +kernel,
      show multiplicity 36 8 8 4 6 3 = 1395360 by decide +kernel]
  change M * 1217064 ≤ 0 + 151164 * x 0 + 813960 * x 1 + 1569780 * x 2 + 1395360 * x 3
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 151164 h0) (Nat.add_le_add (Nat.mul_le_mul_left 813960 h1) (Nat.mul_le_mul_left 251940 h2)))
  omega

end Erdos1020.Block
#print axioms Erdos1020.Block.packed_38_9_5_7
#print axioms Erdos1020.Block.packed_38_9_5_8
#print axioms Erdos1020.Block.mixed_37_9_5_8
#print axioms Erdos1020.Block.packed_37_8_4_6
#print axioms Erdos1020.Block.packed_36_8_4_5
#print axioms Erdos1020.Block.packed_36_8_4_6
