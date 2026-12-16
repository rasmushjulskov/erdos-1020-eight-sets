import StripTotal

/-! Finite linear combinations of uniform permutation inequalities.
The witness sets and the coefficients are checked by the kernel. -/
namespace Erdos1020.Block
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

theorem mixed_33_7_4_3 {F : Family 34} (G : Game F 7)
    (wide : 5475 < (outs (Four.part F false)).card) :
    (Four.part F true).card + 60078 ≤ star 33 6 + (outs (Four.part F true)).card := by
  have sm := drop_game (k:=4) G (by decide)
  have link := last_game (k:=4) G (by decide)
  have bl : ∀ e ∈ Four.part F false, Four.Blocks (Four.part F true) e :=
    fun _ m => G.blocks_link (n:=33) (by decide) m
  have full : Filled (Four.part F false) 7 4 3 :=
    fills sm (by decide) (by decide) (by
      rw [show densePrefix 33 7 4 3 = 5475 by decide +kernel]
      exact wide)
  let M := (group (grid 33 7 4 3)).card
  let x := misses (Four.part F true) 6 7 4 3
  have h0 : M ≤ x 0 + x 1 + x 2 :=
    strip_row (r:=6) bl (by decide) full (p:=marked 6 0) (q:=marked 6 1) (t:=marked 6 2)
      {3,4,5,6,7,8,9} {0,13,14,15,16,17} {1,10,18,19,20,21} {2,11,12,22,23,24}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 1 + x 1 :=
    strip_row (r:=6) bl (by decide) full (p:=marked 6 1) (q:=marked 6 1) (t:=marked 6 1)
      {3,4,5,6,7,8,9} {0,10,13,14,15,16} {1,11,17,18,19,20} {2,12,21,22,23,24}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=2) link (by decide) (by decide) 7 4 3
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 33 6 7 4 3 0 = 46512 by decide +kernel,
      show multiplicity 33 6 7 4 3 1 = 87210 by decide +kernel,
      show multiplicity 33 6 7 4 3 2 = 51300 by decide +kernel]
  change M * 60078 ≤ 0 + 46512 * x 0 + 87210 * x 1 + 51300 * x 2
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 46512 h0) (Nat.mul_le_mul_left 13566 h1))
  omega

theorem mixed_38_9_5_3 {F : Family 39} (G : Game F 9)
    (wide : 84735 < (outs (Four.part F false)).card) :
    (Four.part F true).card + 1196943 ≤ star 38 8 + (outs (Four.part F true)).card := by
  have sm := drop_game (k:=6) G (by decide)
  have link := last_game (k:=6) G (by decide)
  have bl : ∀ e ∈ Four.part F false, Four.Blocks (Four.part F true) e :=
    fun _ m => G.blocks_link (n:=38) (by decide) m
  have full : Filled (Four.part F false) 9 5 3 :=
    fills sm (by decide) (by decide) (by
      rw [show densePrefix 38 9 5 3 = 84735 by decide +kernel]
      exact wide)
  let M := (group (grid 38 9 5 3)).card
  let x := misses (Four.part F true) 8 9 5 3
  have h0 : M ≤ x 0 + x 1 + x 2 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 1) (t:=marked 8 2)
      {3,4,5,6,7,8,9,10,11} {0,15,16,17,18,19,20,21} {1,12,22,23,24,25,26,27} {2,13,14,28,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 1 + x 1 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 1) (t:=marked 8 1)
      {3,4,5,6,7,8,9,10,11} {0,12,15,16,17,18,19,20} {1,13,21,22,23,24,25,26} {2,14,27,28,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=2) link (by decide) (by decide) 9 5 3
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 38 8 9 5 3 0 = 735471 by decide +kernel,
      show multiplicity 38 8 9 5 3 1 = 2119887 by decide +kernel,
      show multiplicity 38 8 9 5 3 2 = 2119887 by decide +kernel]
  change M * 1196943 ≤ 0 + 735471 * x 0 + 2119887 * x 1 + 2119887 * x 2
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 735471 h0) (Nat.mul_le_mul_left 461472 h1))
  omega

theorem mixed_39_9_6_3 {F : Family 40} (G : Game F 9)
    (wide : 12880 < (outs (Four.part F false)).card) :
    (Four.part F true).card + 1499784 ≤ star 39 8 + (outs (Four.part F true)).card := by
  have sm := drop_game (k:=6) G (by decide)
  have link := last_game (k:=6) G (by decide)
  have bl : ∀ e ∈ Four.part F false, Four.Blocks (Four.part F true) e :=
    fun _ m => G.blocks_link (n:=39) (by decide) m
  have full : Filled (Four.part F false) 9 6 3 :=
    fills sm (by decide) (by decide) (by
      rw [show densePrefix 39 9 6 3 = 12880 by decide +kernel]
      exact wide)
  let M := (group (grid 39 9 6 3)).card
  let x := misses (Four.part F true) 8 9 6 3
  have h0 : M ≤ x 0 + x 1 + x 2 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 1) (t:=marked 8 2)
      {3,4,5,6,7,8,9,10,11} {0,15,16,17,18,19,20,21} {1,12,22,23,24,25,26,27} {2,13,14,28,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 1 + x 1 + x 1 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 1) (t:=marked 8 1)
      {3,4,5,6,7,8,9,10,11} {0,12,15,16,17,18,19,20} {1,13,21,22,23,24,25,26} {2,14,27,28,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=2) link (by decide) (by decide) 9 6 3
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 39 8 9 6 3 0 = 1038312 by decide +kernel,
      show multiplicity 39 8 9 6 3 1 = 2422728 by decide +kernel,
      show multiplicity 39 8 9 6 3 2 = 1912680 by decide +kernel]
  change M * 1499784 ≤ 0 + 1038312 * x 0 + 2422728 * x 1 + 1912680 * x 2
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 1038312 h0) (Nat.mul_le_mul_left 461472 h1))
  omega

theorem packed_37_8_5_8 {F : Family 37} (G : Game F 8)
    (wide : 397683 < (outs F).card) :
    F.card + 1560780 ≤ star 37 8 + (outs F).card := by
  have bl : ∀ e ∈ F, Four.Blocks F e := fun _ m => G.blocks m
  have full : Filled F 8 5 8 :=
    fills G (by decide) (by decide) (by
      rw [show densePrefix 37 8 5 8 = 397683 by decide +kernel]
      exact wide)
  let M := (group (grid 37 8 5 8)).card
  let x := misses F 8 8 5 8
  have h0 : M ≤ x 0 + x 1 + x 7 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 1) (t:=marked 8 7)
      {3,4,5,6,7,8,9,10} {0,19,20,21,22,23,24,25} {1,11,26,27,28,29,30,31} {2,12,13,14,15,16,17,18}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h1 : M ≤ x 0 + x 4 + x 4 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 0) (q:=marked 8 4) (t:=marked 8 4)
      {3,4,5,6,7,8,9,10} {0,19,20,21,22,23,24,25} {1,11,12,13,14,26,27,28} {2,15,16,17,18,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h2 : M ≤ x 1 + x 1 + x 6 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 1) (t:=marked 8 6)
      {3,4,5,6,7,8,9,10} {0,11,19,20,21,22,23,24} {1,12,25,26,27,28,29,30} {2,13,14,15,16,17,18,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h3 : M ≤ x 1 + x 2 + x 5 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 2) (t:=marked 8 5)
      {3,4,5,6,7,8,9,10} {0,11,19,20,21,22,23,24} {1,12,13,25,26,27,28,29} {2,14,15,16,17,18,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h4 : M ≤ x 1 + x 3 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 3) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10} {0,11,19,20,21,22,23,24} {1,12,13,14,25,26,27,28} {2,15,16,17,29,30,31,32}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h5 : M ≤ x 1 + x 3 + x 4 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 1) (q:=marked 8 3) (t:=marked 8 4)
      {3,4,5,6,7,8,9,10} {0,11,19,20,21,22,23,24} {1,12,13,14,25,26,27,28} {2,15,16,17,18,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h6 : M ≤ x 2 + x 2 + x 4 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 2) (q:=marked 8 2) (t:=marked 8 4)
      {3,4,5,6,7,8,9,10} {0,11,12,19,20,21,22,23} {1,13,14,24,25,26,27,28} {2,15,16,17,18,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  have h7 : M ≤ x 2 + x 3 + x 3 :=
    strip_row (r:=8) bl (by decide) full (p:=marked 8 2) (q:=marked 8 3) (t:=marked 8 3)
      {3,4,5,6,7,8,9,10} {0,11,12,19,20,21,22,23} {1,13,14,15,24,25,26,27} {2,16,17,18,28,29,30,31}
      (by unfold legalRow slot; simp only [meet_mem]; decide +kernel)
  apply use_price (j:=7) G (by decide) (by decide) 8 5 8
  simp only [sum_range_succ,sum_range_zero]
  rw [show multiplicity 37 8 8 5 8 0 = 95472 by decide +kernel,
      show multiplicity 37 8 8 5 8 1 = 612612 by decide +kernel,
      show multiplicity 37 8 8 5 8 2 = 1413720 by decide +kernel,
      show multiplicity 37 8 8 5 8 3 = 1514700 by decide +kernel,
      show multiplicity 37 8 8 5 8 4 = 807840 by decide +kernel,
      show multiplicity 37 8 8 5 8 5 = 212058 by decide +kernel,
      show multiplicity 37 8 8 5 8 6 = 24948 by decide +kernel,
      show multiplicity 37 8 8 5 8 7 = 990 by decide +kernel]
  change M * 1560780 ≤ 0 + 95472 * x 0 + 612612 * x 1 + 1413720 * x 2 + 1514700 * x 3 + 807840 * x 4 + 212058 * x 5 + 24948 * x 6 + 990 * x 7
  have comb := (Nat.add_le_add (Nat.mul_le_mul_left 990 h0) (Nat.add_le_add (Nat.mul_le_mul_left 94482 h1) (Nat.add_le_add (Nat.mul_le_mul_left 24948 h2) (Nat.add_le_add (Nat.mul_le_mul_left 212058 h3) (Nat.add_le_add (Nat.mul_le_mul_left 53820 h4) (Nat.add_le_add (Nat.mul_le_mul_left 295848 h5) (Nat.add_le_add (Nat.mul_le_mul_left 323028 h6) (Nat.mul_le_mul_left 555606 h7))))))))
  omega

end Erdos1020.Block
#print axioms Erdos1020.Block.mixed_33_7_4_3
#print axioms Erdos1020.Block.mixed_38_9_5_3
#print axioms Erdos1020.Block.mixed_39_9_6_3
#print axioms Erdos1020.Block.packed_37_8_5_8
