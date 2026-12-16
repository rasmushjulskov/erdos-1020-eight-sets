import ExactStatement

/-! Negative control: increasing f(33; 8, 4) by 1 must fail to typecheck. -/
theorem tampered_33 : Erdos1020.f 33 8 4 = 8031232 := by
  rw [Erdos1020.eight_at_33]
  decide +kernel
