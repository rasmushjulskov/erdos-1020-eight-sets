import ExactStatement

/-! Negative control: increasing f(32; 8, 4) by 1 must fail to typecheck. -/
theorem tampered_32 : Erdos1020.f 32 8 4 = 7888726 := by
  rw [Erdos1020.eight_all 32]
  decide +kernel
