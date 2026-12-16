import Beyond10
import BlockCost11

/-! Explicit numerical deductions at rank 11. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound11x44 : ManyGap 44 11 1282187205 :=
  at_boundary (r:=11) (by decide) (by decide +kernel)

theorem bound11x45 (six : SixAt25) (seven : SevenAt29) : ManyGap 45 11 484385751 := by
  intro F g _
  have small : Claim 41 10 678275096 :=
    loose_bound (k:=9) (by decide) (bound10x41 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At45.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound11x46 (six : SixAt25) (seven : SevenAt29) : ManyGap 46 11 508329384 :=
  advance (k:=8) (by decide) (bound11x45 six seven) (bound10x45 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x47 (six : SixAt25) (seven : SevenAt29) : ManyGap 47 11 524947574 :=
  advance (k:=8) (by decide) (bound11x46 six seven) (bound10x46 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x48 (six : SixAt25) (seven : SevenAt29) : ManyGap 48 11 532285431 :=
  advance (k:=8) (by decide) (bound11x47 six seven) (bound10x47 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x49 (six : SixAt25) (seven : SevenAt29) : ManyGap 49 11 527957908 :=
  advance (k:=8) (by decide) (bound11x48 six seven) (bound10x48 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x50 (six : SixAt25) (seven : SevenAt29) : ManyGap 50 11 509073821 :=
  improve (k:=8) (by decide) (by decide) (bound11x49 six seven) (bound10x49 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x51 (six : SixAt25) (seven : SevenAt29) : ManyGap 51 11 472162074 :=
  improve (k:=8) (by decide) (by decide) (bound11x50 six seven) (bound10x50 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x52 (six : SixAt25) (seven : SevenAt29) : ManyGap 52 11 425206425 :=
  improve (k:=8) (by decide) (by decide) (bound11x51 six seven) (bound10x51 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x53 (six : SixAt25) (seven : SevenAt29) : ManyGap 53 11 366007512 :=
  improve (k:=8) (by decide) (by decide) (bound11x52 six seven) (range10 six seven 52 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x54 (six : SixAt25) (seven : SevenAt29) : ManyGap 54 11 291863559 :=
  improve (k:=8) (by decide) (by decide) (bound11x53 six seven) (range10 six seven 53 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x55 (six : SixAt25) (seven : SevenAt29) : ManyGap 55 11 199577988 :=
  improve (k:=8) (by decide) (by decide) (bound11x54 six seven) (range10 six seven 54 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x56 (six : SixAt25) (seven : SevenAt29) : ManyGap 56 11 85386234 :=
  improve (k:=8) (by decide) (by decide) (bound11x55 six seven) (range10 six seven 55 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound11x57 (six : SixAt25) (seven : SevenAt29) : ManyGap 57 11 57 :=
  advance (k:=8) (by decide) (bound11x56 six seven) (range10 six seven 56 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range11 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 57, ManyGap n 11 57 :=
  many_up (k:=8) (by decide) (by decide) (bound11x57 six seven)
    (fun j hj => single10 six seven j (by omega))

theorem ready11 (six : SixAt25) (seven : SevenAt29) (hn : 55 ≤ n) :
    ∃ d, ManyGap n 11 d ∧ d ≤ (n-15).choose 9 := by
  by_cases e55 : n = 55
  · subst n
    exact ⟨_,(bound11x55 six seven),by decide +kernel⟩
  by_cases e56 : n = 56
  · subst n
    exact ⟨_,(bound11x56 six seven),by decide +kernel⟩
  have hm : 57 ≤ n := by omega
  exact ⟨_,range11 six seven n hm,
    Nat.le_trans (by decide +kernel : 57 ≤ Nat.choose 42 9)
      (Nat.choose_le_choose 9 (Nat.sub_le_sub_right hm 15))⟩

theorem single11 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 55, Omit n 11 14 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready11 six seven hn
  exact ceiling_of_many (k:=10) (by omega) le_rfl h c

theorem restricted11 (six : SixAt25) (seven : SevenAt29)
    (hn : 55 ≤ n) : MixedResult n 11 := by
  obtain ⟨d,h,c⟩ := ready11 six seven hn
  exact mixed_of_many (k:=10) (by decide) (by omega) le_rfl h c

theorem loss11x52 (six : SixAt25) (seven : SevenAt29) : Margin 52 11 171930951 :=
  margin_of_many (k:=10) (by decide) (bound11x52 six seven) (by decide +kernel) (by decide +kernel)

theorem loss11x53 (six : SixAt25) (seven : SevenAt29) : Margin 53 11 432749524 :=
  margin_of_many (k:=10) (by decide) (bound11x53 six seven) (by decide +kernel) (by decide +kernel)

theorem loss11x54 (six : SixAt25) (seven : SevenAt29) : Margin 54 11 767712101 :=
  margin_of_many (k:=10) (by decide) (bound11x54 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary11 (six : SixAt25) (seven : SevenAt29)
    (hn : 52 ≤ n) : StarResult n 11 := by
  by_cases e52 : n = 52
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss11x52 six seven)
  by_cases e53 : n = 53
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss11x53 six seven)
  by_cases e54 : n = 54
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss11x54 six seven)
  have hm : 55 ≤ n := by omega
  exact stars_of_mixed (k:=10) (restricted11 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary11
#print axioms Erdos1020.Exterior.restricted11
