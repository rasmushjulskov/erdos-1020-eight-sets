import OuterRanges
import NinePriceSum
import NextNumbers

/-! Explicit numerical deductions at rank 9. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem single8 (six : SixAt25) (seven : SevenAt29) : ∀ n ≥ 36, Omit n 8 11 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := exact_range six seven hn
  exact ceiling_of_many (k:=7) (by omega) le_rfl h c

theorem bound9x36 : ManyGap 36 9 16011908 :=
  at_boundary (r:=9) (by decide) (by decide +kernel)

theorem bound9x37 (six : SixAt25) (seven : SevenAt29) : ManyGap 37 9 3103547 := by
  intro F g _
  have small := FourBounds.tail8 six seven 33 (by decide)
  rw [show star 33 8 = 8031231 by decide +kernel] at small
  have cap := Block.At37.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound9x38 (six : SixAt25) (seven : SevenAt29) : ManyGap 38 9 2941079 :=
  advance_by (k:=6) (by decide) (bound9x37 six seven) (pair8_37 six seven)
    (m:=2670382) (cost:=1397808) (by decide) (fun g w => Block.mixed_37_9_5_8 g w)
    (by decide +kernel) (by decide +kernel)

theorem bound9x39 (six : SixAt25) (seven : SevenAt29) : ManyGap 39 9 2661726 :=
  advance_by (k:=6) (by decide) (bound9x38 six seven) (pair8_38 six seven)
    (m:=84735) (cost:=1196943) (by decide) (fun g w => Block.mixed_38_9_5_3 g w)
    (by decide +kernel) (by decide +kernel)

theorem bound9x40 (six : SixAt25) (seven : SevenAt29) : ManyGap 40 9 2299975 :=
  advance_by (k:=6) (by decide) (bound9x39 six seven) (eight_later six seven 39 (by decide))
    (m:=12880) (cost:=1499784) (by decide) (fun g w => Block.mixed_39_9_6_3 g w)
    (by decide +kernel) (by decide +kernel)

theorem bound9x41 (six : SixAt25) (seven : SevenAt29) : ManyGap 41 9 1842544 :=
  improve (k:=6) (by decide) (by decide) (bound9x40 six seven) (eight_later six seven 40 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound9x42 (six : SixAt25) (seven : SevenAt29) : ManyGap 42 9 1269283 :=
  improve (k:=6) (by decide) (by decide) (bound9x41 six seven) (eight_later six seven 41 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound9x43 (six : SixAt25) (seven : SevenAt29) : ManyGap 43 9 556792 :=
  improve (k:=6) (by decide) (by decide) (bound9x42 six seven) (eight_later six seven 42 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound9x44 (six : SixAt25) (seven : SevenAt29) : ManyGap 44 9 44 :=
  advance (k:=6) (by decide) (bound9x43 six seven) (eight_later six seven 43 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range9 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 44, ManyGap n 9 44 :=
  many_up (k:=6) (by decide) (by decide) (bound9x44 six seven)
    (fun j hj => single8 six seven j (by omega))

theorem ready9 (six : SixAt25) (seven : SevenAt29) (hn : 42 ≤ n) :
    ∃ d, ManyGap n 9 d ∧ d ≤ (n-13).choose 7 := by
  by_cases e42 : n = 42
  · subst n
    exact ⟨_,(bound9x42 six seven),by decide +kernel⟩
  by_cases e43 : n = 43
  · subst n
    exact ⟨_,(bound9x43 six seven),by decide +kernel⟩
  have hm : 44 ≤ n := by omega
  exact ⟨_,range9 six seven n hm,
    Nat.le_trans (by decide +kernel : 44 ≤ Nat.choose 31 7)
      (Nat.choose_le_choose 7 (Nat.sub_le_sub_right hm 13))⟩

theorem single9 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 42, Omit n 9 12 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready9 six seven hn
  exact ceiling_of_many (k:=8) (by omega) le_rfl h c

theorem restricted9 (six : SixAt25) (seven : SevenAt29)
    (hn : 42 ≤ n) : MixedResult n 9 := by
  obtain ⟨d,h,c⟩ := ready9 six seven hn
  exact mixed_of_many (k:=8) (by decide) (by omega) le_rfl h c

theorem loss9x39 (six : SixAt25) (seven : SevenAt29) : Margin 39 9 216149 :=
  margin_of_many (k:=8) (by decide) (bound9x39 six seven) (by decide +kernel) (by decide +kernel)

theorem loss9x40 (six : SixAt25) (seven : SevenAt29) : Margin 40 9 1696160 :=
  margin_of_many (k:=8) (by decide) (bound9x40 six seven) (by decide +kernel) (by decide +kernel)

theorem loss9x41 (six : SixAt25) (seven : SevenAt29) : Margin 41 9 3633641 :=
  margin_of_many (k:=8) (by decide) (bound9x41 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary9 (six : SixAt25) (seven : SevenAt29)
    (hn : 39 ≤ n) : StarResult n 9 := by
  by_cases e39 : n = 39
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss9x39 six seven)
  by_cases e40 : n = 40
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss9x40 six seven)
  by_cases e41 : n = 41
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss9x41 six seven)
  have hm : 42 ≤ n := by omega
  exact stars_of_mixed (k:=8) (restricted9 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary9
#print axioms Erdos1020.Exterior.restricted9
