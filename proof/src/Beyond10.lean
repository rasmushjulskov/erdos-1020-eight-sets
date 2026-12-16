import Beyond09
import BlockCost10

/-! Explicit numerical deductions at rank 10. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound10x40 : ManyGap 40 10 142664104 :=
  at_boundary (r:=10) (by decide) (by decide +kernel)

theorem bound10x41 (six : SixAt25) (seven : SevenAt29) : ManyGap 41 10 39036419 := by
  intro F g _
  have small : Claim 37 9 73628232 :=
    loose_bound (k:=8) (by decide) (bound9x37 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At41.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound10x42 (six : SixAt25) (seven : SevenAt29) : ManyGap 42 10 39398913 :=
  advance (k:=7) (by decide) (bound10x41 six seven) (bound9x41 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x43 (six : SixAt25) (seven : SevenAt29) : ManyGap 43 10 38730676 :=
  advance (k:=7) (by decide) (bound10x42 six seven) (bound9x42 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x44 (six : SixAt25) (seven : SevenAt29) : ManyGap 44 10 36820067 :=
  improve (k:=7) (by decide) (by decide) (bound10x43 six seven) (bound9x43 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x45 (six : SixAt25) (seven : SevenAt29) : ManyGap 45 10 33868158 :=
  improve (k:=7) (by decide) (by decide) (bound10x44 six seven) (bound9x44 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x46 (six : SixAt25) (seven : SevenAt29) : ManyGap 46 10 29766065 :=
  improve (k:=7) (by decide) (by decide) (bound10x45 six seven) (range9 six seven 45 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x47 (six : SixAt25) (seven : SevenAt29) : ManyGap 47 10 24587869 :=
  improve (k:=7) (by decide) (by decide) (bound10x46 six seven) (range9 six seven 46 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x48 (six : SixAt25) (seven : SevenAt29) : ManyGap 48 10 18100729 :=
  improve (k:=7) (by decide) (by decide) (bound10x47 six seven) (range9 six seven 47 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x49 (six : SixAt25) (seven : SevenAt29) : ManyGap 49 10 10031349 :=
  improve (k:=7) (by decide) (by decide) (bound10x48 six seven) (range9 six seven 48 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x50 (six : SixAt25) (seven : SevenAt29) : ManyGap 50 10 73113 :=
  improve (k:=7) (by decide) (by decide) (bound10x49 six seven) (range9 six seven 49 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound10x51 (six : SixAt25) (seven : SevenAt29) : ManyGap 51 10 51 :=
  advance (k:=7) (by decide) (bound10x50 six seven) (range9 six seven 50 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range10 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 51, ManyGap n 10 51 :=
  many_up (k:=7) (by decide) (by decide) (bound10x51 six seven)
    (fun j hj => single9 six seven j (by omega))

theorem ready10 (six : SixAt25) (seven : SevenAt29) (hn : 48 ≤ n) :
    ∃ d, ManyGap n 10 d ∧ d ≤ (n-14).choose 8 := by
  by_cases e48 : n = 48
  · subst n
    exact ⟨_,(bound10x48 six seven),by decide +kernel⟩
  by_cases e49 : n = 49
  · subst n
    exact ⟨_,(bound10x49 six seven),by decide +kernel⟩
  by_cases e50 : n = 50
  · subst n
    exact ⟨_,(bound10x50 six seven),by decide +kernel⟩
  have hm : 51 ≤ n := by omega
  exact ⟨_,range10 six seven n hm,
    Nat.le_trans (by decide +kernel : 51 ≤ Nat.choose 37 8)
      (Nat.choose_le_choose 8 (Nat.sub_le_sub_right hm 14))⟩

theorem single10 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 48, Omit n 10 13 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready10 six seven hn
  exact ceiling_of_many (k:=9) (by omega) le_rfl h c

theorem restricted10 (six : SixAt25) (seven : SevenAt29)
    (hn : 48 ≤ n) : MixedResult n 10 := by
  obtain ⟨d,h,c⟩ := ready10 six seven hn
  exact mixed_of_many (k:=9) (by decide) (by omega) le_rfl h c

theorem loss10x45 (six : SixAt25) (seven : SevenAt29) : Margin 45 10 2069367 :=
  margin_of_many (k:=9) (by decide) (bound10x45 six seven) (by decide +kernel) (by decide +kernel)

theorem loss10x46 (six : SixAt25) (seven : SevenAt29) : Margin 46 10 19319335 :=
  margin_of_many (k:=9) (by decide) (bound10x46 six seven) (by decide +kernel) (by decide +kernel)

theorem loss10x47 (six : SixAt25) (seven : SevenAt29) : Margin 47 10 41747543 :=
  margin_of_many (k:=9) (by decide) (bound10x47 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary10 (six : SixAt25) (seven : SevenAt29)
    (hn : 45 ≤ n) : StarResult n 10 := by
  by_cases e45 : n = 45
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss10x45 six seven)
  by_cases e46 : n = 46
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss10x46 six seven)
  by_cases e47 : n = 47
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss10x47 six seven)
  have hm : 48 ≤ n := by omega
  exact stars_of_mixed (k:=9) (restricted10 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary10
#print axioms Erdos1020.Exterior.restricted10
