import Beyond11
import BlockCost12

/-! Explicit numerical deductions at rank 12. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound12x48 : ManyGap 48 12 11600937088 :=
  at_boundary (r:=12) (by decide) (by decide +kernel)

theorem bound12x49 (six : SixAt25) (seven : SevenAt29) : ManyGap 49 12 5559814990 := by
  intro F g _
  have small : Claim 45 11 6295760970 :=
    loose_bound (k:=10) (by decide) (bound11x45 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At49.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound12x50 (six : SixAt25) (seven : SevenAt29) : ManyGap 50 12 6021437486 :=
  advance (k:=9) (by decide) (bound12x49 six seven) (bound11x49 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x51 (six : SixAt25) (seven : SevenAt29) : ManyGap 51 12 6441747643 :=
  advance (k:=9) (by decide) (bound12x50 six seven) (bound11x50 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x52 (six : SixAt25) (seven : SevenAt29) : ManyGap 52 12 6796230617 :=
  advance (k:=9) (by decide) (bound12x51 six seven) (bound11x51 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x53 (six : SixAt25) (seven : SevenAt29) : ManyGap 53 12 7066773082 :=
  advance (k:=9) (by decide) (bound12x52 six seven) (bound11x52 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x54 (six : SixAt25) (seven : SevenAt29) : ManyGap 54 12 7231160934 :=
  advance (k:=9) (by decide) (bound12x53 six seven) (bound11x53 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x55 (six : SixAt25) (seven : SevenAt29) : ManyGap 55 12 7262205869 :=
  advance (k:=9) (by decide) (bound12x54 six seven) (bound11x54 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x56 (six : SixAt25) (seven : SevenAt29) : ManyGap 56 12 7126821229 :=
  advance (k:=9) (by decide) (bound12x55 six seven) (bound11x55 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x57 (six : SixAt25) (seven : SevenAt29) : ManyGap 57 12 6784959213 :=
  improve (k:=9) (by decide) (by decide) (bound12x56 six seven) (bound11x56 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x58 (six : SixAt25) (seven : SevenAt29) : ManyGap 58 12 6243519215 :=
  improve (k:=9) (by decide) (by decide) (bound12x57 six seven) (bound11x57 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x59 (six : SixAt25) (seven : SevenAt29) : ManyGap 59 12 5561567092 :=
  improve (k:=9) (by decide) (by decide) (bound12x58 six seven) (range11 six seven 58 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x60 (six : SixAt25) (seven : SevenAt29) : ManyGap 60 12 4707628128 :=
  improve (k:=9) (by decide) (by decide) (bound12x59 six seven) (range11 six seven 59 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x61 (six : SixAt25) (seven : SevenAt29) : ManyGap 61 12 3644232423 :=
  improve (k:=9) (by decide) (by decide) (bound12x60 six seven) (range11 six seven 60 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x62 (six : SixAt25) (seven : SevenAt29) : ManyGap 62 12 2326962955 :=
  improve (k:=9) (by decide) (by decide) (bound12x61 six seven) (range11 six seven 61 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x63 (six : SixAt25) (seven : SevenAt29) : ManyGap 63 12 703381052 :=
  improve (k:=9) (by decide) (by decide) (bound12x62 six seven) (range11 six seven 62 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound12x64 (six : SixAt25) (seven : SevenAt29) : ManyGap 64 12 64 :=
  advance (k:=9) (by decide) (bound12x63 six seven) (range11 six seven 63 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range12 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 64, ManyGap n 12 64 :=
  many_up (k:=9) (by decide) (by decide) (bound12x64 six seven)
    (fun j hj => single11 six seven j (by omega))

theorem ready12 (six : SixAt25) (seven : SevenAt29) (hn : 62 ≤ n) :
    ∃ d, ManyGap n 12 d ∧ d ≤ (n-16).choose 10 := by
  by_cases e62 : n = 62
  · subst n
    exact ⟨_,(bound12x62 six seven),by decide +kernel⟩
  by_cases e63 : n = 63
  · subst n
    exact ⟨_,(bound12x63 six seven),by decide +kernel⟩
  have hm : 64 ≤ n := by omega
  exact ⟨_,range12 six seven n hm,
    Nat.le_trans (by decide +kernel : 64 ≤ Nat.choose 48 10)
      (Nat.choose_le_choose 10 (Nat.sub_le_sub_right hm 16))⟩

theorem single12 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 62, Omit n 12 15 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready12 six seven hn
  exact ceiling_of_many (k:=11) (by omega) le_rfl h c

theorem restricted12 (six : SixAt25) (seven : SevenAt29)
    (hn : 62 ≤ n) : MixedResult n 12 := by
  obtain ⟨d,h,c⟩ := ready12 six seven hn
  exact mixed_of_many (k:=11) (by decide) (by omega) le_rfl h c

theorem loss12x58 (six : SixAt25) (seven : SevenAt29) : Margin 58 12 979928107 :=
  margin_of_many (k:=11) (by decide) (bound12x58 six seven) (by decide +kernel) (by decide +kernel)

theorem loss12x59 (six : SixAt25) (seven : SevenAt29) : Margin 59 12 4025106823 :=
  margin_of_many (k:=11) (by decide) (bound12x59 six seven) (by decide +kernel) (by decide +kernel)

theorem loss12x60 (six : SixAt25) (seven : SevenAt29) : Margin 60 12 7924224560 :=
  margin_of_many (k:=11) (by decide) (bound12x60 six seven) (by decide +kernel) (by decide +kernel)

theorem loss12x61 (six : SixAt25) (seven : SevenAt29) : Margin 61 12 12886738059 :=
  margin_of_many (k:=11) (by decide) (bound12x61 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary12 (six : SixAt25) (seven : SevenAt29)
    (hn : 58 ≤ n) : StarResult n 12 := by
  by_cases e58 : n = 58
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss12x58 six seven)
  by_cases e59 : n = 59
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss12x59 six seven)
  by_cases e60 : n = 60
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss12x60 six seven)
  by_cases e61 : n = 61
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss12x61 six seven)
  have hm : 62 ≤ n := by omega
  exact stars_of_mixed (k:=11) (restricted12 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary12
#print axioms Erdos1020.Exterior.restricted12
