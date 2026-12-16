import Beyond12
import BlockCost13

/-! Explicit numerical deductions at rank 13. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound13x52 : ManyGap 52 13 105512297464 :=
  at_boundary (r:=13) (by decide) (by decide +kernel)

theorem bound13x53 (six : SixAt25) (seven : SevenAt29) : ManyGap 53 13 60841830474 := by
  intro F g _
  have small : Claim 49 12 58534273371 :=
    loose_bound (k:=11) (by decide) (bound12x49 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At53.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound13x54 (six : SixAt25) (seven : SevenAt29) : ManyGap 54 13 67466130140 :=
  advance (k:=10) (by decide) (bound13x53 six seven) (bound12x53 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x55 (six : SixAt25) (seven : SevenAt29) : ManyGap 55 13 74100153698 :=
  advance (k:=10) (by decide) (bound13x54 six seven) (bound12x54 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x56 (six : SixAt25) (seven : SevenAt29) : ManyGap 56 13 80563602531 :=
  advance (k:=10) (by decide) (bound13x55 six seven) (bound12x55 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x57 (six : SixAt25) (seven : SevenAt29) : ManyGap 57 13 86630848100 :=
  advance (k:=10) (by decide) (bound13x56 six seven) (bound12x56 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x58 (six : SixAt25) (seven : SevenAt29) : ManyGap 58 13 92021269025 :=
  advance (k:=10) (by decide) (bound13x57 six seven) (bound12x57 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x59 (six : SixAt25) (seven : SevenAt29) : ManyGap 59 13 96443001702 :=
  advance (k:=10) (by decide) (bound13x58 six seven) (bound12x58 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x60 (six : SixAt25) (seven : SevenAt29) : ManyGap 60 13 99641342201 :=
  advance (k:=10) (by decide) (bound13x59 six seven) (bound12x59 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x61 (six : SixAt25) (seven : SevenAt29) : ManyGap 61 13 101303791556 :=
  advance (k:=10) (by decide) (bound13x60 six seven) (bound12x60 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x62 (six : SixAt25) (seven : SevenAt29) : ManyGap 62 13 101048906185 :=
  advance (k:=10) (by decide) (bound13x61 six seven) (bound12x61 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x63 (six : SixAt25) (seven : SevenAt29) : ManyGap 63 13 98413355584 :=
  advance (k:=10) (by decide) (bound13x62 six seven) (bound12x62 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x64 (six : SixAt25) (seven : SevenAt29) : ManyGap 64 13 92836953555 :=
  improve (k:=10) (by decide) (by decide) (bound13x63 six seven) (bound12x63 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x65 (six : SixAt25) (seven : SevenAt29) : ManyGap 65 13 84933588578 :=
  improve (k:=10) (by decide) (by decide) (bound13x64 six seven) (bound12x64 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x66 (six : SixAt25) (seven : SevenAt29) : ManyGap 66 13 75038659466 :=
  improve (k:=10) (by decide) (by decide) (bound13x65 six seven) (range12 six seven 65 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x67 (six : SixAt25) (seven : SevenAt29) : ManyGap 67 13 62711925726 :=
  improve (k:=10) (by decide) (by decide) (bound13x66 six seven) (range12 six seven 66 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x68 (six : SixAt25) (seven : SevenAt29) : ManyGap 68 13 47428780220 :=
  improve (k:=10) (by decide) (by decide) (bound13x67 six seven) (range12 six seven 67 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x69 (six : SixAt25) (seven : SevenAt29) : ManyGap 69 13 28566443714 :=
  improve (k:=10) (by decide) (by decide) (bound13x68 six seven) (range12 six seven 68 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x70 (six : SixAt25) (seven : SevenAt29) : ManyGap 70 13 5388268758 :=
  improve (k:=10) (by decide) (by decide) (bound13x69 six seven) (range12 six seven 69 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound13x71 (six : SixAt25) (seven : SevenAt29) : ManyGap 71 13 71 :=
  advance (k:=10) (by decide) (bound13x70 six seven) (range12 six seven 70 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range13 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 71, ManyGap n 13 71 :=
  many_up (k:=10) (by decide) (by decide) (bound13x71 six seven)
    (fun j hj => single12 six seven j (by omega))

theorem ready13 (six : SixAt25) (seven : SevenAt29) (hn : 68 ≤ n) :
    ∃ d, ManyGap n 13 d ∧ d ≤ (n-17).choose 11 := by
  by_cases e68 : n = 68
  · subst n
    exact ⟨_,(bound13x68 six seven),by decide +kernel⟩
  by_cases e69 : n = 69
  · subst n
    exact ⟨_,(bound13x69 six seven),by decide +kernel⟩
  by_cases e70 : n = 70
  · subst n
    exact ⟨_,(bound13x70 six seven),by decide +kernel⟩
  have hm : 71 ≤ n := by omega
  exact ⟨_,range13 six seven n hm,
    Nat.le_trans (by decide +kernel : 71 ≤ Nat.choose 54 11)
      (Nat.choose_le_choose 11 (Nat.sub_le_sub_right hm 17))⟩

theorem single13 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 68, Omit n 13 16 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready13 six seven hn
  exact ceiling_of_many (k:=12) (by omega) le_rfl h c

theorem restricted13 (six : SixAt25) (seven : SevenAt29)
    (hn : 68 ≤ n) : MixedResult n 13 := by
  obtain ⟨d,h,c⟩ := ready13 six seven hn
  exact mixed_of_many (k:=12) (by decide) (by omega) le_rfl h c

theorem loss13x65 (six : SixAt25) (seven : SevenAt29) : Margin 65 13 29925346626 :=
  margin_of_many (k:=12) (by decide) (bound13x65 six seven) (by decide +kernel) (by decide +kernel)

theorem loss13x66 (six : SixAt25) (seven : SevenAt29) : Margin 66 13 75496907898 :=
  margin_of_many (k:=12) (by decide) (bound13x66 six seven) (by decide +kernel) (by decide +kernel)

theorem loss13x67 (six : SixAt25) (seven : SevenAt29) : Margin 67 13 133395202974 :=
  margin_of_many (k:=12) (by decide) (bound13x67 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary13 (six : SixAt25) (seven : SevenAt29)
    (hn : 65 ≤ n) : StarResult n 13 := by
  by_cases e65 : n = 65
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss13x65 six seven)
  by_cases e66 : n = 66
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss13x66 six seven)
  by_cases e67 : n = 67
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss13x67 six seven)
  have hm : 68 ≤ n := by omega
  exact stars_of_mixed (k:=12) (restricted13 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary13
#print axioms Erdos1020.Exterior.restricted13
