import Beyond15
import BlockCost16

/-! Explicit numerical deductions at rank 16. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound16x64 : ManyGap 64 16 81130554011462 :=
  at_boundary (r:=16) (by decide) (by decide +kernel)

theorem bound16x65 (six : SixAt25) (seven : SevenAt29) : ManyGap 65 16 76320884187405 := by
  intro F g _
  have small : Claim 61 15 47996719625093 :=
    loose_bound (k:=14) (by decide) (bound15x61 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At65.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound16x66 (six : SixAt25) (seven : SevenAt29) : ManyGap 66 16 88047861048278 :=
  advance (k:=13) (by decide) (bound16x65 six seven) (bound15x65 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x67 (six : SixAt25) (seven : SevenAt29) : ManyGap 67 16 101029127571441 :=
  advance (k:=13) (by decide) (bound16x66 six seven) (bound15x66 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x68 (six : SixAt25) (seven : SevenAt29) : ManyGap 68 16 115283819623833 :=
  advance (k:=13) (by decide) (bound16x67 six seven) (bound15x67 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x69 (six : SixAt25) (seven : SevenAt29) : ManyGap 69 16 130802032481603 :=
  advance (k:=13) (by decide) (bound16x68 six seven) (bound15x68 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x70 (six : SixAt25) (seven : SevenAt29) : ManyGap 70 16 147537456609862 :=
  advance (k:=13) (by decide) (bound16x69 six seven) (bound15x69 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x71 (six : SixAt25) (seven : SevenAt29) : ManyGap 71 16 165398374300194 :=
  advance (k:=13) (by decide) (bound16x70 six seven) (bound15x70 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x72 (six : SixAt25) (seven : SevenAt29) : ManyGap 72 16 184236700699127 :=
  advance (k:=13) (by decide) (bound16x71 six seven) (bound15x71 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x73 (six : SixAt25) (seven : SevenAt29) : ManyGap 73 16 203834700562289 :=
  advance (k:=13) (by decide) (bound16x72 six seven) (bound15x72 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x74 (six : SixAt25) (seven : SevenAt29) : ManyGap 74 16 223911926719461 :=
  advance (k:=13) (by decide) (bound16x73 six seven) (bound15x73 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x75 (six : SixAt25) (seven : SevenAt29) : ManyGap 75 16 244117529162114 :=
  advance (k:=13) (by decide) (bound16x74 six seven) (bound15x74 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x76 (six : SixAt25) (seven : SevenAt29) : ManyGap 76 16 264014550794289 :=
  advance (k:=13) (by decide) (bound16x75 six seven) (bound15x75 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x77 (six : SixAt25) (seven : SevenAt29) : ManyGap 77 16 283061140154087 :=
  advance (k:=13) (by decide) (bound16x76 six seven) (bound15x76 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x78 (six : SixAt25) (seven : SevenAt29) : ManyGap 78 16 300588154752109 :=
  advance (k:=13) (by decide) (bound16x77 six seven) (bound15x77 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x79 (six : SixAt25) (seven : SevenAt29) : ManyGap 79 16 315772551712316 :=
  advance (k:=13) (by decide) (bound16x78 six seven) (bound15x78 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x80 (six : SixAt25) (seven : SevenAt29) : ManyGap 80 16 327930538696011 :=
  advance (k:=13) (by decide) (bound16x79 six seven) (bound15x79 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x81 (six : SixAt25) (seven : SevenAt29) : ManyGap 81 16 336324535970239 :=
  advance (k:=13) (by decide) (bound16x80 six seven) (bound15x80 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x82 (six : SixAt25) (seven : SevenAt29) : ManyGap 82 16 340055526872963 :=
  advance (k:=13) (by decide) (bound16x81 six seven) (bound15x81 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x83 (six : SixAt25) (seven : SevenAt29) : ManyGap 83 16 338031574730433 :=
  advance (k:=13) (by decide) (bound16x82 six seven) (bound15x82 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x84 (six : SixAt25) (seven : SevenAt29) : ManyGap 84 16 328930921858777 :=
  advance (k:=13) (by decide) (bound16x83 six seven) (bound15x83 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x85 (six : SixAt25) (seven : SevenAt29) : ManyGap 85 16 311158857760616 :=
  improve (k:=13) (by decide) (by decide) (bound16x84 six seven) (bound15x84 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x86 (six : SixAt25) (seven : SevenAt29) : ManyGap 86 16 286682163275661 :=
  improve (k:=13) (by decide) (by decide) (bound16x85 six seven) (bound15x85 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x87 (six : SixAt25) (seven : SevenAt29) : ManyGap 87 16 256387520312546 :=
  improve (k:=13) (by decide) (by decide) (bound16x86 six seven) (range15 six seven 86 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x88 (six : SixAt25) (seven : SevenAt29) : ManyGap 88 16 219021832275975 :=
  improve (k:=13) (by decide) (by decide) (bound16x87 six seven) (range15 six seven 87 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x89 (six : SixAt25) (seven : SevenAt29) : ManyGap 89 16 173089055271564 :=
  improve (k:=13) (by decide) (by decide) (bound16x88 six seven) (range15 six seven 88 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x90 (six : SixAt25) (seven : SevenAt29) : ManyGap 90 16 116808136592841 :=
  improve (k:=13) (by decide) (by decide) (bound16x89 six seven) (range15 six seven 89 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x91 (six : SixAt25) (seven : SevenAt29) : ManyGap 91 16 48064513445566 :=
  improve (k:=13) (by decide) (by decide) (bound16x90 six seven) (range15 six seven 90 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound16x92 (six : SixAt25) (seven : SevenAt29) : ManyGap 92 16 92 :=
  advance (k:=13) (by decide) (bound16x91 six seven) (range15 six seven 91 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range16 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 92, ManyGap n 16 92 :=
  many_up (k:=13) (by decide) (by decide) (bound16x92 six seven)
    (fun j hj => single15 six seven j (by omega))

theorem ready16 (six : SixAt25) (seven : SevenAt29) (hn : 90 ≤ n) :
    ∃ d, ManyGap n 16 d ∧ d ≤ (n-20).choose 14 := by
  by_cases e90 : n = 90
  · subst n
    exact ⟨_,(bound16x90 six seven),by decide +kernel⟩
  by_cases e91 : n = 91
  · subst n
    exact ⟨_,(bound16x91 six seven),by decide +kernel⟩
  have hm : 92 ≤ n := by omega
  exact ⟨_,range16 six seven n hm,
    Nat.le_trans (by decide +kernel : 92 ≤ Nat.choose 72 14)
      (Nat.choose_le_choose 14 (Nat.sub_le_sub_right hm 20))⟩

theorem single16 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 90, Omit n 16 19 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready16 six seven hn
  exact ceiling_of_many (k:=15) (by omega) le_rfl h c

theorem restricted16 (six : SixAt25) (seven : SevenAt29)
    (hn : 90 ≤ n) : MixedResult n 16 := by
  obtain ⟨d,h,c⟩ := ready16 six seven hn
  exact mixed_of_many (k:=15) (by decide) (by omega) le_rfl h c

theorem loss16x85 (six : SixAt25) (seven : SevenAt29) : Margin 85 16 18200959603000 :=
  margin_of_many (k:=15) (by decide) (bound16x85 six seven) (by decide +kernel) (by decide +kernel)

theorem loss16x86 (six : SixAt25) (seven : SevenAt29) : Margin 86 16 136512359889555 :=
  margin_of_many (k:=15) (by decide) (bound16x86 six seven) (by decide +kernel) (by decide +kernel)

theorem loss16x87 (six : SixAt25) (seven : SevenAt29) : Margin 87 16 285118403139310 :=
  margin_of_many (k:=15) (by decide) (bound16x87 six seven) (by decide +kernel) (by decide +kernel)

theorem loss16x88 (six : SixAt25) (seven : SevenAt29) : Margin 88 16 471090134425721 :=
  margin_of_many (k:=15) (by decide) (bound16x88 six seven) (by decide +kernel) (by decide +kernel)

theorem loss16x89 (six : SixAt25) (seven : SevenAt29) : Margin 89 16 702994642716628 :=
  margin_of_many (k:=15) (by decide) (bound16x89 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary16 (six : SixAt25) (seven : SevenAt29)
    (hn : 85 ≤ n) : StarResult n 16 := by
  by_cases e85 : n = 85
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss16x85 six seven)
  by_cases e86 : n = 86
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss16x86 six seven)
  by_cases e87 : n = 87
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss16x87 six seven)
  by_cases e88 : n = 88
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss16x88 six seven)
  by_cases e89 : n = 89
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss16x89 six seven)
  have hm : 90 ≤ n := by omega
  exact stars_of_mixed (k:=15) (restricted16 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary16
#print axioms Erdos1020.Exterior.restricted16
