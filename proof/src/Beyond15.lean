import Beyond14
import BlockCost15

/-! Explicit numerical deductions at rank 15. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound15x60 : ManyGap 60 15 8829939469700 :=
  at_boundary (r:=15) (by decide) (by decide +kernel)

theorem bound15x61 (six : SixAt25) (seven : SevenAt29) : ManyGap 61 15 7313255632853 := by
  intro F g _
  have small : Claim 57 14 5113754155769 :=
    loose_bound (k:=13) (by decide) (bound14x57 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At61.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound15x62 (six : SixAt25) (seven : SevenAt29) : ManyGap 62 15 8329219427358 :=
  advance (k:=12) (by decide) (bound15x61 six seven) (bound14x61 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x63 (six : SixAt25) (seven : SevenAt29) : ManyGap 63 15 9429676892182 :=
  advance (k:=12) (by decide) (bound15x62 six seven) (bound14x62 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x64 (six : SixAt25) (seven : SevenAt29) : ManyGap 64 15 10608964736588 :=
  advance (k:=12) (by decide) (bound15x63 six seven) (bound14x63 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x65 (six : SixAt25) (seven : SevenAt29) : ManyGap 65 15 11857503113408 :=
  advance (k:=12) (by decide) (bound15x64 six seven) (bound14x64 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x66 (six : SixAt25) (seven : SevenAt29) : ManyGap 66 15 13160853989263 :=
  advance (k:=12) (by decide) (bound15x65 six seven) (bound14x65 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x67 (six : SixAt25) (seven : SevenAt29) : ManyGap 67 15 14499871702539 :=
  advance (k:=12) (by decide) (bound15x66 six seven) (bound14x66 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x68 (six : SixAt25) (seven : SevenAt29) : ManyGap 68 15 15850478176002 :=
  advance (k:=12) (by decide) (bound15x67 six seven) (bound14x67 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x69 (six : SixAt25) (seven : SevenAt29) : ManyGap 69 15 17182548381695 :=
  advance (k:=12) (by decide) (bound15x68 six seven) (bound14x68 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x70 (six : SixAt25) (seven : SevenAt29) : ManyGap 70 15 18458577511132 :=
  advance (k:=12) (by decide) (bound15x69 six seven) (bound14x69 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x71 (six : SixAt25) (seven : SevenAt29) : ManyGap 71 15 19632093348433 :=
  advance (k:=12) (by decide) (bound15x70 six seven) (bound14x70 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x72 (six : SixAt25) (seven : SevenAt29) : ManyGap 72 15 20645772236502 :=
  advance (k:=12) (by decide) (bound15x71 six seven) (bound14x71 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x73 (six : SixAt25) (seven : SevenAt29) : ManyGap 73 15 21452185395062 :=
  advance (k:=12) (by decide) (bound15x72 six seven) (bound14x72 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x74 (six : SixAt25) (seven : SevenAt29) : ManyGap 74 15 21999792322373 :=
  advance (k:=12) (by decide) (bound15x73 six seven) (bound14x73 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x75 (six : SixAt25) (seven : SevenAt29) : ManyGap 75 15 22225664106025 :=
  advance (k:=12) (by decide) (bound15x74 six seven) (bound14x74 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x76 (six : SixAt25) (seven : SevenAt29) : ManyGap 76 15 22053268706798 :=
  advance (k:=12) (by decide) (bound15x75 six seven) (bound14x75 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x77 (six : SixAt25) (seven : SevenAt29) : ManyGap 77 15 21389881682882 :=
  advance (k:=12) (by decide) (bound15x76 six seven) (bound14x76 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x78 (six : SixAt25) (seven : SevenAt29) : ManyGap 78 15 20123568101167 :=
  improve (k:=12) (by decide) (by decide) (bound15x77 six seven) (bound14x77 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x79 (six : SixAt25) (seven : SevenAt29) : ManyGap 79 15 18444337487275 :=
  improve (k:=12) (by decide) (by decide) (bound15x78 six seven) (bound14x78 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x80 (six : SixAt25) (seven : SevenAt29) : ManyGap 80 15 16359578391778 :=
  improve (k:=12) (by decide) (by decide) (bound15x79 six seven) (range14 six seven 79 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x81 (six : SixAt25) (seven : SevenAt29) : ManyGap 81 15 13781331115849 :=
  improve (k:=12) (by decide) (by decide) (bound15x80 six seven) (range14 six seven 80 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x82 (six : SixAt25) (seven : SevenAt29) : ManyGap 82 15 10604635346602 :=
  improve (k:=12) (by decide) (by decide) (bound15x81 six seven) (range14 six seven 81 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x83 (six : SixAt25) (seven : SevenAt29) : ManyGap 83 15 6704630386801 :=
  improve (k:=12) (by decide) (by decide) (bound15x82 six seven) (range14 six seven 82 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x84 (six : SixAt25) (seven : SevenAt29) : ManyGap 84 15 1933224120175 :=
  improve (k:=12) (by decide) (by decide) (bound15x83 six seven) (range14 six seven 83 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound15x85 (six : SixAt25) (seven : SevenAt29) : ManyGap 85 15 85 :=
  advance (k:=12) (by decide) (bound15x84 six seven) (range14 six seven 84 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range15 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 85, ManyGap n 15 85 :=
  many_up (k:=12) (by decide) (by decide) (bound15x85 six seven)
    (fun j hj => single14 six seven j (by omega))

theorem ready15 (six : SixAt25) (seven : SevenAt29) (hn : 83 ≤ n) :
    ∃ d, ManyGap n 15 d ∧ d ≤ (n-19).choose 13 := by
  by_cases e83 : n = 83
  · subst n
    exact ⟨_,(bound15x83 six seven),by decide +kernel⟩
  by_cases e84 : n = 84
  · subst n
    exact ⟨_,(bound15x84 six seven),by decide +kernel⟩
  have hm : 85 ≤ n := by omega
  exact ⟨_,range15 six seven n hm,
    Nat.le_trans (by decide +kernel : 85 ≤ Nat.choose 66 13)
      (Nat.choose_le_choose 13 (Nat.sub_le_sub_right hm 19))⟩

theorem single15 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 83, Omit n 15 18 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready15 six seven hn
  exact ceiling_of_many (k:=14) (by omega) le_rfl h c

theorem restricted15 (six : SixAt25) (seven : SevenAt29)
    (hn : 83 ≤ n) : MixedResult n 15 := by
  obtain ⟨d,h,c⟩ := ready15 six seven hn
  exact mixed_of_many (k:=14) (by decide) (by omega) le_rfl h c

theorem loss15x78 (six : SixAt25) (seven : SevenAt29) : Margin 78 15 1269706900253 :=
  margin_of_many (k:=14) (by decide) (bound15x78 six seven) (by decide +kernel) (by decide +kernel)

theorem loss15x79 (six : SixAt25) (seven : SevenAt29) : Margin 79 15 9235288017725 :=
  margin_of_many (k:=14) (by decide) (bound15x79 six seven) (by decide +kernel) (by decide +kernel)

theorem loss15x80 (six : SixAt25) (seven : SevenAt29) : Margin 80 15 19285628230772 :=
  margin_of_many (k:=14) (by decide) (bound15x80 six seven) (by decide +kernel) (by decide +kernel)

theorem loss15x81 (six : SixAt25) (seven : SevenAt29) : Margin 81 15 31914215719826 :=
  margin_of_many (k:=14) (by decide) (bound15x81 six seven) (by decide +kernel) (by decide +kernel)

theorem loss15x82 (six : SixAt25) (seven : SevenAt29) : Margin 82 15 47719498978205 :=
  margin_of_many (k:=14) (by decide) (bound15x82 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary15 (six : SixAt25) (seven : SevenAt29)
    (hn : 78 ≤ n) : StarResult n 15 := by
  by_cases e78 : n = 78
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss15x78 six seven)
  by_cases e79 : n = 79
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss15x79 six seven)
  by_cases e80 : n = 80
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss15x80 six seven)
  by_cases e81 : n = 81
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss15x81 six seven)
  by_cases e82 : n = 82
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss15x82 six seven)
  have hm : 83 ≤ n := by omega
  exact stars_of_mixed (k:=14) (restricted15 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary15
#print axioms Erdos1020.Exterior.restricted15
