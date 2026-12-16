import Beyond13
import BlockCost14

/-! Explicit numerical deductions at rank 14. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound14x56 : ManyGap 56 14 963626813842 :=
  at_boundary (r:=14) (by decide) (by decide +kernel)

theorem bound14x57 (six : SixAt25) (seven : SevenAt29) : ManyGap 57 14 680426350555 := by
  intro F g _
  have small : Claim 53 13 544920990052 :=
    loose_bound (k:=12) (by decide) (bound13x53 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At57.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound14x58 (six : SixAt25) (seven : SevenAt29) : ManyGap 58 14 764109651819 :=
  advance (k:=11) (by decide) (bound14x57 six seven) (bound13x57 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x59 (six : SixAt25) (seven : SevenAt29) : ManyGap 59 14 852123798348 :=
  advance (k:=11) (by decide) (bound14x58 six seven) (bound13x58 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x60 (six : SixAt25) (seven : SevenAt29) : ManyGap 60 14 943165139266 :=
  advance (k:=11) (by decide) (bound14x59 six seven) (bound13x59 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x61 (six : SixAt25) (seven : SevenAt29) : ManyGap 61 14 1035583034145 :=
  advance (k:=11) (by decide) (bound14x60 six seven) (bound13x60 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x62 (six : SixAt25) (seven : SevenAt29) : ManyGap 62 14 1127300151786 :=
  advance (k:=11) (by decide) (bound14x61 six seven) (bound13x61 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x63 (six : SixAt25) (seven : SevenAt29) : ManyGap 63 14 1215717205283 :=
  advance (k:=11) (by decide) (bound14x62 six seven) (bound13x62 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x64 (six : SixAt25) (seven : SevenAt29) : ManyGap 64 14 1297599590385 :=
  advance (k:=11) (by decide) (bound14x63 six seven) (bound13x63 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x65 (six : SixAt25) (seven : SevenAt29) : ManyGap 65 14 1368943059902 :=
  advance (k:=11) (by decide) (bound14x64 six seven) (bound13x64 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x66 (six : SixAt25) (seven : SevenAt29) : ManyGap 66 14 1426103381361 :=
  advance (k:=11) (by decide) (bound14x65 six seven) (bound13x65 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x67 (six : SixAt25) (seven : SevenAt29) : ManyGap 67 14 1465465408667 :=
  advance (k:=11) (by decide) (bound14x66 six seven) (bound13x66 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x68 (six : SixAt25) (seven : SevenAt29) : ManyGap 68 14 1482605773057 :=
  advance (k:=11) (by decide) (bound14x67 six seven) (bound13x67 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x69 (six : SixAt25) (seven : SevenAt29) : ManyGap 69 14 1472136258137 :=
  advance (k:=11) (by decide) (bound14x68 six seven) (bound13x68 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x70 (six : SixAt25) (seven : SevenAt29) : ManyGap 70 14 1427521261141 :=
  advance (k:=11) (by decide) (bound14x69 six seven) (bound13x69 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x71 (six : SixAt25) (seven : SevenAt29) : ManyGap 71 14 1340865752619 :=
  improve (k:=11) (by decide) (by decide) (bound14x70 six seven) (bound13x70 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x72 (six : SixAt25) (seven : SevenAt29) : ManyGap 72 14 1225643800390 :=
  improve (k:=11) (by decide) (by decide) (bound14x71 six seven) (bound13x71 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x73 (six : SixAt25) (seven : SevenAt29) : ManyGap 73 14 1082059521441 :=
  improve (k:=11) (by decide) (by decide) (bound14x72 six seven) (range13 six seven 72 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x74 (six : SixAt25) (seven : SevenAt29) : ManyGap 74 14 903908656802 :=
  improve (k:=11) (by decide) (by decide) (bound14x73 six seven) (range13 six seven 73 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x75 (six : SixAt25) (seven : SevenAt29) : ManyGap 75 14 683792338633 :=
  improve (k:=11) (by decide) (by decide) (bound14x74 six seven) (range13 six seven 74 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x76 (six : SixAt25) (seven : SevenAt29) : ManyGap 76 14 412917032184 :=
  improve (k:=11) (by decide) (by decide) (bound14x75 six seven) (range13 six seven 75 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x77 (six : SixAt25) (seven : SevenAt29) : ManyGap 77 14 80865780905 :=
  improve (k:=11) (by decide) (by decide) (bound14x76 six seven) (range13 six seven 76 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound14x78 (six : SixAt25) (seven : SevenAt29) : ManyGap 78 14 78 :=
  advance (k:=11) (by decide) (bound14x77 six seven) (range13 six seven 77 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range14 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 78, ManyGap n 14 78 :=
  many_up (k:=11) (by decide) (by decide) (bound14x78 six seven)
    (fun j hj => single13 six seven j (by omega))

theorem ready14 (six : SixAt25) (seven : SevenAt29) (hn : 75 ≤ n) :
    ∃ d, ManyGap n 14 d ∧ d ≤ (n-18).choose 12 := by
  by_cases e75 : n = 75
  · subst n
    exact ⟨_,(bound14x75 six seven),by decide +kernel⟩
  by_cases e76 : n = 76
  · subst n
    exact ⟨_,(bound14x76 six seven),by decide +kernel⟩
  by_cases e77 : n = 77
  · subst n
    exact ⟨_,(bound14x77 six seven),by decide +kernel⟩
  have hm : 78 ≤ n := by omega
  exact ⟨_,range14 six seven n hm,
    Nat.le_trans (by decide +kernel : 78 ≤ Nat.choose 60 12)
      (Nat.choose_le_choose 12 (Nat.sub_le_sub_right hm 18))⟩

theorem single14 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 75, Omit n 14 17 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready14 six seven hn
  exact ceiling_of_many (k:=13) (by omega) le_rfl h c

theorem restricted14 (six : SixAt25) (seven : SevenAt29)
    (hn : 75 ≤ n) : MixedResult n 14 := by
  obtain ⟨d,h,c⟩ := ready14 six seven hn
  exact mixed_of_many (k:=13) (by decide) (by omega) le_rfl h c

theorem loss14x71 (six : SixAt25) (seven : SevenAt29) : Margin 71 14 34093485271 :=
  margin_of_many (k:=13) (by decide) (bound14x71 six seven) (by decide +kernel) (by decide +kernel)

theorem loss14x72 (six : SixAt25) (seven : SevenAt29) : Margin 72 14 568546079330 :=
  margin_of_many (k:=13) (by decide) (bound14x72 six seven) (by decide +kernel) (by decide +kernel)

theorem loss14x73 (six : SixAt25) (seven : SevenAt29) : Margin 73 14 1246582952409 :=
  margin_of_many (k:=13) (by decide) (bound14x73 six seven) (by decide +kernel) (by decide +kernel)

theorem loss14x74 (six : SixAt25) (seven : SevenAt29) : Margin 74 14 2102770690198 :=
  margin_of_many (k:=13) (by decide) (bound14x74 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary14 (six : SixAt25) (seven : SevenAt29)
    (hn : 71 ≤ n) : StarResult n 14 := by
  by_cases e71 : n = 71
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss14x71 six seven)
  by_cases e72 : n = 72
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss14x72 six seven)
  by_cases e73 : n = 73
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss14x73 six seven)
  by_cases e74 : n = 74
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss14x74 six seven)
  have hm : 75 ≤ n := by omega
  exact stars_of_mixed (k:=13) (restricted14 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary14
#print axioms Erdos1020.Exterior.restricted14
