import Beyond16
import BlockCost17

/-! Explicit numerical deductions at rank 17. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound17x68 : ManyGap 68 17 747115682224884 :=
  at_boundary (r:=17) (by decide) (by decide +kernel)

theorem bound17x69 (six : SixAt25) (seven : SevenAt29) : ManyGap 69 17 781937555863837 := by
  intro F g _
  have small : Claim 65 16 450345758144436 :=
    loose_bound (k:=15) (by decide) (bound16x65 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At69.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound17x70 (six : SixAt25) (seven : SevenAt29) : ManyGap 70 17 911871411223608 :=
  advance (k:=14) (by decide) (bound17x69 six seven) (bound16x69 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x71 (six : SixAt25) (seven : SevenAt29) : ManyGap 71 17 1058208425393406 :=
  advance (k:=14) (by decide) (bound17x70 six seven) (bound16x70 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x72 (six : SixAt25) (seven : SevenAt29) : ManyGap 72 17 1221959233000100 :=
  advance (k:=14) (by decide) (bound17x71 six seven) (bound16x71 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x73 (six : SixAt25) (seven : SevenAt29) : ManyGap 73 17 1403950707184927 :=
  advance (k:=14) (by decide) (bound17x72 six seven) (bound16x72 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x74 (six : SixAt25) (seven : SevenAt29) : ManyGap 74 17 1604746414283416 :=
  advance (k:=14) (by decide) (bound17x73 six seven) (bound16x73 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x75 (six : SixAt25) (seven : SevenAt29) : ManyGap 75 17 1824571575165737 :=
  advance (k:=14) (by decide) (bound17x74 six seven) (bound16x74 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x76 (six : SixAt25) (seven : SevenAt29) : ManyGap 76 17 2063227379252821 :=
  advance (k:=14) (by decide) (bound17x75 six seven) (bound16x75 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x77 (six : SixAt25) (seven : SevenAt29) : ManyGap 77 17 2319986015092360 :=
  advance (k:=14) (by decide) (bound17x76 six seven) (bound16x76 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x78 (six : SixAt25) (seven : SevenAt29) : ManyGap 78 17 2593462597817847 :=
  advance (k:=14) (by decide) (bound17x77 six seven) (bound16x77 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x79 (six : SixAt25) (seven : SevenAt29) : ManyGap 79 17 2881459515794356 :=
  advance (k:=14) (by decide) (bound17x78 six seven) (bound16x78 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x80 (six : SixAt25) (seven : SevenAt29) : ManyGap 80 17 3180777963646212 :=
  advance (k:=14) (by decide) (bound17x79 six seven) (bound16x79 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x81 (six : SixAt25) (seven : SevenAt29) : ManyGap 81 17 3487315227340803 :=
  advance (k:=14) (by decide) (bound17x80 six seven) (bound16x80 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x82 (six : SixAt25) (seven : SevenAt29) : ManyGap 82 17 3795960137806042 :=
  advance (k:=14) (by decide) (bound17x81 six seven) (bound16x81 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x83 (six : SixAt25) (seven : SevenAt29) : ManyGap 83 17 4100370458056455 :=
  advance (k:=14) (by decide) (bound17x82 six seven) (bound16x82 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x84 (six : SixAt25) (seven : SevenAt29) : ManyGap 84 17 4392706485951213 :=
  advance (k:=14) (by decide) (bound17x83 six seven) (bound16x83 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x85 (six : SixAt25) (seven : SevenAt29) : ManyGap 85 17 4663313273485183 :=
  advance (k:=14) (by decide) (bound17x84 six seven) (bound16x84 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x86 (six : SixAt25) (seven : SevenAt29) : ManyGap 86 17 4900342713662535 :=
  advance (k:=14) (by decide) (bound17x85 six seven) (bound16x85 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x87 (six : SixAt25) (seven : SevenAt29) : ManyGap 87 17 5093190171136596 :=
  advance (k:=14) (by decide) (bound17x86 six seven) (bound16x86 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x88 (six : SixAt25) (seven : SevenAt29) : ManyGap 88 17 5231266291162502 :=
  advance (k:=14) (by decide) (bound17x87 six seven) (bound16x87 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x89 (six : SixAt25) (seven : SevenAt29) : ManyGap 89 17 5301682080188637 :=
  advance (k:=14) (by decide) (bound17x88 six seven) (bound16x88 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x90 (six : SixAt25) (seven : SevenAt29) : ManyGap 90 17 5288799404173705 :=
  advance (k:=14) (by decide) (bound17x89 six seven) (bound16x89 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x91 (six : SixAt25) (seven : SevenAt29) : ManyGap 91 17 5173703032475554 :=
  advance (k:=14) (by decide) (bound17x90 six seven) (bound16x90 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x92 (six : SixAt25) (seven : SevenAt29) : ManyGap 92 17 4933582118951320 :=
  improve (k:=14) (by decide) (by decide) (bound17x91 six seven) (bound16x91 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x93 (six : SixAt25) (seven : SevenAt29) : ManyGap 93 17 4576653068834252 :=
  improve (k:=14) (by decide) (by decide) (bound17x92 six seven) (bound16x92 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x94 (six : SixAt25) (seven : SevenAt29) : ManyGap 94 17 4136013815792584 :=
  improve (k:=14) (by decide) (by decide) (bound17x93 six seven) (range16 six seven 93 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x95 (six : SixAt25) (seven : SevenAt29) : ManyGap 95 17 3593740528141284 :=
  improve (k:=14) (by decide) (by decide) (bound17x94 six seven) (range16 six seven 94 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x96 (six : SixAt25) (seven : SevenAt29) : ManyGap 96 17 2928425350706192 :=
  improve (k:=14) (by decide) (by decide) (bound17x95 six seven) (range16 six seven 95 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x97 (six : SixAt25) (seven : SevenAt29) : ManyGap 97 17 2114565719012284 :=
  improve (k:=14) (by decide) (by decide) (bound17x96 six seven) (range16 six seven 96 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x98 (six : SixAt25) (seven : SevenAt29) : ManyGap 98 17 1121857921341176 :=
  improve (k:=14) (by decide) (by decide) (bound17x97 six seven) (range16 six seven 97 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x99 (six : SixAt25) (seven : SevenAt29) : ManyGap 99 17 1279801 :=
  improve (k:=14) (by decide) (by decide) (bound17x98 six seven) (range16 six seven 98 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound17x100 (six : SixAt25) (seven : SevenAt29) : ManyGap 100 17 100 :=
  advance (k:=14) (by decide) (bound17x99 six seven) (range16 six seven 99 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range17 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 100, ManyGap n 17 100 :=
  many_up (k:=14) (by decide) (by decide) (bound17x100 six seven)
    (fun j hj => single16 six seven j (by omega))

theorem ready17 (six : SixAt25) (seven : SevenAt29) (hn : 97 ≤ n) :
    ∃ d, ManyGap n 17 d ∧ d ≤ (n-21).choose 15 := by
  by_cases e97 : n = 97
  · subst n
    exact ⟨_,(bound17x97 six seven),by decide +kernel⟩
  by_cases e98 : n = 98
  · subst n
    exact ⟨_,(bound17x98 six seven),by decide +kernel⟩
  by_cases e99 : n = 99
  · subst n
    exact ⟨_,(bound17x99 six seven),by decide +kernel⟩
  have hm : 100 ≤ n := by omega
  exact ⟨_,range17 six seven n hm,
    Nat.le_trans (by decide +kernel : 100 ≤ Nat.choose 79 15)
      (Nat.choose_le_choose 15 (Nat.sub_le_sub_right hm 21))⟩

theorem single17 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 97, Omit n 17 20 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready17 six seven hn
  exact ceiling_of_many (k:=16) (by omega) le_rfl h c

theorem restricted17 (six : SixAt25) (seven : SevenAt29)
    (hn : 97 ≤ n) : MixedResult n 17 := by
  obtain ⟨d,h,c⟩ := ready17 six seven hn
  exact mixed_of_many (k:=16) (by decide) (by omega) le_rfl h c

theorem loss17x92 (six : SixAt25) (seven : SevenAt29) : Margin 92 17 97457352583812 :=
  margin_of_many (k:=16) (by decide) (bound17x92 six seven) (by decide +kernel) (by decide +kernel)

theorem loss17x93 (six : SixAt25) (seven : SevenAt29) : Margin 93 17 1850560035949864 :=
  margin_of_many (k:=16) (by decide) (bound17x93 six seven) (by decide +kernel) (by decide +kernel)

theorem loss17x94 (six : SixAt25) (seven : SevenAt29) : Margin 94 17 4044301972357676 :=
  margin_of_many (k:=16) (by decide) (bound17x94 six seven) (by decide +kernel) (by decide +kernel)

theorem loss17x95 (six : SixAt25) (seven : SevenAt29) : Margin 95 17 6780317196416880 :=
  margin_of_many (k:=16) (by decide) (bound17x95 six seven) (by decide +kernel) (by decide +kernel)

theorem loss17x96 (six : SixAt25) (seven : SevenAt29) : Margin 96 17 10181647597911268 :=
  margin_of_many (k:=16) (by decide) (bound17x96 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary17 (six : SixAt25) (seven : SevenAt29)
    (hn : 92 ≤ n) : StarResult n 17 := by
  by_cases e92 : n = 92
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss17x92 six seven)
  by_cases e93 : n = 93
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss17x93 six seven)
  by_cases e94 : n = 94
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss17x94 six seven)
  by_cases e95 : n = 95
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss17x95 six seven)
  by_cases e96 : n = 96
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss17x96 six seven)
  have hm : 97 ≤ n := by omega
  exact stars_of_mixed (k:=16) (restricted17 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary17
#print axioms Erdos1020.Exterior.restricted17
