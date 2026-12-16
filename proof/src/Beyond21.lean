import Beyond20

/-! Explicit numerical deductions at rank 21. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound21x84 : ManyGap 84 21 5461999852410605460 :=
  at_boundary (r:=21) (by decide) (by decide +kernel)

theorem bound21x85 (six : SixAt25) (seven : SevenAt29) : ManyGap 85 21 6706454457527594156 :=
  advance (k:=18) (by decide) (bound21x84) (bound20x84 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x86 (six : SixAt25) (seven : SevenAt29) : ManyGap 86 21 8186500887163430029 :=
  advance (k:=18) (by decide) (bound21x85 six seven) (bound20x85 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x87 (six : SixAt25) (seven : SevenAt29) : ManyGap 87 21 9938060816979674089 :=
  advance (k:=18) (by decide) (bound21x86 six seven) (bound20x86 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x88 (six : SixAt25) (seven : SevenAt29) : ManyGap 88 21 12001027474395238149 :=
  advance (k:=18) (by decide) (bound21x87 six seven) (bound20x87 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x89 (six : SixAt25) (seven : SevenAt29) : ManyGap 89 21 14419405831719954150 :=
  advance (k:=18) (by decide) (bound21x88 six seven) (bound20x88 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x90 (six : SixAt25) (seven : SevenAt29) : ManyGap 90 21 17241382291081463481 :=
  advance (k:=18) (by decide) (bound21x89 six seven) (bound20x89 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x91 (six : SixAt25) (seven : SevenAt29) : ManyGap 91 21 20519303737577324744 :=
  advance (k:=18) (by decide) (bound21x90 six seven) (bound20x90 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x92 (six : SixAt25) (seven : SevenAt29) : ManyGap 92 21 24309543631590494314 :=
  advance (k:=18) (by decide) (bound21x91 six seven) (bound20x91 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x93 (six : SixAt25) (seven : SevenAt29) : ManyGap 93 21 28672227824920356163 :=
  advance (k:=18) (by decide) (bound21x92 six seven) (bound20x92 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x94 (six : SixAt25) (seven : SevenAt29) : ManyGap 94 21 33670786796539785584 :=
  advance (k:=18) (by decide) (bound21x93 six seven) (bound20x93 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x95 (six : SixAt25) (seven : SevenAt29) : ManyGap 95 21 39371293832342826464 :=
  advance (k:=18) (by decide) (bound21x94 six seven) (bound20x94 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x96 (six : SixAt25) (seven : SevenAt29) : ManyGap 96 21 45841540110548053082 :=
  advance (k:=18) (by decide) (bound21x95 six seven) (bound20x95 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x97 (six : SixAt25) (seven : SevenAt29) : ManyGap 97 21 53149823104938655913 :=
  advance (k:=18) (by decide) (bound21x96 six seven) (bound20x96 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x98 (six : SixAt25) (seven : SevenAt29) : ManyGap 98 21 61363442954892735512 :=
  advance (k:=18) (by decide) (bound21x97 six seven) (bound20x97 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x99 (six : SixAt25) (seven : SevenAt29) : ManyGap 99 21 70546842533857231502 :=
  advance (k:=18) (by decide) (bound21x98 six seven) (bound20x98 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x100 (six : SixAt25) (seven : SevenAt29) : ManyGap 100 21 80759314107152707370 :=
  advance (k:=18) (by decide) (bound21x99 six seven) (bound20x99 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x101 (six : SixAt25) (seven : SevenAt29) : ManyGap 101 21 92052180315573411063 :=
  advance (k:=18) (by decide) (bound21x100 six seven) (bound20x100 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x102 (six : SixAt25) (seven : SevenAt29) : ManyGap 102 21 104465339380239781544 :=
  advance (k:=18) (by decide) (bound21x101 six seven) (bound20x101 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x103 (six : SixAt25) (seven : SevenAt29) : ManyGap 103 21 118023129088783935641 :=
  advance (k:=18) (by decide) (bound21x102 six seven) (bound20x102 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x104 (six : SixAt25) (seven : SevenAt29) : ManyGap 104 21 132730647436429997512 :=
  advance (k:=18) (by decide) (bound21x103 six seven) (bound20x103 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 21 148569273860988213710 :=
  advance (k:=18) (by decide) (bound21x104 six seven) (bound20x104 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 21 165491232258609246303 :=
  advance (k:=18) (by decide) (bound21x105 six seven) (bound20x105 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 21 183413008282530878194 :=
  advance (k:=18) (by decide) (bound21x106 six seven) (bound20x106 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x108 (six : SixAt25) (seven : SevenAt29) : ManyGap 108 21 202207400063757718491 :=
  advance (k:=18) (by decide) (bound21x107 six seven) (bound20x107 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 21 221693942767056666262 :=
  advance (k:=18) (by decide) (bound21x108 six seven) (bound20x108 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 21 241641433343709198339 :=
  advance (k:=18) (by decide) (bound21x109 six seven) (bound20x109 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 21 261765690322531930334 :=
  advance (k:=18) (by decide) (bound21x110 six seven) (bound20x110 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 21 281718334885729238319 :=
  advance (k:=18) (by decide) (bound21x111 six seven) (bound20x111 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 21 301073385690098903906 :=
  advance (k:=18) (by decide) (bound21x112 six seven) (bound20x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 21 319311277304002601017 :=
  advance (k:=18) (by decide) (bound21x113 six seven) (bound20x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 21 335799848746658566484 :=
  advance (k:=18) (by decide) (bound21x114 six seven) (bound20x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 21 349813714008602472855 :=
  advance (k:=18) (by decide) (bound21x115 six seven) (bound20x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 21 360793784236849249034 :=
  advance (k:=18) (by decide) (bound21x116 six seven) (bound20x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 21 368063669378436957311 :=
  advance (k:=18) (by decide) (bound21x117 six seven) (bound20x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 21 370806908162309011284 :=
  advance (k:=18) (by decide) (bound21x118 six seven) (bound20x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 21 368040126137301513419 :=
  advance (k:=18) (by decide) (bound21x119 six seven) (bound20x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 21 358581454242025282670 :=
  advance (k:=18) (by decide) (bound21x120 six seven) (bound20x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 21 341013440646736423593 :=
  improve (k:=18) (by decide) (by decide) (bound21x121 six seven) (bound20x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 21 316661609099220518927 :=
  improve (k:=18) (by decide) (by decide) (bound21x122 six seven) (bound20x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 21 286944910448324673551 :=
  improve (k:=18) (by decide) (by decide) (bound21x123 six seven) (range20 six seven 123 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 21 250760787700798587879 :=
  improve (k:=18) (by decide) (by decide) (bound21x124 six seven) (range20 six seven 124 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 21 206796007151935976101 :=
  improve (k:=18) (by decide) (by decide) (bound21x125 six seven) (range20 six seven 125 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 21 153489370472042533223 :=
  improve (k:=18) (by decide) (by decide) (bound21x126 six seven) (range20 six seven 126 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 21 88988340089371467315 :=
  improve (k:=18) (by decide) (by decide) (bound21x127 six seven) (range20 six seven 127 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 21 11098666075471350607 :=
  improve (k:=18) (by decide) (by decide) (bound21x128 six seven) (range20 six seven 128 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound21x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 21 130 :=
  advance (k:=18) (by decide) (bound21x129 six seven) (range20 six seven 129 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range21 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 130, ManyGap n 21 130 :=
  many_up (k:=18) (by decide) (by decide) (bound21x130 six seven)
    (fun j hj => single20 six seven j (by omega))

theorem ready21 (six : SixAt25) (seven : SevenAt29) (hn : 127 ≤ n) :
    ∃ d, ManyGap n 21 d ∧ d ≤ (n-25).choose 19 := by
  by_cases e127 : n = 127
  · subst n
    exact ⟨_,(bound21x127 six seven),by decide +kernel⟩
  by_cases e128 : n = 128
  · subst n
    exact ⟨_,(bound21x128 six seven),by decide +kernel⟩
  by_cases e129 : n = 129
  · subst n
    exact ⟨_,(bound21x129 six seven),by decide +kernel⟩
  have hm : 130 ≤ n := by omega
  exact ⟨_,range21 six seven n hm,
    Nat.le_trans (by decide +kernel : 130 ≤ Nat.choose 105 19)
      (Nat.choose_le_choose 19 (Nat.sub_le_sub_right hm 25))⟩

theorem single21 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 127, Omit n 21 24 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready21 six seven hn
  exact ceiling_of_many (k:=20) (by omega) le_rfl h c

theorem restricted21 (six : SixAt25) (seven : SevenAt29)
    (hn : 127 ≤ n) : MixedResult n 21 := by
  obtain ⟨d,h,c⟩ := ready21 six seven hn
  exact mixed_of_many (k:=20) (by decide) (by omega) le_rfl h c

theorem loss21x122 (six : SixAt25) (seven : SevenAt29) : Margin 122 21 70978889091817595343 :=
  margin_of_many (k:=20) (by decide) (bound21x122 six seven) (by decide +kernel) (by decide +kernel)

theorem loss21x123 (six : SixAt25) (seven : SevenAt29) : Margin 123 21 198748662238584347929 :=
  margin_of_many (k:=20) (by decide) (bound21x123 six seven) (by decide +kernel) (by decide +kernel)

theorem loss21x124 (six : SixAt25) (seven : SevenAt29) : Margin 124 21 356235134036246946013 :=
  margin_of_many (k:=20) (by decide) (bound21x124 six seven) (by decide +kernel) (by decide +kernel)

theorem loss21x125 (six : SixAt25) (seven : SevenAt29) : Margin 125 21 549905728581435629891 :=
  margin_of_many (k:=20) (by decide) (bound21x125 six seven) (by decide +kernel) (by decide +kernel)

theorem loss21x126 (six : SixAt25) (seven : SevenAt29) : Margin 126 21 787541103675486925669 :=
  margin_of_many (k:=20) (by decide) (bound21x126 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary21 (six : SixAt25) (seven : SevenAt29)
    (hn : 122 ≤ n) : StarResult n 21 := by
  by_cases e122 : n = 122
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss21x122 six seven)
  by_cases e123 : n = 123
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss21x123 six seven)
  by_cases e124 : n = 124
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss21x124 six seven)
  by_cases e125 : n = 125
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss21x125 six seven)
  by_cases e126 : n = 126
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss21x126 six seven)
  have hm : 127 ≤ n := by omega
  exact stars_of_mixed (k:=20) (restricted21 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary21
#print axioms Erdos1020.Exterior.restricted21
