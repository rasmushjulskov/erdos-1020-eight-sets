import Beyond22

/-! Explicit numerical deductions at rank 23. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound23x92 : ManyGap 92 23 470398626784995454170 :=
  at_boundary (r:=23) (by decide) (by decide +kernel)

theorem bound23x93 (six : SixAt25) (seven : SevenAt29) : ManyGap 93 23 585132960085614104354 :=
  advance (k:=20) (by decide) (bound23x92) (bound22x92 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x94 (six : SixAt25) (seven : SevenAt29) : ManyGap 94 23 724123552794933733052 :=
  advance (k:=20) (by decide) (bound23x93 six seven) (bound22x93 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x95 (six : SixAt25) (seven : SevenAt29) : ManyGap 95 23 891712491410915898813 :=
  advance (k:=20) (by decide) (bound23x94 six seven) (bound22x94 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x96 (six : SixAt25) (seven : SevenAt29) : ManyGap 96 23 1092870346436502646986 :=
  advance (k:=20) (by decide) (bound23x95 six seven) (bound22x95 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x97 (six : SixAt25) (seven : SevenAt29) : ManyGap 97 23 1333259790715020019247 :=
  advance (k:=20) (by decide) (bound23x96 six seven) (bound22x96 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x98 (six : SixAt25) (seven : SevenAt29) : ManyGap 98 23 1619300183103565564686 :=
  advance (k:=20) (by decide) (bound23x97 six seven) (bound22x97 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x99 (six : SixAt25) (seven : SevenAt29) : ManyGap 99 23 1958231693741513850018 :=
  advance (k:=20) (by decide) (bound23x98 six seven) (bound22x98 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x100 (six : SixAt25) (seven : SevenAt29) : ManyGap 100 23 2358177200366726726322 :=
  advance (k:=20) (by decide) (bound23x99 six seven) (bound22x99 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x101 (six : SixAt25) (seven : SevenAt29) : ManyGap 101 23 2828199761170167744960 :=
  advance (k:=20) (by decide) (bound23x100 six seven) (bound22x100 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x102 (six : SixAt25) (seven : SevenAt29) : ManyGap 102 23 3378352952970485929984 :=
  advance (k:=20) (by decide) (bound23x101 six seven) (bound22x101 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x103 (six : SixAt25) (seven : SevenAt29) : ManyGap 103 23 4019720735602233706835 :=
  advance (k:=20) (by decide) (bound23x102 six seven) (bound22x102 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x104 (six : SixAt25) (seven : SevenAt29) : ManyGap 104 23 4764442742608094406930 :=
  advance (k:=20) (by decide) (bound23x103 six seven) (bound22x103 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 23 5625720064653001676066 :=
  advance (k:=20) (by decide) (bound23x104 six seven) (bound22x104 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 23 6617796863388690422954 :=
  advance (k:=20) (by decide) (bound23x105 six seven) (bound22x105 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 23 7755912129415208336372 :=
  advance (k:=20) (by decide) (bound23x106 six seven) (bound22x106 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x108 (six : SixAt25) (seven : SevenAt29) : ManyGap 108 23 9056214668180333134873 :=
  advance (k:=20) (by decide) (bound23x107 six seven) (bound22x107 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 23 10535632924548212889168 :=
  advance (k:=20) (by decide) (bound23x108 six seven) (bound22x108 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 23 12211689496573799860904 :=
  advance (k:=20) (by decide) (bound23x109 six seven) (bound22x109 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 23 14102248090841496801857 :=
  advance (k:=20) (by decide) (bound23x110 six seven) (bound22x110 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 23 16225192207320631556114 :=
  advance (k:=20) (by decide) (bound23x111 six seven) (bound22x111 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 23 18598029403025103751315 :=
  advance (k:=20) (by decide) (bound23x112 six seven) (bound22x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 23 21237405203073872351235 :=
  advance (k:=20) (by decide) (bound23x113 six seven) (bound22x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 23 24158507589033161953486 :=
  advance (k:=20) (by decide) (bound23x114 six seven) (bound22x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 23 27374339289401230863069 :=
  advance (k:=20) (by decide) (bound23x115 six seven) (bound22x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 23 30894830732736795404956 :=
  advance (k:=20) (by decide) (bound23x116 six seven) (bound22x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 23 34725803331462955278728 :=
  advance (k:=20) (by decide) (bound23x117 six seven) (bound22x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 23 38868031062316772184959 :=
  advance (k:=20) (by decide) (bound23x118 six seven) (bound22x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 23 43316103010767934418476 :=
  advance (k:=20) (by decide) (bound23x119 six seven) (bound22x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 23 48057047820894717489495 :=
  advance (k:=20) (by decide) (bound23x120 six seven) (bound22x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 23 53068673930879858288377 :=
  advance (k:=20) (by decide) (bound23x121 six seven) (bound22x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 23 58317571242678109318180 :=
  advance (k:=20) (by decide) (bound23x122 six seven) (bound22x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 23 63756710295735330901681 :=
  advance (k:=20) (by decide) (bound23x123 six seven) (bound22x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 23 69325585921674887583069 :=
  advance (k:=20) (by decide) (bound23x124 six seven) (bound22x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 23 74950218743316751337380 :=
  advance (k:=20) (by decide) (bound23x125 six seven) (bound22x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 23 80540356107714984328656 :=
  advance (k:=20) (by decide) (bound23x126 six seven) (bound22x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 23 85986132412922302013827 :=
  advance (k:=20) (by decide) (bound23x127 six seven) (bound22x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 23 91154092118962422252321 :=
  advance (k:=20) (by decide) (bound23x128 six seven) (bound22x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 23 95882462778223917923330 :=
  advance (k:=20) (by decide) (bound23x129 six seven) (bound22x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 23 99975547049630324401116 :=
  advance (k:=20) (by decide) (bound23x130 six seven) (bound22x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 23 103279855562709599152342 :=
  advance (k:=20) (by decide) (bound23x131 six seven) (bound22x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 23 105623625955489879906938 :=
  advance (k:=20) (by decide) (bound23x132 six seven) (bound22x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 23 106800067728001686843964 :=
  advance (k:=20) (by decide) (bound23x133 six seven) (bound22x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 23 106560692117784733801970 :=
  advance (k:=20) (by decide) (bound23x134 six seven) (bound22x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 23 104607459947372448124296 :=
  advance (k:=20) (by decide) (bound23x135 six seven) (bound22x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 23 100583553242513796806372 :=
  improve (k:=20) (by decide) (by decide) (bound23x136 six seven) (bound22x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 23 94258165665187647257863 :=
  improve (k:=20) (by decide) (by decide) (bound23x137 six seven) (bound22x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 23 86568190658302249510711 :=
  improve (k:=20) (by decide) (by decide) (bound23x138 six seven) (bound22x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 23 77236986055616937940009 :=
  improve (k:=20) (by decide) (by decide) (bound23x139 six seven) (range22 six seven 139 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 23 65935346310467282860507 :=
  improve (k:=20) (by decide) (by decide) (bound23x140 six seven) (range22 six seven 140 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 23 52272169902152028212125 :=
  improve (k:=20) (by decide) (by decide) (bound23x141 six seven) (range22 six seven 141 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 23 35783583557549359793833 :=
  improve (k:=20) (by decide) (by decide) (bound23x142 six seven) (range22 six seven 142 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 23 15920286545085320489416 :=
  improve (k:=20) (by decide) (by decide) (bound23x143 six seven) (range22 six seven 143 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound23x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 23 145 :=
  advance (k:=20) (by decide) (bound23x144 six seven) (range22 six seven 144 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range23 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 145, ManyGap n 23 145 :=
  many_up (k:=20) (by decide) (by decide) (bound23x145 six seven)
    (fun j hj => single22 six seven j (by omega))

theorem ready23 (six : SixAt25) (seven : SevenAt29) (hn : 142 ≤ n) :
    ∃ d, ManyGap n 23 d ∧ d ≤ (n-27).choose 21 := by
  by_cases e142 : n = 142
  · subst n
    exact ⟨_,(bound23x142 six seven),by decide +kernel⟩
  by_cases e143 : n = 143
  · subst n
    exact ⟨_,(bound23x143 six seven),by decide +kernel⟩
  by_cases e144 : n = 144
  · subst n
    exact ⟨_,(bound23x144 six seven),by decide +kernel⟩
  have hm : 145 ≤ n := by omega
  exact ⟨_,range23 six seven n hm,
    Nat.le_trans (by decide +kernel : 145 ≤ Nat.choose 118 21)
      (Nat.choose_le_choose 21 (Nat.sub_le_sub_right hm 27))⟩

theorem single23 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 142, Omit n 23 26 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready23 six seven hn
  exact ceiling_of_many (k:=22) (by omega) le_rfl h c

theorem restricted23 (six : SixAt25) (seven : SevenAt29)
    (hn : 142 ≤ n) : MixedResult n 23 := by
  obtain ⟨d,h,c⟩ := ready23 six seven hn
  exact mixed_of_many (k:=22) (by decide) (by omega) le_rfl h c

theorem loss23x137 (six : SixAt25) (seven : SevenAt29) : Margin 137 23 13260254403533263061278 :=
  margin_of_many (k:=22) (by decide) (bound23x137 six seven) (by decide +kernel) (by decide +kernel)

theorem loss23x138 (six : SixAt25) (seven : SevenAt29) : Margin 138 23 47204891555138498813267 :=
  margin_of_many (k:=22) (by decide) (bound23x138 six seven) (by decide +kernel) (by decide +kernel)

theorem loss23x139 (six : SixAt25) (seven : SevenAt29) : Margin 139 23 88839503713629137121689 :=
  margin_of_many (k:=22) (by decide) (bound23x139 six seven) (by decide +kernel) (by decide +kernel)

theorem loss23x140 (six : SixAt25) (seven : SevenAt29) : Margin 140 23 139805320474805087000951 :=
  margin_of_many (k:=22) (by decide) (bound23x140 six seven) (by decide +kernel) (by decide +kernel)

theorem loss23x141 (six : SixAt25) (seven : SevenAt29) : Margin 141 23 202072776981130691959853 :=
  margin_of_many (k:=22) (by decide) (bound23x141 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary23 (six : SixAt25) (seven : SevenAt29)
    (hn : 137 ≤ n) : StarResult n 23 := by
  by_cases e137 : n = 137
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss23x137 six seven)
  by_cases e138 : n = 138
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss23x138 six seven)
  by_cases e139 : n = 139
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss23x139 six seven)
  by_cases e140 : n = 140
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss23x140 six seven)
  by_cases e141 : n = 141
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss23x141 six seven)
  have hm : 142 ≤ n := by omega
  exact stars_of_mixed (k:=22) (restricted23 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary23
#print axioms Erdos1020.Exterior.restricted23
