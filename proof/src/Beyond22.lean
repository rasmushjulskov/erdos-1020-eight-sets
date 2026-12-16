import Beyond21

/-! Explicit numerical deductions at rank 22. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound22x88 : ManyGap 88 22 50663692481693333595 :=
  at_boundary (r:=22) (by decide) (by decide +kernel)

theorem bound22x89 (six : SixAt25) (seven : SevenAt29) : ManyGap 89 22 62656739710482533094 :=
  advance (k:=19) (by decide) (bound22x88) (bound21x88 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x90 (six : SixAt25) (seven : SevenAt29) : ManyGap 90 22 77064836950258320279 :=
  advance (k:=19) (by decide) (bound22x89 six seven) (bound21x89 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x91 (six : SixAt25) (seven : SevenAt29) : ManyGap 91 22 94290295985632124880 :=
  advance (k:=19) (by decide) (bound22x90 six seven) (bound21x90 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x92 (six : SixAt25) (seven : SevenAt29) : ManyGap 92 22 114787316038360205624 :=
  advance (k:=19) (by decide) (bound22x91 six seven) (bound21x91 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x93 (six : SixAt25) (seven : SevenAt29) : ManyGap 93 22 139065859131910428138 :=
  advance (k:=19) (by decide) (bound22x92 six seven) (bound21x92 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x94 (six : SixAt25) (seven : SevenAt29) : ManyGap 94 22 167695205576613237001 :=
  advance (k:=19) (by decide) (bound22x93 six seven) (bound21x93 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x95 (six : SixAt25) (seven : SevenAt29) : ManyGap 95 22 201307003366435366713 :=
  advance (k:=19) (by decide) (bound22x94 six seven) (bound21x94 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x96 (six : SixAt25) (seven : SevenAt29) : ManyGap 96 22 240597581626083646673 :=
  advance (k:=19) (by decide) (bound22x95 six seven) (bound21x95 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x97 (six : SixAt25) (seven : SevenAt29) : ManyGap 97 22 286329245308806366355 :=
  advance (k:=19) (by decide) (bound22x96 six seven) (bound21x96 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x98 (six : SixAt25) (seven : SevenAt29) : ManyGap 98 22 339330239986034439648 :=
  advance (k:=19) (by decide) (bound22x97 six seven) (bound21x97 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x99 (six : SixAt25) (seven : SevenAt29) : ManyGap 99 22 400493064401009613240 :=
  advance (k:=19) (by decide) (bound22x98 six seven) (bound21x98 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x100 (six : SixAt25) (seven : SevenAt29) : ManyGap 100 22 470770737119155317494 :=
  advance (k:=19) (by decide) (bound22x99 six seven) (bound21x99 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x101 (six : SixAt25) (seven : SevenAt29) : ManyGap 101 22 551170537931744011128 :=
  advance (k:=19) (by decide) (bound22x100 six seven) (bound21x100 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x102 (six : SixAt25) (seven : SevenAt29) : ManyGap 102 22 642744642057737616691 :=
  advance (k:=19) (by decide) (bound22x101 six seven) (bound21x101 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x103 (six : SixAt25) (seven : SevenAt29) : ManyGap 103 22 746576942621430345435 :=
  advance (k:=19) (by decide) (bound22x102 six seven) (bound21x102 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x104 (six : SixAt25) (seven : SevenAt29) : ManyGap 104 22 863765296477023967276 :=
  advance (k:=19) (by decide) (bound22x103 six seven) (bound21x103 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 22 995399548400995758828 :=
  advance (k:=19) (by decide) (bound22x104 six seven) (bound21x104 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 22 1142534411204283131318 :=
  advance (k:=19) (by decide) (bound22x105 six seven) (bound21x105 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 22 1306156095000590857621 :=
  advance (k:=19) (by decide) (bound22x106 six seven) (bound21x106 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x108 (six : SixAt25) (seven : SevenAt29) : ManyGap 108 22 1487141361065647333415 :=
  advance (k:=19) (by decide) (bound22x107 six seven) (bound21x107 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 22 1686207418940828953256 :=
  advance (k:=19) (by decide) (bound22x108 six seven) (bound21x108 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 22 1903850783371515021123 :=
  advance (k:=19) (by decide) (bound22x109 six seven) (bound21x109 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 22 2140286883919323432822 :=
  advance (k:=19) (by decide) (bound22x110 six seven) (bound21x110 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 22 2395385295940561660406 :=
  advance (k:=19) (by decide) (bound22x111 six seven) (bound21x111 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 22 2668591178586151767875 :=
  advance (k:=19) (by decide) (bound22x112 six seven) (bound21x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 22 2958830216736811901056 :=
  advance (k:=19) (by decide) (bound22x113 six seven) (bound21x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 22 3264393878685029979113 :=
  advance (k:=19) (by decide) (bound22x114 six seven) (bound21x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 22 3582801237008310134377 :=
  advance (k:=19) (by decide) (bound22x115 six seven) (bound21x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 22 3910674882822283877482 :=
  advance (k:=19) (by decide) (bound22x116 six seven) (bound21x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 22 4243870083144569639691 :=
  advance (k:=19) (by decide) (bound22x117 six seven) (bound21x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 22 4577312884656478453802 :=
  advance (k:=19) (by decide) (bound22x118 six seven) (bound21x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 22 4904806614198627434504 :=
  advance (k:=19) (by decide) (bound22x119 six seven) (bound21x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 22 5218801092677145192949 :=
  advance (k:=19) (by decide) (bound22x120 six seven) (bound21x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 22 5510117942149039178844 :=
  advance (k:=19) (by decide) (bound22x121 six seven) (bound21x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 22 5767624288178141029317 :=
  advance (k:=19) (by decide) (bound22x122 six seven) (bound21x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 22 5980867955678110700324 :=
  advance (k:=19) (by decide) (bound22x123 six seven) (bound21x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 22 6140043092979668621167 :=
  advance (k:=19) (by decide) (bound22x124 six seven) (bound21x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 22 6233317408882804610840 :=
  advance (k:=19) (by decide) (bound22x125 six seven) (bound21x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 22 6246442821489551902941 :=
  advance (k:=19) (by decide) (bound22x126 six seven) (bound21x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 22 6162296816867543140264 :=
  advance (k:=19) (by decide) (bound22x127 six seven) (bound21x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 22 5960343145182969868679 :=
  improve (k:=19) (by decide) (by decide) (bound22x128 six seven) (bound21x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 22 5615998769101825414356 :=
  improve (k:=19) (by decide) (by decide) (bound22x129 six seven) (bound21x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 22 5182666052931309492726 :=
  improve (k:=19) (by decide) (by decide) (bound22x130 six seven) (bound21x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 22 4655460648802831417856 :=
  improve (k:=19) (by decide) (by decide) (bound22x131 six seven) (range21 six seven 131 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 22 4015337432662835675286 :=
  improve (k:=19) (by decide) (by decide) (bound22x132 six seven) (range21 six seven 132 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 22 3239643266074071438966 :=
  improve (k:=19) (by decide) (by decide) (bound22x133 six seven) (range21 six seven 133 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 22 2301480872467503039736 :=
  improve (k:=19) (by decide) (by decide) (bound22x134 six seven) (range21 six seven 134 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 22 1168968731627705798846 :=
  improve (k:=19) (by decide) (by decide) (bound22x135 six seven) (range21 six seven 135 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 22 4809281 :=
  improve (k:=19) (by decide) (by decide) (bound22x136 six seven) (range21 six seven 136 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound22x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 22 138 :=
  advance (k:=19) (by decide) (bound22x137 six seven) (range21 six seven 137 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range22 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 138, ManyGap n 22 138 :=
  many_up (k:=19) (by decide) (by decide) (bound22x138 six seven)
    (fun j hj => single21 six seven j (by omega))

theorem ready22 (six : SixAt25) (seven : SevenAt29) (hn : 135 ≤ n) :
    ∃ d, ManyGap n 22 d ∧ d ≤ (n-26).choose 20 := by
  by_cases e135 : n = 135
  · subst n
    exact ⟨_,(bound22x135 six seven),by decide +kernel⟩
  by_cases e136 : n = 136
  · subst n
    exact ⟨_,(bound22x136 six seven),by decide +kernel⟩
  by_cases e137 : n = 137
  · subst n
    exact ⟨_,(bound22x137 six seven),by decide +kernel⟩
  have hm : 138 ≤ n := by omega
  exact ⟨_,range22 six seven n hm,
    Nat.le_trans (by decide +kernel : 138 ≤ Nat.choose 112 20)
      (Nat.choose_le_choose 20 (Nat.sub_le_sub_right hm 26))⟩

theorem single22 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 135, Omit n 22 25 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready22 six seven hn
  exact ceiling_of_many (k:=21) (by omega) le_rfl h c

theorem restricted22 (six : SixAt25) (seven : SevenAt29)
    (hn : 135 ≤ n) : MixedResult n 22 := by
  obtain ⟨d,h,c⟩ := ready22 six seven hn
  exact mixed_of_many (k:=21) (by decide) (by omega) le_rfl h c

theorem loss22x129 (six : SixAt25) (seven : SevenAt29) : Margin 129 22 180441119717912940071 :=
  margin_of_many (k:=21) (by decide) (bound22x129 six seven) (by decide +kernel) (by decide +kernel)

theorem loss22x130 (six : SixAt25) (seven : SevenAt29) : Margin 130 22 2047699993494476330964 :=
  margin_of_many (k:=21) (by decide) (bound22x130 six seven) (by decide +kernel) (by decide +kernel)

theorem loss22x131 (six : SixAt25) (seven : SevenAt29) : Margin 131 22 4359390249517026994094 :=
  margin_of_many (k:=21) (by decide) (bound22x131 six seven) (by decide +kernel) (by decide +kernel)

theorem loss22x132 (six : SixAt25) (seven : SevenAt29) : Margin 132 22 7198285909668055732224 :=
  margin_of_many (k:=21) (by decide) (bound22x132 six seven) (by decide +kernel) (by decide +kernel)

theorem loss22x133 (six : SixAt25) (seven : SevenAt29) : Margin 133 22 10677304785959080213054 :=
  margin_of_many (k:=21) (by decide) (bound22x133 six seven) (by decide +kernel) (by decide +kernel)

theorem loss22x134 (six : SixAt25) (seven : SevenAt29) : Margin 134 22 14932017828838868930334 :=
  margin_of_many (k:=21) (by decide) (bound22x134 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary22 (six : SixAt25) (seven : SevenAt29)
    (hn : 129 ≤ n) : StarResult n 22 := by
  by_cases e129 : n = 129
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss22x129 six seven)
  by_cases e130 : n = 130
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss22x130 six seven)
  by_cases e131 : n = 131
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss22x131 six seven)
  by_cases e132 : n = 132
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss22x132 six seven)
  by_cases e133 : n = 133
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss22x133 six seven)
  by_cases e134 : n = 134
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss22x134 six seven)
  have hm : 135 ≤ n := by omega
  exact stars_of_mixed (k:=21) (restricted22 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary22
#print axioms Erdos1020.Exterior.restricted22
