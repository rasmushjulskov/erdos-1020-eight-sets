import Beyond19

/-! Explicit numerical deductions at rank 20. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound20x80 : ManyGap 80 20 589494940311852960 :=
  at_boundary (r:=20) (by decide) (by decide +kernel)

theorem bound20x81 (six : SixAt25) (seven : SevenAt29) : ManyGap 81 20 716967419236446866 :=
  advance (k:=17) (by decide) (bound20x80) (bound19x80 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x82 (six : SixAt25) (seven : SevenAt29) : ManyGap 82 20 866730341875983235 :=
  advance (k:=17) (by decide) (bound20x81 six seven) (bound19x81 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x83 (six : SixAt25) (seven : SevenAt29) : ManyGap 83 20 1041849137702196759 :=
  advance (k:=17) (by decide) (bound20x82 six seven) (bound19x82 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x84 (six : SixAt25) (seven : SevenAt29) : ManyGap 84 20 1245657143552452061 :=
  advance (k:=17) (by decide) (bound20x83 six seven) (bound19x83 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x85 (six : SixAt25) (seven : SevenAt29) : ManyGap 85 20 1481745902558941523 :=
  advance (k:=17) (by decide) (bound20x84 six seven) (bound19x84 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x86 (six : SixAt25) (seven : SevenAt29) : ManyGap 86 20 1753945841169741060 :=
  advance (k:=17) (by decide) (bound20x85 six seven) (bound19x85 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x87 (six : SixAt25) (seven : SevenAt29) : ManyGap 87 20 2066295003753692375 :=
  advance (k:=17) (by decide) (bound20x86 six seven) (bound19x86 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x88 (six : SixAt25) (seven : SevenAt29) : ManyGap 88 20 2422993021088207916 :=
  advance (k:=17) (by decide) (bound20x87 six seven) (bound19x87 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x89 (six : SixAt25) (seven : SevenAt29) : ManyGap 89 20 2828336888503094451 :=
  advance (k:=17) (by decide) (bound20x88 six seven) (bound19x88 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x90 (six : SixAt25) (seven : SevenAt29) : ManyGap 90 20 3286638299686889063 :=
  advance (k:=17) (by decide) (bound20x89 six seven) (bound19x89 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x91 (six : SixAt25) (seven : SevenAt29) : ManyGap 91 20 3802120736190445070 :=
  advance (k:=17) (by decide) (bound20x90 six seven) (bound19x90 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x92 (six : SixAt25) (seven : SevenAt29) : ManyGap 92 20 4378791819829970421 :=
  advance (k:=17) (by decide) (bound20x91 six seven) (bound19x91 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x93 (six : SixAt25) (seven : SevenAt29) : ManyGap 93 20 5020285537596320053 :=
  advance (k:=17) (by decide) (bound20x92 six seven) (bound19x92 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x94 (six : SixAt25) (seven : SevenAt29) : ManyGap 94 20 5729667890933827776 :=
  advance (k:=17) (by decide) (bound20x93 six seven) (bound19x93 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x95 (six : SixAt25) (seven : SevenAt29) : ManyGap 95 20 6509198278090475838 :=
  advance (k:=17) (by decide) (bound20x94 six seven) (bound19x94 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x96 (six : SixAt25) (seven : SevenAt29) : ManyGap 96 20 7360073106597582131 :=
  advance (k:=17) (by decide) (bound20x95 six seven) (bound19x95 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x97 (six : SixAt25) (seven : SevenAt29) : ManyGap 97 20 8282171125748044927 :=
  advance (k:=17) (by decide) (bound20x96 six seven) (bound19x96 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x98 (six : SixAt25) (seven : SevenAt29) : ManyGap 98 20 9273743057816982478 :=
  advance (k:=17) (by decide) (bound20x97 six seven) (bound19x97 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x99 (six : SixAt25) (seven : SevenAt29) : ManyGap 99 20 10331034468311267632 :=
  advance (k:=17) (by decide) (bound20x98 six seven) (bound19x98 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x100 (six : SixAt25) (seven : SevenAt29) : ManyGap 100 20 11447828835387950993 :=
  advance (k:=17) (by decide) (bound20x99 six seven) (bound19x99 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x101 (six : SixAt25) (seven : SevenAt29) : ManyGap 101 20 12614895481309631481 :=
  advance (k:=17) (by decide) (bound20x100 six seven) (bound19x100 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x102 (six : SixAt25) (seven : SevenAt29) : ManyGap 102 20 13819409987812046257 :=
  advance (k:=17) (by decide) (bound20x101 six seven) (bound19x101 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x103 (six : SixAt25) (seven : SevenAt29) : ManyGap 103 20 15045533892888697131 :=
  advance (k:=17) (by decide) (bound20x102 six seven) (bound19x102 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x104 (six : SixAt25) (seven : SevenAt29) : ManyGap 104 20 16273763829158894978 :=
  advance (k:=17) (by decide) (bound20x103 six seven) (bound19x103 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 20 17480152152793914993 :=
  advance (k:=17) (by decide) (bound20x104 six seven) (bound19x104 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 20 18635375995023328141 :=
  advance (k:=17) (by decide) (bound20x105 six seven) (bound19x105 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 20 19703627929021340042 :=
  advance (k:=17) (by decide) (bound20x106 six seven) (bound19x106 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x108 (six : SixAt25) (seven : SevenAt29) : ManyGap 108 20 20641297162829136016 :=
  advance (k:=17) (by decide) (bound20x107 six seven) (bound19x107 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 20 21409436082045448187 :=
  advance (k:=17) (by decide) (bound20x108 six seven) (bound19x108 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 20 21969430917668160095 :=
  advance (k:=17) (by decide) (bound20x109 six seven) (bound19x109 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 20 22274539862496947860 :=
  advance (k:=17) (by decide) (bound20x110 six seven) (bound19x110 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 20 22268318620715417822 :=
  advance (k:=17) (by decide) (bound20x111 six seven) (bound19x111 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 20 21882766681497585371 :=
  advance (k:=17) (by decide) (bound20x112 six seven) (bound19x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 20 21036149213906283997 :=
  improve (k:=17) (by decide) (by decide) (bound20x113 six seven) (bound19x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 20 19672380981878663446 :=
  improve (k:=17) (by decide) (by decide) (bound20x114 six seven) (bound19x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 20 18002354180211432554 :=
  improve (k:=17) (by decide) (by decide) (bound20x115 six seven) (bound19x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 20 15962195895219595659 :=
  improve (k:=17) (by decide) (by decide) (bound20x116 six seven) (range19 six seven 116 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 20 13475707822495778365 :=
  improve (k:=17) (by decide) (by decide) (bound20x117 six seven) (range19 six seven 117 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 20 10452175086340043936 :=
  improve (k:=17) (by decide) (by decide) (bound20x118 six seven) (range19 six seven 118 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 20 6783817952227045596 :=
  improve (k:=17) (by decide) (by decide) (bound20x119 six seven) (range19 six seven 119 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 20 2342833386327415723 :=
  improve (k:=17) (by decide) (by decide) (bound20x120 six seven) (range19 six seven 120 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound20x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 20 122 :=
  advance (k:=17) (by decide) (bound20x121 six seven) (range19 six seven 121 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range20 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 122, ManyGap n 20 122 :=
  many_up (k:=17) (by decide) (by decide) (bound20x122 six seven)
    (fun j hj => single19 six seven j (by omega))

theorem ready20 (six : SixAt25) (seven : SevenAt29) (hn : 119 ≤ n) :
    ∃ d, ManyGap n 20 d ∧ d ≤ (n-24).choose 18 := by
  by_cases e119 : n = 119
  · subst n
    exact ⟨_,(bound20x119 six seven),by decide +kernel⟩
  by_cases e120 : n = 120
  · subst n
    exact ⟨_,(bound20x120 six seven),by decide +kernel⟩
  by_cases e121 : n = 121
  · subst n
    exact ⟨_,(bound20x121 six seven),by decide +kernel⟩
  have hm : 122 ≤ n := by omega
  exact ⟨_,range20 six seven n hm,
    Nat.le_trans (by decide +kernel : 122 ≤ Nat.choose 98 18)
      (Nat.choose_le_choose 18 (Nat.sub_le_sub_right hm 24))⟩

theorem single20 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 119, Omit n 20 23 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready20 six seven hn
  exact ceiling_of_many (k:=19) (by omega) le_rfl h c

theorem restricted20 (six : SixAt25) (seven : SevenAt29)
    (hn : 119 ≤ n) : MixedResult n 20 := by
  obtain ⟨d,h,c⟩ := ready20 six seven hn
  exact mixed_of_many (k:=19) (by decide) (by omega) le_rfl h c

theorem loss20x114 (six : SixAt25) (seven : SevenAt29) : Margin 114 20 903918980722445753 :=
  margin_of_many (k:=19) (by decide) (bound20x114 six seven) (by decide +kernel) (by decide +kernel)

theorem loss20x115 (six : SixAt25) (seven : SevenAt29) : Margin 115 20 7926202932684823379 :=
  margin_of_many (k:=19) (by decide) (bound20x115 six seven) (by decide +kernel) (by decide +kernel)

theorem loss20x116 (six : SixAt25) (seven : SevenAt29) : Margin 116 20 16618513686316710646 :=
  margin_of_many (k:=19) (by decide) (bound20x116 six seven) (by decide +kernel) (by decide +kernel)

theorem loss20x117 (six : SixAt25) (seven : SevenAt29) : Margin 117 20 27350982724940434923 :=
  margin_of_many (k:=19) (by decide) (bound20x117 six seven) (by decide +kernel) (by decide +kernel)

theorem loss20x118 (six : SixAt25) (seven : SevenAt29) : Margin 118 20 40569939836287976609 :=
  margin_of_many (k:=19) (by decide) (bound20x118 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary20 (six : SixAt25) (seven : SevenAt29)
    (hn : 114 ≤ n) : StarResult n 20 := by
  by_cases e114 : n = 114
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss20x114 six seven)
  by_cases e115 : n = 115
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss20x115 six seven)
  by_cases e116 : n = 116
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss20x116 six seven)
  by_cases e117 : n = 117
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss20x117 six seven)
  by_cases e118 : n = 118
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss20x118 six seven)
  have hm : 119 ≤ n := by omega
  exact stars_of_mixed (k:=19) (restricted20 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary20
#print axioms Erdos1020.Exterior.restricted20
