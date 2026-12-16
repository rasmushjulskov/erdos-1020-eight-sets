import Beyond18

/-! Explicit numerical deductions at rank 19. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound19x76 : ManyGap 76 19 63700447367455520 :=
  at_boundary (r:=19) (by decide) (by decide +kernel)

theorem bound19x77 (six : SixAt25) (seven : SevenAt29) : ManyGap 77 19 76382645774280684 :=
  advance (k:=16) (by decide) (bound19x76) (bound18x76 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x78 (six : SixAt25) (seven : SevenAt29) : ManyGap 78 19 91101868179402889 :=
  advance (k:=16) (by decide) (bound19x77 six seven) (bound18x77 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x79 (six : SixAt25) (seven : SevenAt29) : ManyGap 79 19 108105324727749504 :=
  advance (k:=16) (by decide) (bound19x78 six seven) (bound18x78 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x80 (six : SixAt25) (seven : SevenAt29) : ManyGap 80 19 127653774362016236 :=
  advance (k:=16) (by decide) (bound19x79 six seven) (bound18x79 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x81 (six : SixAt25) (seven : SevenAt29) : ManyGap 81 19 150018373527796244 :=
  advance (k:=16) (by decide) (bound19x80 six seven) (bound18x80 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x82 (six : SixAt25) (seven : SevenAt29) : ManyGap 82 19 175476264878737184 :=
  advance (k:=16) (by decide) (bound19x81 six seven) (bound18x81 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x83 (six : SixAt25) (seven : SevenAt29) : ManyGap 83 19 204304940337897587 :=
  advance (k:=16) (by decide) (bound19x82 six seven) (bound18x82 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x84 (six : SixAt25) (seven : SevenAt29) : ManyGap 84 19 236775197436880812 :=
  advance (k:=16) (by decide) (bound19x83 six seven) (bound18x83 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x85 (six : SixAt25) (seven : SevenAt29) : ManyGap 85 19 273142373595430852 :=
  advance (k:=16) (by decide) (bound19x84 six seven) (bound18x84 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x86 (six : SixAt25) (seven : SevenAt29) : ManyGap 86 19 313635480009314915 :=
  advance (k:=16) (by decide) (bound19x85 six seven) (bound18x85 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x87 (six : SixAt25) (seven : SevenAt29) : ManyGap 87 19 358443782712608746 :=
  advance (k:=16) (by decide) (bound19x86 six seven) (bound18x86 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x88 (six : SixAt25) (seven : SevenAt29) : ManyGap 88 19 407700291464329215 :=
  advance (k:=16) (by decide) (bound19x87 six seven) (bound18x87 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x89 (six : SixAt25) (seven : SevenAt29) : ManyGap 89 19 461465400170042312 :=
  advance (k:=16) (by decide) (bound19x88 six seven) (bound18x88 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x90 (six : SixAt25) (seven : SevenAt29) : ManyGap 90 19 519709220826389079 :=
  advance (k:=16) (by decide) (bound19x89 six seven) (bound18x89 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x91 (six : SixAt25) (seven : SevenAt29) : ManyGap 91 19 582290023116307411 :=
  advance (k:=16) (by decide) (bound19x90 six seven) (bound18x90 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x92 (six : SixAt25) (seven : SevenAt29) : ManyGap 92 19 648928006920245896 :=
  advance (k:=16) (by decide) (bound19x91 six seven) (bound18x91 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x93 (six : SixAt25) (seven : SevenAt29) : ManyGap 93 19 719173498091970047 :=
  advance (k:=16) (by decide) (bound19x92 six seven) (bound18x92 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x94 (six : SixAt25) (seven : SevenAt29) : ManyGap 94 19 792368499478378142 :=
  advance (k:=16) (by decide) (bound19x93 six seven) (bound18x93 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x95 (six : SixAt25) (seven : SevenAt29) : ManyGap 95 19 867635992094092321 :=
  advance (k:=16) (by decide) (bound19x94 six seven) (bound18x94 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x96 (six : SixAt25) (seven : SevenAt29) : ManyGap 96 19 943890222208983956 :=
  advance (k:=16) (by decide) (bound19x95 six seven) (bound18x95 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x97 (six : SixAt25) (seven : SevenAt29) : ManyGap 97 19 1019791348232242827 :=
  advance (k:=16) (by decide) (bound19x96 six seven) (bound18x96 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x98 (six : SixAt25) (seven : SevenAt29) : ManyGap 98 19 1093691142445740690 :=
  advance (k:=16) (by decide) (bound19x97 six seven) (bound18x97 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x99 (six : SixAt25) (seven : SevenAt29) : ManyGap 99 19 1163568156752697061 :=
  advance (k:=16) (by decide) (bound19x98 six seven) (bound18x98 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x100 (six : SixAt25) (seven : SevenAt29) : ManyGap 100 19 1226950508546311648 :=
  advance (k:=16) (by decide) (bound19x99 six seven) (bound18x99 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x101 (six : SixAt25) (seven : SevenAt29) : ManyGap 101 19 1280909772477157876 :=
  advance (k:=16) (by decide) (bound19x100 six seven) (bound18x100 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x102 (six : SixAt25) (seven : SevenAt29) : ManyGap 102 19 1323245764434694394 :=
  advance (k:=16) (by decide) (bound19x101 six seven) (bound18x101 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x103 (six : SixAt25) (seven : SevenAt29) : ManyGap 103 19 1351286286842401467 :=
  advance (k:=16) (by decide) (bound19x102 six seven) (bound18x102 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x104 (six : SixAt25) (seven : SevenAt29) : ManyGap 104 19 1361794539563833865 :=
  advance (k:=16) (by decide) (bound19x103 six seven) (bound18x103 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 19 1350860018922216643 :=
  advance (k:=16) (by decide) (bound19x104 six seven) (bound18x104 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 19 1313770245733700401 :=
  advance (k:=16) (by decide) (bound19x105 six seven) (bound18x105 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 19 1244860279670523839 :=
  improve (k:=16) (by decide) (by decide) (bound19x106 six seven) (bound18x106 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x108 (six : SixAt25) (seven : SevenAt29) : ManyGap 108 19 1151367352668824161 :=
  improve (k:=16) (by decide) (by decide) (bound19x107 six seven) (bound18x107 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 19 1036716196076923683 :=
  improve (k:=16) (by decide) (by decide) (bound19x108 six seven) (range18 six seven 108 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 19 896481461874900125 :=
  improve (k:=16) (by decide) (by decide) (bound19x109 six seven) (range18 six seven 109 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 19 725386009466605987 :=
  improve (k:=16) (by decide) (by decide) (bound19x110 six seven) (range18 six seven 110 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 19 517150764438597819 :=
  improve (k:=16) (by decide) (by decide) (bound19x111 six seven) (range18 six seven 111 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 19 264320481093137171 :=
  improve (k:=16) (by decide) (by decide) (bound19x112 six seven) (range18 six seven 112 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 19 2278749 :=
  improve (k:=16) (by decide) (by decide) (bound19x113 six seven) (range18 six seven 113 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound19x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 19 115 :=
  advance (k:=16) (by decide) (bound19x114 six seven) (range18 six seven 114 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range19 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 115, ManyGap n 19 115 :=
  many_up (k:=16) (by decide) (by decide) (bound19x115 six seven)
    (fun j hj => single18 six seven j (by omega))

theorem ready19 (six : SixAt25) (seven : SevenAt29) (hn : 112 ≤ n) :
    ∃ d, ManyGap n 19 d ∧ d ≤ (n-23).choose 17 := by
  by_cases e112 : n = 112
  · subst n
    exact ⟨_,(bound19x112 six seven),by decide +kernel⟩
  by_cases e113 : n = 113
  · subst n
    exact ⟨_,(bound19x113 six seven),by decide +kernel⟩
  by_cases e114 : n = 114
  · subst n
    exact ⟨_,(bound19x114 six seven),by decide +kernel⟩
  have hm : 115 ≤ n := by omega
  exact ⟨_,range19 six seven n hm,
    Nat.le_trans (by decide +kernel : 115 ≤ Nat.choose 92 17)
      (Nat.choose_le_choose 17 (Nat.sub_le_sub_right hm 23))⟩

theorem single19 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 112, Omit n 19 22 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready19 six seven hn
  exact ceiling_of_many (k:=18) (by omega) le_rfl h c

theorem restricted19 (six : SixAt25) (seven : SevenAt29)
    (hn : 112 ≤ n) : MixedResult n 19 := by
  obtain ⟨d,h,c⟩ := ready19 six seven hn
  exact mixed_of_many (k:=18) (by decide) (by omega) le_rfl h c

theorem loss19x107 (six : SixAt25) (seven : SevenAt29) : Margin 107 19 217085225722392271 :=
  margin_of_many (k:=18) (by decide) (bound19x107 six seven) (by decide +kernel) (by decide +kernel)

theorem loss19x108 (six : SixAt25) (seven : SevenAt29) : Margin 108 19 693806586176603939 :=
  margin_of_many (k:=18) (by decide) (bound19x108 six seven) (by decide +kernel) (by decide +kernel)

theorem loss19x109 (six : SixAt25) (seven : SevenAt29) : Margin 109 19 1285179103222716192 :=
  margin_of_many (k:=18) (by decide) (bound19x109 six seven) (by decide +kernel) (by decide +kernel)

theorem loss19x110 (six : SixAt25) (seven : SevenAt29) : Margin 110 19 2016786354470852110 :=
  margin_of_many (k:=18) (by decide) (bound19x110 six seven) (by decide +kernel) (by decide +kernel)

theorem loss19x111 (six : SixAt25) (seven : SevenAt29) : Margin 111 19 2919489058127282273 :=
  margin_of_many (k:=18) (by decide) (bound19x111 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary19 (six : SixAt25) (seven : SevenAt29)
    (hn : 107 ≤ n) : StarResult n 19 := by
  by_cases e107 : n = 107
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss19x107 six seven)
  by_cases e108 : n = 108
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss19x108 six seven)
  by_cases e109 : n = 109
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss19x109 six seven)
  by_cases e110 : n = 110
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss19x110 six seven)
  by_cases e111 : n = 111
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss19x111 six seven)
  have hm : 112 ≤ n := by omega
  exact stars_of_mixed (k:=18) (restricted19 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary19
#print axioms Erdos1020.Exterior.restricted19
