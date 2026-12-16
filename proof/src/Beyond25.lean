import Beyond24

/-! Explicit numerical deductions at rank 25. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound25x100 : ManyGap 100 25 40655450128852704848352 :=
  at_boundary (r:=25) (by decide) (by decide +kernel)

theorem bound25x101 (six : SixAt25) (seven : SevenAt29) : ManyGap 101 25 51025589784644655231707 :=
  advance (k:=22) (by decide) (bound25x100) (bound24x100 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x102 (six : SixAt25) (seven : SevenAt29) : ManyGap 102 25 63751511788135013638132 :=
  advance (k:=22) (by decide) (bound25x101 six seven) (bound24x101 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x103 (six : SixAt25) (seven : SevenAt29) : ManyGap 103 25 79302292413003338195013 :=
  advance (k:=22) (by decide) (bound25x102 six seven) (bound24x102 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x104 (six : SixAt25) (seven : SevenAt29) : ManyGap 104 25 98226789116958436051582 :=
  advance (k:=22) (by decide) (bound25x103 six seven) (bound24x103 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 25 121164604160184914859730 :=
  advance (k:=22) (by decide) (bound25x104 six seven) (bound24x104 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 25 148858065344131219653608 :=
  advance (k:=22) (by decide) (bound25x105 six seven) (bound24x105 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 25 182165218195800698217172 :=
  advance (k:=22) (by decide) (bound25x106 six seven) (bound24x106 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x108 (six : SixAt25) (seven : SevenAt29) : ManyGap 108 25 222073796603881352953830 :=
  advance (k:=22) (by decide) (bound25x107 six seven) (bound24x107 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 25 269716105110302278066920 :=
  advance (k:=22) (by decide) (bound25x108 six seven) (bound24x108 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 25 326384704358985526125103 :=
  advance (k:=22) (by decide) (bound25x109 six seven) (bound24x109 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 25 393548739904885745605654 :=
  advance (k:=22) (by decide) (bound25x110 six seven) (bound24x110 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 25 472870691659095289842069 :=
  advance (k:=22) (by decide) (bound25x111 six seven) (bound24x111 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 25 566223244264268846214661 :=
  advance (k:=22) (by decide) (bound25x112 six seven) (bound24x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 25 675705898800866489415997 :=
  advance (k:=22) (by decide) (bound25x113 six seven) (bound24x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 25 803660857508048684882543 :=
  advance (k:=22) (by decide) (bound25x114 six seven) (bound24x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 25 952687605318187923070449 :=
  advance (k:=22) (by decide) (bound25x115 six seven) (bound24x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 25 1125655481138470020948806 :=
  advance (k:=22) (by decide) (bound25x116 six seven) (bound24x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 25 1325713373459948141960437 :=
  advance (k:=22) (by decide) (bound25x117 six seven) (bound24x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 25 1556295483716863367278894 :=
  advance (k:=22) (by decide) (bound25x118 six seven) (bound24x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 25 1821121912535952150115929 :=
  advance (k:=22) (by decide) (bound25x119 six seven) (bound24x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 25 2124192875570299437781573 :=
  advance (k:=22) (by decide) (bound25x120 six seven) (bound24x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 25 2469775100131969515772173 :=
  advance (k:=22) (by decide) (bound25x121 six seven) (bound24x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 25 2862378647742593098205003 :=
  advance (k:=22) (by decide) (bound25x122 six seven) (bound24x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 25 3306722041771878165295175 :=
  advance (k:=22) (by decide) (bound25x123 six seven) (bound24x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 25 3807683142744859119314940 :=
  advance (k:=22) (by decide) (bound25x124 six seven) (bound24x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 25 4370232694101550389304691 :=
  advance (k:=22) (by decide) (bound25x125 six seven) (bound24x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 25 4999349865602419824350959 :=
  advance (k:=22) (by decide) (bound25x126 six seven) (bound24x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 25 5699918812504249814743303 :=
  advance (k:=22) (by decide) (bound25x127 six seven) (bound24x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 25 6476602269570362234587207 :=
  advance (k:=22) (by decide) (bound25x128 six seven) (bound24x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 25 7333687422790142025081422 :=
  advance (k:=22) (by decide) (bound25x129 six seven) (bound24x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 25 8274898385308862500627108 :=
  advance (k:=22) (by decide) (bound25x130 six seven) (bound24x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 25 9303168524158675499775734 :=
  advance (k:=22) (by decide) (bound25x131 six seven) (bound24x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 25 10420364614014238531905646 :=
  advance (k:=22) (by decide) (bound25x132 six seven) (bound24x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 25 11627036076405013978633830 :=
  advance (k:=22) (by decide) (bound25x133 six seven) (bound24x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 25 12922125409686234667036812 :=
  advance (k:=22) (by decide) (bound25x134 six seven) (bound24x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 25 14302619007834537818646858 :=
  advance (k:=22) (by decide) (bound25x135 six seven) (bound24x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 25 15763126909323532901020454 :=
  advance (k:=22) (by decide) (bound25x136 six seven) (bound24x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 25 17295377967446365575260706 :=
  advance (k:=22) (by decide) (bound25x137 six seven) (bound24x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 25 18887614543579006376851320 :=
  advance (k:=22) (by decide) (bound25x138 six seven) (bound24x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 25 20524063661664763010409607 :=
  advance (k:=22) (by decide) (bound25x139 six seven) (bound24x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 25 22185517083682937566713855 :=
  advance (k:=22) (by decide) (bound25x140 six seven) (bound24x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 25 23848628242446633182088282 :=
  advance (k:=22) (by decide) (bound25x141 six seven) (bound24x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 25 25485074318601129492135256 :=
  advance (k:=22) (by decide) (bound25x142 six seven) (bound24x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 25 27060559291390276275555915 :=
  advance (k:=22) (by decide) (bound25x143 six seven) (bound24x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 25 28533629758316005954203807 :=
  advance (k:=22) (by decide) (bound25x144 six seven) (bound24x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 25 29854270659612936565707565 :=
  advance (k:=22) (by decide) (bound25x145 six seven) (bound24x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 25 30970209825378916081854933 :=
  advance (k:=22) (by decide) (bound25x146 six seven) (bound24x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 25 31837696516804724588277201 :=
  advance (k:=22) (by decide) (bound25x147 six seven) (bound24x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 25 32404165073651914666739209 :=
  advance (k:=22) (by decide) (bound25x148 six seven) (bound24x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 25 32606564678972422032398805 :=
  advance (k:=22) (by decide) (bound25x149 six seven) (bound24x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 25 32369392298140508541245676 :=
  advance (k:=22) (by decide) (bound25x150 six seven) (bound24x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 25 31602379464623588352685090 :=
  advance (k:=22) (by decide) (bound25x151 six seven) (bound24x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 25 30197775945178614434327295 :=
  improve (k:=22) (by decide) (by decide) (bound25x152 six seven) (bound24x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 25 28208687190276005885013324 :=
  improve (k:=22) (by decide) (by decide) (bound25x153 six seven) (bound24x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 25 25801692032917407104119227 :=
  improve (k:=22) (by decide) (by decide) (bound25x154 six seven) (range24 six seven 154 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 25 22893781667135532360714705 :=
  improve (k:=22) (by decide) (by decide) (bound25x155 six seven) (range24 six seven 155 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 25 19386393262162459430370483 :=
  improve (k:=22) (by decide) (by decide) (bound25x156 six seven) (range24 six seven 156 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 25 15162667212859060452321036 :=
  improve (k:=22) (by decide) (by decide) (bound25x157 six seven) (range24 six seven 157 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 25 10084250461893825772311589 :=
  improve (k:=22) (by decide) (by decide) (bound25x158 six seven) (range24 six seven 158 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 25 3987575596086334356003742 :=
  improve (k:=22) (by decide) (by decide) (bound25x159 six seven) (range24 six seven 159 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound25x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 25 161 :=
  advance (k:=22) (by decide) (bound25x160 six seven) (range24 six seven 160 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range25 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 161, ManyGap n 25 161 :=
  many_up (k:=22) (by decide) (by decide) (bound25x161 six seven)
    (fun j hj => single24 six seven j (by omega))

theorem ready25 (six : SixAt25) (seven : SevenAt29) (hn : 158 ≤ n) :
    ∃ d, ManyGap n 25 d ∧ d ≤ (n-29).choose 23 := by
  by_cases e158 : n = 158
  · subst n
    exact ⟨_,(bound25x158 six seven),by decide +kernel⟩
  by_cases e159 : n = 159
  · subst n
    exact ⟨_,(bound25x159 six seven),by decide +kernel⟩
  by_cases e160 : n = 160
  · subst n
    exact ⟨_,(bound25x160 six seven),by decide +kernel⟩
  have hm : 161 ≤ n := by omega
  exact ⟨_,range25 six seven n hm,
    Nat.le_trans (by decide +kernel : 161 ≤ Nat.choose 132 23)
      (Nat.choose_le_choose 23 (Nat.sub_le_sub_right hm 29))⟩

theorem single25 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 158, Omit n 25 28 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready25 six seven hn
  exact ceiling_of_many (k:=24) (by omega) le_rfl h c

theorem restricted25 (six : SixAt25) (seven : SevenAt29)
    (hn : 158 ≤ n) : MixedResult n 25 := by
  obtain ⟨d,h,c⟩ := ready25 six seven hn
  exact mixed_of_many (k:=24) (by decide) (by omega) le_rfl h c

theorem loss25x153 (six : SixAt25) (seven : SevenAt29) : Margin 153 25 8174840667165046310090454 :=
  margin_of_many (k:=24) (by decide) (bound25x153 six seven) (by decide +kernel) (by decide +kernel)

theorem loss25x154 (six : SixAt25) (seven : SevenAt29) : Margin 154 25 19132184074459067082339801 :=
  margin_of_many (k:=24) (by decide) (bound25x154 six seven) (by decide +kernel) (by decide +kernel)

theorem loss25x155 (six : SixAt25) (seven : SevenAt29) : Margin 155 25 32496522639111686635483398 :=
  margin_of_many (k:=24) (by decide) (bound25x155 six seven) (by decide +kernel) (by decide +kernel)

theorem loss25x156 (six : SixAt25) (seven : SevenAt29) : Margin 156 25 48768771569546180932031670 :=
  margin_of_many (k:=24) (by decide) (bound25x156 six seven) (by decide +kernel) (by decide +kernel)

theorem loss25x157 (six : SixAt25) (seven : SevenAt29) : Margin 157 25 68548408904953748158924317 :=
  margin_of_many (k:=24) (by decide) (bound25x157 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary25 (six : SixAt25) (seven : SevenAt29)
    (hn : 153 ≤ n) : StarResult n 25 := by
  by_cases e153 : n = 153
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss25x153 six seven)
  by_cases e154 : n = 154
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss25x154 six seven)
  by_cases e155 : n = 155
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss25x155 six seven)
  by_cases e156 : n = 156
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss25x156 six seven)
  by_cases e157 : n = 157
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss25x157 six seven)
  have hm : 158 ≤ n := by omega
  exact stars_of_mixed (k:=24) (restricted25 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary25
#print axioms Erdos1020.Exterior.restricted25
