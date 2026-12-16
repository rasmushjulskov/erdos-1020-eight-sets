import Beyond17
import BlockCost18

/-! Explicit numerical deductions at rank 18. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound18x72 : ManyGap 72 18 6893086712851424 :=
  at_boundary (r:=18) (by decide) (by decide +kernel)

theorem bound18x73 (six : SixAt25) (seven : SevenAt29) : ManyGap 73 18 7901126690837419 := by
  intro F g _
  have small : Claim 69 17 4226273505147058 :=
    loose_bound (k:=16) (by decide) (bound17x69 six seven)
      (by decide +kernel) (by decide +kernel)
  have cap := Block.At73.bound small g
  exact (Nat.add_le_add_right cap _).trans (by decide +kernel)

theorem bound18x74 (six : SixAt25) (seven : SevenAt29) : ManyGap 74 18 9299303310441126 :=
  advance (k:=15) (by decide) (bound18x73 six seven) (bound17x73 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x75 (six : SixAt25) (seven : SevenAt29) : ManyGap 75 18 10896030410629022 :=
  advance (k:=15) (by decide) (bound18x74 six seven) (bound17x74 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x76 (six : SixAt25) (seven : SevenAt29) : ManyGap 76 18 12709543678235439 :=
  advance (k:=15) (by decide) (bound18x75 six seven) (bound17x75 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x77 (six : SixAt25) (seven : SevenAt29) : ManyGap 77 18 14757625984091800 :=
  advance (k:=15) (by decide) (bound18x76 six seven) (bound17x76 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x78 (six : SixAt25) (seven : SevenAt29) : ManyGap 78 18 17057005200712670 :=
  advance (k:=15) (by decide) (bound18x77 six seven) (bound17x77 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x79 (six : SixAt25) (seven : SevenAt29) : ManyGap 79 18 19622605085104277 :=
  advance (k:=15) (by decide) (bound18x78 six seven) (bound17x78 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x80 (six : SixAt25) (seven : SevenAt29) : ManyGap 80 18 22466617330043793 :=
  advance (k:=15) (by decide) (bound18x79 six seven) (bound17x79 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x81 (six : SixAt25) (seven : SevenAt29) : ManyGap 81 18 25597356786059565 :=
  advance (k:=15) (by decide) (bound18x80 six seven) (bound17x80 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x82 (six : SixAt25) (seven : SevenAt29) : ManyGap 82 18 29018179401909468 :=
  advance (k:=15) (by decide) (bound18x81 six seven) (bound17x81 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x83 (six : SixAt25) (seven : SevenAt29) : ManyGap 83 18 32726253653223190 :=
  advance (k:=15) (by decide) (bound18x82 six seven) (bound17x82 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x84 (six : SixAt25) (seven : SevenAt29) : ManyGap 84 18 36711058599282325 :=
  advance (k:=15) (by decide) (bound18x83 six seven) (bound17x83 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x85 (six : SixAt25) (seven : SevenAt29) : ManyGap 85 18 40952554366613668 :=
  advance (k:=15) (by decide) (bound18x84 six seven) (bound17x84 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x86 (six : SixAt25) (seven : SevenAt29) : ManyGap 86 18 45418961374643306 :=
  advance (k:=15) (by decide) (bound18x85 six seven) (bound17x85 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x87 (six : SixAt25) (seven : SevenAt29) : ManyGap 87 18 50064073688525489 :=
  advance (k:=15) (by decide) (bound18x86 six seven) (bound17x86 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x88 (six : SixAt25) (seven : SevenAt29) : ManyGap 88 18 54827904042298469 :=
  advance (k:=15) (by decide) (bound18x87 six seven) (bound17x87 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x89 (six : SixAt25) (seven : SevenAt29) : ManyGap 89 18 59635975810295755 :=
  advance (k:=15) (by decide) (bound18x88 six seven) (bound17x88 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x90 (six : SixAt25) (seven : SevenAt29) : ManyGap 90 18 64396151967032536 :=
  advance (k:=15) (by decide) (bound18x89 six seven) (bound17x89 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x91 (six : SixAt25) (seven : SevenAt29) : ManyGap 91 18 68994839404504545 :=
  advance (k:=15) (by decide) (bound18x90 six seven) (bound17x90 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x92 (six : SixAt25) (seven : SevenAt29) : ManyGap 92 18 73292458738991907 :=
  advance (k:=15) (by decide) (bound18x91 six seven) (bound17x91 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x93 (six : SixAt25) (seven : SevenAt29) : ManyGap 93 18 77118052651664043 :=
  advance (k:=15) (by decide) (bound18x92 six seven) (bound17x92 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x94 (six : SixAt25) (seven : SevenAt29) : ManyGap 94 18 80298532087249311 :=
  advance (k:=15) (by decide) (bound18x93 six seven) (bound17x93 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x95 (six : SixAt25) (seven : SevenAt29) : ManyGap 95 18 82681443219675751 :=
  advance (k:=15) (by decide) (bound18x94 six seven) (bound17x94 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x96 (six : SixAt25) (seven : SevenAt29) : ManyGap 96 18 84081441811409131 :=
  advance (k:=15) (by decide) (bound18x95 six seven) (bound17x95 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x97 (six : SixAt25) (seven : SevenAt29) : ManyGap 97 18 84273851938056027 :=
  advance (k:=15) (by decide) (bound18x96 six seven) (bound17x96 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x98 (six : SixAt25) (seven : SevenAt29) : ManyGap 98 18 82987087255573831 :=
  advance (k:=15) (by decide) (bound18x97 six seven) (bound17x97 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x99 (six : SixAt25) (seven : SevenAt29) : ManyGap 99 18 79893755143726527 :=
  improve (k:=15) (by decide) (by decide) (bound18x98 six seven) (bound17x98 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x100 (six : SixAt25) (seven : SevenAt29) : ManyGap 100 18 74685857314146648 :=
  improve (k:=15) (by decide) (by decide) (bound18x99 six seven) (bound17x99 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x101 (six : SixAt25) (seven : SevenAt29) : ManyGap 101 18 68270483171696618 :=
  improve (k:=15) (by decide) (by decide) (bound18x100 six seven) (bound17x100 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x102 (six : SixAt25) (seven : SevenAt29) : ManyGap 102 18 60390387764317303 :=
  improve (k:=15) (by decide) (by decide) (bound18x101 six seven) (range17 six seven 101 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x103 (six : SixAt25) (seven : SevenAt29) : ManyGap 103 18 50738213485422043 :=
  improve (k:=15) (by decide) (by decide) (bound18x102 six seven) (range17 six seven 102 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x104 (six : SixAt25) (seven : SevenAt29) : ManyGap 104 18 38947614401267783 :=
  improve (k:=15) (by decide) (by decide) (bound18x103 six seven) (range17 six seven 103 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 18 24582960938523123 :=
  improve (k:=15) (by decide) (by decide) (bound18x104 six seven) (range17 six seven 104 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 18 7127421526607563 :=
  improve (k:=15) (by decide) (by decide) (bound18x105 six seven) (range17 six seven 105 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound18x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 18 107 :=
  advance (k:=15) (by decide) (bound18x106 six seven) (range17 six seven 106 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range18 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 107, ManyGap n 18 107 :=
  many_up (k:=15) (by decide) (by decide) (bound18x107 six seven)
    (fun j hj => single17 six seven j (by omega))

theorem ready18 (six : SixAt25) (seven : SevenAt29) (hn : 104 ≤ n) :
    ∃ d, ManyGap n 18 d ∧ d ≤ (n-22).choose 16 := by
  by_cases e104 : n = 104
  · subst n
    exact ⟨_,(bound18x104 six seven),by decide +kernel⟩
  by_cases e105 : n = 105
  · subst n
    exact ⟨_,(bound18x105 six seven),by decide +kernel⟩
  by_cases e106 : n = 106
  · subst n
    exact ⟨_,(bound18x106 six seven),by decide +kernel⟩
  have hm : 107 ≤ n := by omega
  exact ⟨_,range18 six seven n hm,
    Nat.le_trans (by decide +kernel : 107 ≤ Nat.choose 85 16)
      (Nat.choose_le_choose 16 (Nat.sub_le_sub_right hm 22))⟩

theorem single18 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 104, Omit n 18 21 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready18 six seven hn
  exact ceiling_of_many (k:=17) (by omega) le_rfl h c

theorem restricted18 (six : SixAt25) (seven : SevenAt29)
    (hn : 104 ≤ n) : MixedResult n 18 := by
  obtain ⟨d,h,c⟩ := ready18 six seven hn
  exact mixed_of_many (k:=17) (by decide) (by omega) le_rfl h c

theorem loss18x100 (six : SixAt25) (seven : SevenAt29) : Margin 100 18 22436002043896872 :=
  margin_of_many (k:=17) (by decide) (bound18x100 six seven) (by decide +kernel) (by decide +kernel)

theorem loss18x101 (six : SixAt25) (seven : SevenAt29) : Margin 101 18 54785867400507002 :=
  margin_of_many (k:=17) (by decide) (bound18x101 six seven) (by decide +kernel) (by decide +kernel)

theorem loss18x102 (six : SixAt25) (seven : SevenAt29) : Margin 102 18 95015828164496547 :=
  margin_of_many (k:=17) (by decide) (bound18x102 six seven) (by decide +kernel) (by decide +kernel)

theorem loss18x103 (six : SixAt25) (seven : SevenAt29) : Margin 103 18 144897963207381452 :=
  margin_of_many (k:=17) (by decide) (bound18x103 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary18 (six : SixAt25) (seven : SevenAt29)
    (hn : 100 ≤ n) : StarResult n 18 := by
  by_cases e100 : n = 100
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss18x100 six seven)
  by_cases e101 : n = 101
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss18x101 six seven)
  by_cases e102 : n = 102
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss18x102 six seven)
  by_cases e103 : n = 103
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss18x103 six seven)
  have hm : 104 ≤ n := by omega
  exact stars_of_mixed (k:=17) (restricted18 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary18
#print axioms Erdos1020.Exterior.restricted18
