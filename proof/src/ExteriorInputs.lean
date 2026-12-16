import MarkedStep
import Cierre20
import TeoremaHM
import CountingResults
import FourBounds

/-! Initial values and a criterion for the sharp restricted result. -/
namespace Erdos1020.Exterior
open Finset Four Four.Next Erdos1020Proof
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n k r d m : ℕ} {F : Family n}

theorem ceiling_of_many (hn : 4*(k+1) ≤ n) (start : m ≤ n)
    (bound : ManyGap n (k+1) d) (room : d ≤ (m-(k+1+4)).choose (k+1-2)) :
    Omit n (k+1) (k+1+3) 1 := by
  apply single_or_many hn bound _ le_rfl
  have t := room.trans (Nat.choose_le_choose _ (Nat.sub_le_sub_right start (k+1+4)))
  omega

theorem form_of_many (hr : 3 ≤ k+1) (hn : 4*(k+1)+1 ≤ n) (start : m ≤ n)
    (bound : ManyGap n (k+1) d) (room : d ≤ (m-(k+1+4)).choose (k+1-2)) :
    ShiftedMixed n (k+1) := by
  intro F G ext high
  apply G.single_outside hr hn ext _ high
  by_contra! h
  have t := room.trans (Nat.choose_le_choose _ (Nat.sub_le_sub_right start (k+1+4)))
  have v := bound _ G h
  unfold penalty at v
  omega

theorem no_cover (large : LargeCover F) :
    ∀ T : Edge n, T.card = 3 → ∃ a ∈ F, Disjoint a T := by
  intro T eq
  by_contra no
  exact large T eq.le (fun a ha dis => no ⟨a,ha,dis⟩)

theorem large_iff_no_cover (hn : 3 ≤ n) :
    LargeCover F ↔ ∀ T : Edge n, T.card = 3 → ∃ a ∈ F, Disjoint a T := by
  refine ⟨no_cover,?_⟩
  intro misses
  by_contra neg
  obtain ⟨T,eq,hit⟩ := (Four.large_iff hn).mp neg
  obtain ⟨A,hA,h⟩ := misses T eq
  exact hit A hA h

theorem four : ∀ n ≥ 20, ManyGap n 4 67 := by
  refine many_up (k:=1) (by decide) (by decide) ?_ (fun j hj => first_3 j (by omega))
  intro F G two
  change F.card + penalty 20 4 ≤ star 20 4 + 67
  have h := first_4 20 le_rfl _ G (card_pos.mp (by omega))
  change F.card + Nat.choose 13 3 ≤ star 20 4 + 1 at h
  rw [show Nat.choose 13 3 = 286 by decide +kernel] at h
  rw [show penalty 20 4 = 352 by decide +kernel]
  omega

theorem five_start : ManyGap 21 5 935 := by
  intro F G _
  exact Nat.add_le_add (FourBounds.tail5 21 le_rfl _ G.uniform G.free) (by decide +kernel)

theorem six_start (six : SixAt25) : ManyGap 25 6 4193 := by
  intro F G h
  have large := (G.has_core (by decide) (card_pos.mp (by omega))).large (by decide)
  have ub : F.card ≤ 100947 := six.2 ⟨F,G.uniform,
    (Eight.overlap_iff (by decide) G.uniform).mpr G.free,Eight.cover_iff.mpr large,rfl⟩
  exact (Nat.add_le_add_right ub _).trans (by decide +kernel)

theorem seven_start (six : SixAt25) (seven : SevenAt29) : ManyGap 29 7 35700 := by
  intro F G _
  exact Nat.add_le_add (FourBounds.tail7 six seven 29 le_rfl _ G.uniform G.free) (by decide +kernel)

theorem eight_start (six : SixAt25) (seven : SevenAt29) : ManyGap 33 8 224334 := by
  intro F G h
  have large := (G.has_core (by decide) (card_pos.mp (by omega))).large (by decide)
  have ranks := lower six seven
  have ub := Eight.critical_no_cover ranks.1 ranks.2 G.uniform G.free (no_cover large)
  exact (Nat.add_le_add_right ub _).trans (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.form_of_many
#print axioms Erdos1020.Exterior.four
#print axioms Erdos1020.Exterior.eight_start
