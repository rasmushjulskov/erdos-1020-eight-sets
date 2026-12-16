import SliceSum

namespace Erdos1020.Slice
open Finset
set_option maxHeartbeats 3600000
variable {α : Type} [DecidableEq α] {X A B Y : Finset α} {l k m : ℕ}

def joint (m k l t : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (l+1), (t.choose i : ℤ) *
    ∑ j ∈ range (l-i+1), ((k-t).choose j : ℤ) *
      ∑ b ∈ range (l-i-j+1), ((k-t).choose b : ℤ) *
        (((m-t-(k-t)-(k-t)).choose (l-i-j-b) : ℤ) * f (i+j) (i+b))

def single (m k l : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (l+1), (k.choose i : ℤ) * (((m-k).choose (l-i) : ℤ) * f i)

theorem kernel_empty (da : Disjoint X A) (db : Disjoint X B) (l : ℕ) (f : ℕ → ℕ → ℤ) :
    kernel X A B l f = (X.card.choose l : ℤ) * f 0 0 := by
  rw [← card_powersetCard l X, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro u hu
  have sub := (mem_powersetCard.mp hu).1
  rw [disjoint_iff_inter_eq_empty.mp (da.mono_left sub),
    disjoint_iff_inter_eq_empty.mp (db.mono_left sub),card_empty]

theorem column (sx : X.card = m) (sa : A ⊆ X) (ca : A.card = k) (l : ℕ) (f : ℕ → ℤ) :
    ∑ u ∈ X.powersetCard l, f (u ∩ A).card = single m k l f := by
  change kernel X A A l (fun i _ => f i) = _
  rw [kernel_step sa id id (fun z hz => by rw [inter_eq_left.mpr hz]; rfl)
    (fun z hz => by rw [inter_eq_left.mpr hz]; rfl),ca]
  have d := (subset_sdiff.mp (Subset.refl (X \ A))).2
  apply sum_congr rfl
  intro i _
  rw [kernel_empty d d,card_sdiff_of_subset sa,sx,ca]
  simp

theorem two_columns (sx : X.card = m) (sa : A ⊆ X) (ca : A.card = k)
    (sb : B ⊆ X) (cb : B.card = k) (l : ℕ) (f : ℕ → ℕ → ℤ) :
    kernel X A B l f = joint m k l (A ∩ B).card f := by
  let T := A ∩ B
  let U := A \ B
  let V := B \ A
  have at0 : T ⊆ A := inter_subset_left
  have bt : T ⊆ B := inter_subset_right
  have tx : T ⊆ X := at0.trans sa
  have au : U ⊆ A := sdiff_subset
  have bv : V ⊆ B := sdiff_subset
  have ub : Disjoint U B := (subset_sdiff.mp (Subset.refl U)).2
  have va : Disjoint V A := (subset_sdiff.mp (Subset.refl V)).2
  have ux : U ⊆ X \ T := subset_sdiff.mpr ⟨au.trans sa,ub.mono_right bt⟩
  have vx : V ⊆ (X \ T) \ U := subset_sdiff.mpr
    ⟨subset_sdiff.mpr ⟨bv.trans sb,va.mono_right at0⟩,va.mono_right au⟩
  have ucard : U.card = k - T.card := by
    have h := card_inter_add_card_sdiff A B
    unfold U T
    omega
  have vcard : V.card = k - T.card := by
    have h := card_inter_add_card_sdiff B A
    rw [inter_comm] at h
    unfold V T
    omega
  have dx : Disjoint (((X \ T) \ U) \ V) A := by
    apply disjoint_left.mpr
    simp only [T,U,V,mem_sdiff,mem_inter]
    grind
  have dy : Disjoint (((X \ T) \ U) \ V) B := by
    apply disjoint_left.mpr
    simp only [T,U,V,mem_sdiff,mem_inter]
    grind
  have cz : (((X \ T) \ U) \ V).card = m-T.card-(k-T.card)-(k-T.card) := by
    rw [card_sdiff_of_subset vx,card_sdiff_of_subset ux,card_sdiff_of_subset tx,sx,ucard,vcard]
  rw [kernel_step tx id id
    (fun z hz => by rw [inter_eq_left.mpr (hz.trans at0)]; rfl)
    (fun z hz => by rw [inter_eq_left.mpr (hz.trans bt)]; rfl)]
  unfold joint
  refine sum_congr rfl fun i _ => congrArg (fun z : ℤ => (T.card.choose i : ℤ)*z) ?_
  rw [kernel_step ux id (fun _ => 0)
    (fun z hz => by rw [inter_eq_left.mpr (hz.trans au)]; rfl)
    (fun z hz => by rw [disjoint_iff_inter_eq_empty.mp (ub.mono_left hz),card_empty]),ucard]
  refine sum_congr rfl fun j _ => congrArg (fun z : ℤ => ((k-T.card).choose j : ℤ)*z) ?_
  rw [kernel_step vx (fun _ => 0) id
    (fun z hz => by rw [disjoint_iff_inter_eq_empty.mp (va.mono_left hz),card_empty])
    (fun z hz => by rw [inter_eq_left.mpr (hz.trans bv)]; rfl),vcard]
  refine sum_congr rfl fun b _ => congrArg (fun z : ℤ => ((k-T.card).choose b : ℤ)*z) ?_
  rw [kernel_empty dx dy,cz]
  simp [T]

end Erdos1020.Slice
#print axioms Erdos1020.Slice.two_columns
