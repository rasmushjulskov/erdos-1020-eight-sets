import StripProfiles
import Secciones
import Mathlib.Tactic.FinCases

/-! Average a packing of three single-centre sets and a forced exterior.
Every permutation inside each of the four blocks produces the same
linear inequality on the numbers of missing sets. -/
namespace Erdos1020.Block
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n r s a u : ℕ} {F W : Family n} {A B C E : Edge n}

def grid (n r a u : ℕ) (x : Fin n) : Fin 4 :=
  if x.val < 3 then 0 else if x.val < 3+a then 1 else if x.val < 3+r+u then 2 else 3

theorem grid_one (x : Fin n) : grid n r a u x = 1 ↔ x ∈ strip n (3+a) := by
  rw [strip_mem]
  unfold grid
  split_ifs <;> simp <;> omega
theorem grid_zero (x : Fin n) : grid n r a u x = 0 ↔ x ∈ segment n 3 := by
  rw [segment_mem]
  unfold grid
  split_ifs <;> simp <;> omega

theorem grid_middle (le : a ≤ r) (x : Fin n) :
    (grid n r a u x = 1 ∨ grid n r a u x = 2) ↔ x ∈ strip n (3+r+u) := by
  rw [strip_mem]
  unfold grid
  split_ifs <;> simp <;> omega

theorem fixed_exterior (le : a ≤ r) (full : Filled F r a u)
    (lo : strip n (3+a) ⊆ E) (hi : E ⊆ strip n (3+r+u)) (sz : E.card = r)
    {σ : Equiv.Perm (Fin n)} (keep : σ ∈ group (grid n r a u)) :
    E.map σ.toEmbedding ∈ F := by
  have g := (group_mem _).mp keep
  apply full
  · intro x hx
    apply mem_map.mpr
    refine ⟨σ.symm x,lo ?_,σ.apply_symm_apply x⟩
    rw [← grid_one (r:=r) (u:=u),← g,Equiv.apply_symm_apply,grid_one]
    exact hx
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    change σ y ∈ strip n (3+r+u)
    rw [← grid_middle (a:=a) le,g,grid_middle le]
    exact hi hy
  · rwa [card_map]

theorem fixed_meet {σ : Equiv.Perm (Fin n)} (keep : σ ∈ group (grid n s a u))
    (h : A ∈ meetFamily (segment n 3) r) :
    A.map σ.toEmbedding ∈ meetFamily (segment n 3) r := by
  obtain ⟨sz,c⟩ := meet_mem.mp h
  refine meet_mem.mpr ⟨by rwa [card_map],?_⟩
  intro dis
  apply c
  apply disjoint_left.mpr
  intro x hx mem
  apply disjoint_left.mp dis (mem_map.mpr ⟨x,hx,rfl⟩)
  change σ x ∈ segment n 3
  rw [← grid_zero (r:=s) (a:=a) (u:=u),(group_mem _).mp keep,grid_zero]
  exact mem

def holes (F : Family n) (r : ℕ) : Family n := meetFamily (segment n 3) r \ F

def slot (r s a u : ℕ) (A : Edge n) (p : Profile 4) : Prop :=
  A ∈ meetFamily (segment n 3) r ∧ prof (grid n s a u) A = p

def legalRow (r s a u : ℕ) (p q t : Profile 4) (E A B C : Edge n) : Prop :=
  strip n (3+a) ⊆ E ∧ E ⊆ strip n (3+s+u) ∧ E.card = s ∧
  slot r s a u A p ∧ slot r s a u B q ∧ slot r s a u C t ∧
  Disjoint E A ∧ Disjoint E B ∧ Disjoint E C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

theorem avoid_three (bl : Four.Blocks F E) (ma : A ∈ F) (mb : B ∈ F) (mc : C ∈ F)
    (ea : Disjoint E A) (eb : Disjoint E B) (ec : Disjoint E C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) : False := by
  let v : Fin 3 → Edge n := Fin.cons A (Fin.cons B (fun _ => C))
  apply bl v
  · intro i
    fin_cases i <;> first | exact ea | exact eb | exact ec
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact ab | exact ac | exact bc | exact ab.symm | exact ac.symm | exact bc.symm
  · intro i
    fin_cases i <;> first | exact ma | exact mb | exact mc

theorem strip_row (bl : ∀ e ∈ W, Four.Blocks F e) (le : a ≤ s) (full : Filled W s a u)
    {p q t : Profile 4} (E A B C : Edge n) (h : legalRow r s a u p q t E A B C) :
    (group (grid n s a u)).card ≤
    count (grid n s a u) (holes F r) p + count (grid n s a u) (holes F r) q +
    count (grid n s a u) (holes F r) t := by
  obtain ⟨lo,hi,sz,⟨ma,pa⟩,⟨mb,pb⟩,⟨mc,pc⟩,ea,eb,ec,ab,ac,bc⟩ := h
  rw [← pa,← pb,← pc,measured,measured,measured,hits,hits,hits,← sum_add_distrib,
    ← sum_add_distrib]
  let g := group (grid n s a u)
  change g.card ≤ _
  rw [show g.card = ∑ _σ ∈ g, (1:ℕ) by simp]
  apply sum_le_sum
  intro σ keep
  have em := fixed_exterior le full lo hi sz keep
  have missing : A.map σ.toEmbedding ∈ holes F r ∨ B.map σ.toEmbedding ∈ holes F r ∨
      C.map σ.toEmbedding ∈ holes F r := by
    by_contra! no
    have present {X : Edge n} (mx : X ∈ meetFamily (segment n 3) r)
        (abs : X.map σ.toEmbedding ∉ holes F r) : X.map σ.toEmbedding ∈ F := by
      by_contra neg
      exact abs (mem_sdiff.mpr ⟨fixed_meet keep mx,neg⟩)
    exact avoid_three (bl _ em)
      (present ma no.1) (present mb no.2.1) (present mc no.2.2)
      ((disjoint_map _).mpr ea) ((disjoint_map _).mpr eb) ((disjoint_map _).mpr ec)
      ((disjoint_map _).mpr ab) ((disjoint_map _).mpr ac) ((disjoint_map _).mpr bc)
  simp only [bit]
  rcases missing with d|d|d <;> rw [ite_eq_left d] <;> omega

end Erdos1020.Block
#print axioms Erdos1020.Block.strip_row
