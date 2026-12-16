import ProfileCount

/-! Average over all permutations preserving block labels. Two sets
with the same profile have identical counts of successful permutations. -/
namespace Erdos1020.Block
open Four Finset
variable {n k r : ℕ} (C : Blocks n k)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
noncomputable section

def paint (A : Edge n) (x : Fin n) : Fin k × Bool := (C x,decide (x ∈ A))

theorem same_fibers {A B : Edge n} (e : prof C A = prof C B) (t : Fin k × Bool) :
    Fintype.card {x // paint C A x = t} = Fintype.card {x // paint C B x = t} := by
  rw [Fintype.card_subtype,Fintype.card_subtype]
  obtain ⟨i,b⟩ := t
  cases b
  · have eq (S : Edge n) :
        univ.filter (fun x => paint C S x = (i,false)) = part C (univ \ S) i := by
      ext
      simp [paint,part,and_comm]
    rw [eq,eq]
    change prof C (univ \ A) i = prof C (univ \ B) i
    rw [prof_sdiff C (subset_univ _),prof_sdiff C (subset_univ _),e]
  · have eq (S : Edge n) :
        univ.filter (fun x => paint C S x = (i,true)) = part C S i := by
      ext
      simp [paint,part,and_comm]
    rw [eq,eq]
    exact congrFun e i

theorem conjugate {A B : Edge n} (e : prof C A = prof C B) :
    ∃ σ : Equiv.Perm (Fin n), (∀ x, C (σ x) = C x) ∧ A.map σ.toEmbedding = B := by
  let h (t : Fin k × Bool) : {x // paint C A x = t} ≃ {x // paint C B x = t} :=
    Fintype.equivOfCardEq (same_fibers C e t)
  let σ : Equiv.Perm (Fin n) := (Equiv.sigmaFiberEquiv (paint C A)).symm.trans
    ((Equiv.sigmaCongrRight h).trans (Equiv.sigmaFiberEquiv (paint C B)))
  have key (x : Fin n) : paint C B (σ x) = paint C A x :=
    (h (paint C A x) ⟨x,rfl⟩).property
  refine ⟨σ,fun x => congrArg Prod.fst (key x),?_⟩
  ext y
  obtain ⟨x,rfl⟩ := σ.surjective y
  have b : σ x ∈ B ↔ x ∈ A := by simpa [paint] using congrArg Prod.snd (key x)
  rw [b]
  exact mem_map' _

def group (C : Blocks n k) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun σ => ∀ x, C (σ x) = C x)

theorem group_mem {σ : Equiv.Perm (Fin n)} :
    σ ∈ group C ↔ ∀ x, C (σ x) = C x := by simp [group]

theorem group_pos : 0 < (group C).card :=
  card_pos.mpr ⟨Equiv.refl _,(group_mem C).mpr (fun _ => rfl)⟩

def hits (F : Family n) (A : Edge n) := ∑ σ ∈ group C, bit F (A.map σ.toEmbedding)

theorem hits_eq (F : Family n) {A B : Edge n} (e : prof C A = prof C B) :
    hits C F A = hits C F B := by
  obtain ⟨ρ,p,rfl⟩ := conjugate C e
  unfold hits
  refine sum_bij' (fun σ _ => ρ.symm.trans σ) (fun σ _ => ρ.trans σ) ?_ ?_ ?_ ?_ ?_
  · intro σ h
    apply (group_mem C).mpr
    intro x
    rw [Equiv.trans_apply,(group_mem C).mp h,← p (ρ.symm x),Equiv.apply_symm_apply]
  · intro σ h
    apply (group_mem C).mpr
    intro x
    rw [Equiv.trans_apply,(group_mem C).mp h,p]
  · intro σ _
    ext x; simp
  · intro σ _
    ext x; simp
  · intro σ _
    rw [map_map,← Equiv.trans_toEmbedding]
    have h : ρ.trans (ρ.symm.trans σ) = σ := by ext x; simp
    rw [h]

def count (F : Family n) (p : Profile k) : ℕ := by
  classical
  exact if h : ∃ A, prof C A = p then hits C F h.choose else 0

theorem measured (F : Family n) (A : Edge n) : count C F (prof C A) = hits C F A := by
  have e : ∃ B, prof C B = prof C A := ⟨A,rfl⟩
  rw [count,dite_eq_left e]
  exact hits_eq _ _ e.choose_spec

theorem bounded (F : Family n) (p : Profile k) : count C F p ≤ (group C).card := by
  unfold count
  split
  · next h =>
    unfold hits
    simpa using sum_le_sum (s:=group C) (f:=fun σ => bit F (h.choose.map σ.toEmbedding))
      (g:=fun _ => (1:ℕ)) (by intro σ _; unfold bit; split <;> omega)
  · omega

theorem total_count {F : Family n} (u : ∀ a ∈ F, a.card = r) :
    ∑ p ∈ plans k r, volume (prof C univ) p * count C F p = (group C).card * F.card := by
  rw [← by_profile C univ (count C F)]
  simp_rw [measured,hits]
  rw [sum_comm]
  exact sum_const_nat (fun σ _ => census F u σ)

end
end Erdos1020.Block
#print axioms Erdos1020.Block.total_count
