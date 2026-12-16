import ProjectionGame

/-! A single marked projection bounds an entire sum of averaged memberships. -/
namespace Erdos1020.Block
open Four Finset
variable {n k r m b : ℕ} {F : Family n} {C : Blocks n k}
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
noncomputable section

theorem label_pool {W : Edge n} (sz : W.card = m) :
    ∃ e : Fin m ↪ Fin n, univ.map e = W := by
  let f := (Finset.equivFinOfCardEq sz).symm
  let e : Fin m ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
  refine ⟨e,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact (f i).property
  · intro hx
    obtain ⟨i,eq⟩ := f.surjective ⟨x,hx⟩
    exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩

namespace Sites
variable (s : Sites n)

theorem one_draw (ordered : Monotone C) (g : s.Good C)
    (G : Game F (r+1)) (sz : s.pool.card = m) (lower : Claim m r b)
    {σ : Equiv.Perm (Fin n)} (keep : σ ∈ group C) :
    ∑ a ∈ s.pool.powersetCard r, bit F ((s.lift a).map σ.toEmbedding) ≤ b := by
  obtain ⟨e,he⟩ := label_pool sz
  let V := (univ : Edge m).powersetCard r
  let f (a : Edge m) := (s.lift (a.map e)).map σ.toEmbedding
  let H := V.filter (fun a => f a ∈ F)
  have no : ¬ HasMatching H 4 := by
    rintro ⟨M,sub,num,dis⟩
    let j := (Finset.equivFinOfCardEq num).symm
    let A (i : Fin 4) := (j i).val.map e
    have acts (i : Fin 4) : (s.lift (A i)).map σ.toEmbedding ∈ F :=
      (mem_filter.mp (sub (j i).property)).2
    have inside (i) : A i ⊆ s.pool := by
      rw [← he]
      exact map_subset_map.mpr (subset_univ _)
    have pair (i l) (ne : i ≠ l) : Disjoint (A i) (A l) := by
      have neq : (j i).val ≠ (j l).val := fun h => ne (j.injective (Subtype.ext h))
      exact (disjoint_map _).mpr (dis (j i).property (j l).property neq)
    exact G.free (schedule G.sh G.pos G.uniform _ acts (s.fit ordered g keep A inside pair))
  have cap := lower H (fun a ha => (mem_powersetCard.mp (mem_filter.mp ha).1).2) no
  rw [← he,powersetCard_map,sum_map]
  change ∑ a ∈ V, (if f a ∈ F then (1:ℕ) else 0) ≤ b
  rw [sum_boole,Nat.cast_id]
  exact cap

theorem average (ordered : Monotone C) (g : s.Good C) (G : Game F (r+1))
    (sz : n-4 = m) (lower : Claim m r b) :
    ∑ a ∈ s.pool.powersetCard r, count C F (prof C (s.lift a)) ≤ (group C).card * b := by
  have sm : s.pool.card = m := by
    rw [pool,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,g.four,sz]
  simp_rw [measured,hits]
  rw [sum_comm]
  exact (sum_le_sum (fun σ h => s.one_draw ordered g G sm lower h)).trans
    (by rw [sum_const,smul_eq_mul])

end Sites
end
end Erdos1020.Block
#print axioms Erdos1020.Block.Sites.average
