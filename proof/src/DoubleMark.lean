import ThreeColors
import ExteriorStep

/-!
Pack one unmarked petal and two petals carrying *different* marked points.
The cyclic choices of which centre takes the long petal account for each
of the three lists once. Permutation averaging compares the lists of
different lengths without any independence assumption.
-/
namespace Erdos1020.Exterior
open Finset Four Four.Next
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n t k : ℕ} {K E : Edge n} {F : Family n}

/-- A weighted three-colour packing with lengths k+1, k and k. -/
theorem uneven (room : 3*(k+1) ≤ n) (A B C : Family n)
    (ua : ∀ a ∈ A, a.card = k+1) (ub : ∀ b ∈ B, b.card = k) (uc : ∀ c ∈ C, c.card = k)
    (hit : ∀ a b c : Edge n, a.card = k+1 → b.card = k → c.card = k →
      Disjoint a b → Disjoint a c → Disjoint b c → a ∈ A ∨ b ∈ B ∨ c ∈ C) :
    n.choose (k+1) * n.choose k ≤
      n.choose k * A.card + n.choose (k+1) * B.card + n.choose (k+1) * C.card := by
  obtain ⟨a,u,v,ka,ku,kv,au,av,uv⟩ := FourBounds.three_sets room
  obtain ⟨b,bu,kb⟩ := exists_subset_card_eq (show k ≤ u.card by omega)
  obtain ⟨c,cv,kc⟩ := exists_subset_card_eq (show k ≤ v.card by omega)
  let G := Equiv.Perm (Fin n)
  have count : Fintype.card G ≤ visits A a + visits B b + visits C c := by
    unfold visits
    rw [← sum_add_distrib,← sum_add_distrib]
    apply le_trans (b:=∑ _ : G, (1:ℕ)) (by simp)
    apply sum_le_sum
    intro σ _
    have h := hit (a.map σ.toEmbedding) (b.map σ.toEmbedding) (c.map σ.toEmbedding)
      (by rwa [card_map]) (by rwa [card_map]) (by rwa [card_map])
      ((disjoint_map _).mpr (au.mono_right bu)) ((disjoint_map _).mpr (av.mono_right cv))
      ((disjoint_map _).mpr (uv.mono bu cv))
    simp only [bit]
    rcases h with ha|hb|hc
    · rw [ite_eq_left ha]; omega
    · rw [ite_eq_left hb]; omega
    · rw [ite_eq_left hc]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card G from Fintype.card_pos)
  unfold G at *
  linarith only [Nat.mul_le_mul_right (n.choose (k+1)*n.choose k) count,
    congrArg (fun z : ℕ => n.choose k * z) (total_visits A ua ka),
    congrArg (fun z : ℕ => n.choose (k+1) * z) (total_visits B ub kb),
    congrArg (fun z : ℕ => n.choose (k+1) * z) (total_visits C uc kc)]

theorem blocked (bl : Blocks F E) {a b c : Edge n}
    (da : Disjoint E a) (db : Disjoint E b) (dc : Disjoint E c)
    (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c) :
    a ∉ F ∨ b ∉ F ∨ c ∉ F := by
  let v (i : Fin 3) := if i=0 then a else if i=1 then b else c
  have cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have away (i : Fin 3) : Disjoint E (v i) := by
    rcases cases i with rfl|rfl|rfl
    · exact da
    · exact db
    · exact dc
  have sep (i j : Fin 3) (ne : i ≠ j) : Disjoint (v i) (v j) := by
    rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact ab | exact ac | exact bc | exact ab.symm |
        exact ac.symm | exact bc.symm
  obtain ⟨i,no⟩ := not_forall.mp (bl v away sep)
  rcases cases i with rfl|rfl|rfl
  · exact Or.inl no
  · exact Or.inr (Or.inl no)
  · exact Or.inr (Or.inr no)

variable {x y : Fin n}

theorem one_rotation (d : Chart K t) (cap : 3*(k+1) ≤ t) (cut : E ⊆ K)
    (bl : Blocks F E) (hx : x ∈ K) (hy : y ∈ K) (nx : x ∉ E) (ny : y ∉ E)
    (ne : x ≠ y) (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    t.choose (k+1)*t.choose k ≤ t.choose k * (d.holes F ∅ (k+1) i).card +
      t.choose (k+1) * (d.holes F {x} k j).card + t.choose (k+1) * (d.holes F {y} k l).card := by
  apply uneven cap _ _ _ (d.hcard _ _ _ _) (d.hcard _ _ _ _) (d.hcard _ _ _ _)
  intro a b c ha hb hc ab ac bc
  have u := blocked (a:=d.petal i a) (b:=insert x (d.petal j b)) (c:=insert y (d.petal l c)) bl
    ((d.dk _ _).mono_left cut)
    (disjoint_insert_right.mpr ⟨nx,(d.dk _ _).mono_left cut⟩)
    (disjoint_insert_right.mpr ⟨ny,(d.dk _ _).mono_left cut⟩)
    (disjoint_insert_right.mpr ⟨disjoint_left.mp (d.dk i a) hx,d.petals ij ab⟩)
    (disjoint_insert_right.mpr ⟨disjoint_left.mp (d.dk i a) hy,d.petals il ac⟩)
    (disjoint_insert_left.mpr ⟨fun h => disjoint_left.mp (d.dk l c) hx
      ((mem_insert.mp h).resolve_left ne),
      disjoint_insert_right.mpr ⟨disjoint_left.mp (d.dk j b) hy,d.petals jl bc⟩⟩)
  simpa only [d.hmem,ha,hb,hc,true_and,empty_union,singleton_union] using u

theorem two_marks (d : Chart K t) (cap : 3*(k+1) ≤ t) (cut : E ⊆ K)
    (bl : Blocks F E) (hx : x ∈ K) (hy : y ∈ K) (nx : x ∉ E) (ny : y ∉ E)
    (ne : x ≠ y) :
    3 * t.choose (k+1)*t.choose k ≤ t.choose k * (d.group F ∅ (k+1)).card +
      t.choose (k+1) * ((d.group F {x} k).card + (d.group F {y} k).card) := by
  rw [d.gcard (empty_subset _),d.gcard (singleton_subset_iff.mpr hx),
    d.gcard (singleton_subset_iff.mpr hy),Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three]
  have h := one_rotation d cap cut bl hx hy nx ny ne
  linarith only [h 0 1 2 (by decide) (by decide) (by decide),
    h 1 2 0 (by decide) (by decide) (by decide),h 2 0 1 (by decide) (by decide) (by decide)]

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.two_marks
