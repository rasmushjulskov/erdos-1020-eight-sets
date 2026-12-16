import CountingResults

/-! An explicit obstruction to extending the enumeration too far.
Choose a triple T, a special point x in it and an eight-set E outside it.
Keep all sets meeting T except for sets meeting T only in x and missing E.
Add E.  The part of this family missing T minus x is intersecting. -/
namespace Erdos1020.Eight.Example
open EMC.U.Projection.Concrete.FromFinset Finset
variable {n : ℕ} {x : Fin n} {T E a b : Finset (Fin n)}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def row (x : Fin n) (T E : Finset (Fin n)) :=
  ((univ \ (T ∪ E)).powersetCard 7).image (fun b => insert x b)

def family (x : Fin n) (T E : Finset (Fin n)) := insert E (star T \ row x T E)

theorem avoid (hx : x ∈ T) (hb : b ∈ (univ \ (T ∪ E)).powersetCard 7) : x ∉ b :=
  fun h => (mem_sdiff.mp ((mem_powersetCard.mp hb).1 h)).2 (mem_union_left _ hx)

theorem row_size (hx : x ∈ T) (ht : T.card = 3) (he : E.card = 8) (de : Disjoint T E) :
    (row x T E).card = (n-11).choose 7 := by
  unfold row
  rw [card_image_iff.mpr _,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,card_union_of_disjoint de,ht,he]
  · intro a ha b hb eq
    have e := congrArg (fun s : Finset (Fin n) => s.erase x) eq
    simpa only [erase_insert (avoid hx ha),erase_insert (avoid hx hb)] using e

theorem row_in_star (hx : x ∈ T) : row x T E ⊆ star T := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  refine mem_star.mpr ⟨?_,fun d => disjoint_left.mp d (mem_insert_self _ _) hx⟩
  rw [card_insert_of_notMem (avoid hx hb),(mem_powersetCard.mp hb).2]

theorem size (hx : x ∈ T) (ht : T.card = 3) (he : E.card = 8) (de : Disjoint T E) :
    (family x T E).card + (n-11).choose 7 = starSize n + 1 := by
  have sub : row x T E ⊆ star T := row_in_star hx
  have ext : E ∉ star T \ row x T E :=
    fun h => (mem_star.mp (mem_sdiff.mp h).1).2 de.symm
  have h := card_sdiff_add_card_eq_card sub
  rw [row_size hx ht he de,size_star ht] at h
  rw [family,card_insert_of_notMem ext]
  omega

theorem uniform (he : E.card = 8) : ∀ a ∈ family x T E, a.card = 8 := by
  intro a ha
  rcases mem_insert.mp ha with rfl|h
  · exact he
  exact (mem_star.mp (mem_sdiff.mp h).1).1

def marked (x : Fin n) (E a : Finset (Fin n)) := a = E ∨ (x ∈ a ∧ ¬ Disjoint a E)

theorem mark_intersects (he : E.card = 8) (ma : marked x E a) (mb : marked x E b) :
    ¬ Disjoint a b := by
  have pos : 0 < E.card := by omega
  rcases ma with rfl|ha <;> rcases mb with rfl|hb
  · obtain ⟨i,hi⟩ := card_pos.mp pos
    exact fun d => disjoint_left.mp d hi hi
  · exact fun d => hb.2 d.symm
  · exact ha.2
  · exact fun d => disjoint_left.mp d ha.1 hb.1

theorem color (hx : x ∈ T) (ha : a ∈ family x T E) :
    ∃ i ∈ T, (i = x ∧ marked x E a) ∨ (i ≠ x ∧ i ∈ a) := by
  rcases mem_insert.mp ha with h|h
  · exact ⟨x,hx,Or.inl ⟨rfl,Or.inl h⟩⟩
  obtain ⟨hs,hn⟩ := mem_sdiff.mp h
  obtain ⟨u,hit⟩ := mem_star.mp hs
  by_cases good : ∃ i ∈ T, i ≠ x ∧ i ∈ a
  · obtain ⟨i,hi,g⟩ := good
    exact ⟨i,hi,Or.inr g⟩
  obtain ⟨y,ya,yt⟩ := Finset.not_disjoint_iff.mp hit
  have eq : y = x := Classical.byContradiction fun ne => good ⟨y,yt,ne,ya⟩
  subst y
  refine ⟨x,hx,Or.inl ⟨rfl,Or.inr ⟨ya,?_⟩⟩⟩
  intro dis
  apply hn
  refine mem_image.mpr ⟨a.erase x,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase ya⟩
  · intro z hz
    obtain ⟨ne,az⟩ := mem_erase.mp hz
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim
      (fun zt => good ⟨z,zt,ne,az⟩) (disjoint_left.mp dis az)⟩
  · rw [card_erase_of_mem ya,u]

theorem free (hx : x ∈ T) (ht : T.card = 3) (he : E.card = 8) :
    ¬ (family x T E).HasHypergraphMatching 4 := by
  apply (matching_iff (uniform he)).mp
  intro g hg
  have wit (i : Fin 4) := color hx (hg i)
  let p := fun i => Classical.choose (wit i)
  have spec (i : Fin 4) : p i ∈ T ∧
      ((p i = x ∧ marked x E (g i)) ∨ (p i ≠ x ∧ p i ∈ g i)) := Classical.choose_spec (wit i)
  by_contra no
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have d : Disjoint (g i) (g j) :=
      disjoint_left.mpr fun {z} hi hj => no ⟨i,j,ne,z,hi,hj⟩
    have w := (spec i).2
    rw [eq] at w
    rcases w with hi|hi <;> rcases (spec j).2 with hj|hj
    · exact mark_intersects he hi.2 hj.2 d
    · exact hj.1 hi.1
    · exact hi.1 hj.1
    · exact disjoint_left.mp d hi.2 hj.2
  have sub : univ.image p ⊆ T := by
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (spec j).1
  have impossible := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,ht] at impossible
  omega

end Erdos1020.Eight.Example
#print axioms Erdos1020.Eight.Example.size
#print axioms Erdos1020.Eight.Example.free
