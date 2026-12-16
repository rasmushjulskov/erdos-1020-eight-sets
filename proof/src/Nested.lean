import NearFour
namespace EMC.FourCover
open Move Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def missCost4 (a : Edge) := if avoids (first 4) a then 1 else 0
theorem miss_mono4 {i j : Point} {a : Edge} (ij : i.val < j.val) (h : up i j a) :
    missCost4 (acted i j a) ≤ missCost4 a := by
  have imp : avoids (first 4) (acted i j a) = true → avoids (first 4) a = true := by
    intro hv
    apply List.all_eq_true.mpr
    intro x hx
    have hm : Move.flip i j x ∈ acted i j a := (mem_action _ _ _ _).mpr (by rw [invol];exact hx)
    have hit := List.all_eq_true.mp hv _ hm
    have xi : x ≠ i := fun e => h.2 (e ▸ hx)
    by_cases xj : x=j
    · subst x
      rw [flip_j] at hit
      simp [first] at hit ⊢
      omega
    · simpa only [Move.flip,xi,xj,↓reduceIte] using hit
  unfold missCost4
  split <;> split <;> first | omega | contradiction | exact False.elim (by apply ‹avoids (first 4) a ≠ true›; exact imp (by assumption))

theorem missScore4 (F : Family) : misses F (first 4) = total allEdges (score F missCost4) := by
  unfold misses card
  rw [← count]
  apply Sampling.congr
  intro a _
  unfold score missCost4
  cases F a <;> simp

theorem compress_misses4 {i j : Point} (ij : i.val < j.val) (F : Family) :
    misses (compress i j F) (first 4) ≤ misses F (first 4) := by
  rw [missScore4,missScore4]
  exact score_le (fun _ _ h => miss_mono4 ij h)

theorem swap_plus (i j : Point) (T : Mask) (x : Point) :
    renameMask i j (plusPoint T x) = plusPoint (renameMask i j T) (Move.flip i j x) := by
  funext y
  have eq : Move.flip i j y = x ↔ y = Move.flip i j x :=
    ⟨fun h => by rw [← h,invol],fun h => by rw [h,invol]⟩
  simp [renameMask,plusPoint,eq]

theorem normalize_nested {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    (T : Mask) (ht : maskSize T = 4) (x : Point) (hx : T x ≠ true) :
    ∃ G, NoFour G ∧ ¬Covered G ∧ card G = card F ∧ misses G (first 4) = misses F T ∧
      misses G (first 5) = misses F (plusPoint T x) := by
  let P := fun S : Mask => maskSize S = maskSize T ∧
    ∃ G y, NoFour G ∧ ¬Covered G ∧ S y ≠ true ∧ card G = card F ∧ misses G S = misses F T ∧
      misses G (plusPoint S y) = misses F (plusPoint T x)
  obtain ⟨S,⟨hs,G,y,ng,cg,ny,sz,mg,mg5⟩,minimal⟩ :=
    minimize P (fun S => mass (points.filter S)) T ⟨rfl,F,x,nf,nc,hx,rfl,rfl,rfl⟩
  by_cases same : S = first 4
  · subst S
    have eq : renameMask y 4 (first 4) = first 4 := by
      funext a
      have hy : first 4 y = false := Bool.eq_false_iff.mpr ny
      have h4 : first 4 4 = false := by decide
      by_cases ay : a = y
      · subst a; rw [renameMask,flip_i,h4,hy]
      by_cases af : a = 4
      · subst a; rw [renameMask,flip_j,h4,hy]
      simp only [renameMask,Move.flip,ay,af,↓reduceIte]
    have eq5 : plusPoint (first 4) 4 = first 5 := by
      apply funext
      decide +kernel
    refine ⟨_,relabel_free y 4 ng,fun h => cg (covered_rename y 4 h),
      (relabel_size y 4 G).trans sz,?_,?_⟩
    · have h := relabel_misses y 4 G (first 4)
      rw [eq] at h
      exact h.trans mg
    · have h := relabel_misses y 4 G (plusPoint (first 4) y)
      rw [swap_plus,eq,flip_i,eq5] at h
      exact h.trans mg5
  have size : maskSize T = maskSize (first 4) := ht.trans (by decide +kernel)
  obtain ⟨i,hi,si⟩ := outside (hs.trans size).symm (Ne.symm same)
  obtain ⟨j,sj,hj⟩ := outside (hs.trans size) same
  simp [first] at hi hj
  have upm : up i j (points.filter S) :=
    ⟨List.mem_filter.mpr ⟨point_mem j,sj⟩,fun h => si (List.mem_filter.mp h).2⟩
  have lt := flip_mass (nd_points.sublist List.filter_sublist)
    (show i.val < j.val by omega) upm
  rw [moved_mask] at lt
  have z : P (renameMask i j S) := by
    refine ⟨(mask_size i j S).trans hs,_,Move.flip i j y,relabel_free i j ng,
      fun h => cg (covered_rename i j h),by simpa only [renameMask,invol] using ny,
      (relabel_size i j G).trans sz,(relabel_misses i j G S).trans mg,?_⟩
    rw [← swap_plus,relabel_misses]
    exact mg5
  exact False.elim (Nat.not_lt_of_le (minimal _ z) lt)

theorem mixed {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    (T : Mask) (ht : maskSize T = 4) (x : Point) (hx : T x ≠ true) :
    11*card F + 317154 ≤ 11*8031231 + 4*misses F T + 7*misses F (plusPoint T x) := by
  obtain ⟨B,nb,cb,sb,b4,b5⟩ := normalize_nested nf nc T ht x hx
  let P := fun G : Family => NoFour G ∧ ¬Covered G ∧ card G = card F ∧
    misses G (first 4) ≤ misses F T ∧ misses G (first 5) ≤ misses F (plusPoint T x)
  have start : P B := ⟨nb,cb,sb,Nat.le_of_eq b4,Nat.le_of_eq b5⟩
  obtain ⟨G,⟨ng,cg,sg,m4,m5⟩,minimal⟩ := minimize P energy B start
  by_cases q : ∃ i j : Point, i.val < j.val ∧ Covered (compress i j G)
  · obtain ⟨i,j,_,cov⟩ := q
    obtain ⟨S,hs,cs⟩ := blocked cg cov
    have := four_gain ng cg hs cs
    omega
  · have cl : Closed G 0 := by
      intro i j _ lt a ma upa
      apply Classical.byContradiction
      intro lack
      have z : P (compress i j G) := ⟨compress_free i j ng,fun h => q ⟨i,j,lt,h⟩,
        (compress_size i j G).trans sg,Nat.le_trans (compress_misses4 lt G) m4,
        Nat.le_trans (compress_misses lt G) m5⟩
      exact Nat.not_lt_of_le (minimal _ z) (lighter lt ma upa lack)
    have ext : 0 < misses G (first 3) := Nat.pos_of_ne_zero
      (fun z => cg ⟨first 3,by decide +kernel,(miss_zero G _).mp z⟩)
    have := shifted_mixed (stable cl) ng ext
    omega

theorem exact_nested {F : Family} (nf : NoFour F) (T : Mask)
    (ht : maskSize T = 4) (x : Point) (hx : T x ≠ true)
    (near : 4*misses F T + 7*misses F (plusPoint T x) ≤ 317153) :
    card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) := by
  by_cases c : Covered F
  · exact covered_case c
  have h := mixed nf c T ht x hx
  exact ⟨by omega,fun _ => by omega,full_card⟩

end EMC.FourCover
