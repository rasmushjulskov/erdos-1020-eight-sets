import Pivots
import Strict

/-! Two structural implications used by the P-absent proof.
All labels here are zero-based. -/
namespace EMC.Leaves
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def X : Edge := [4,7,8,11,15,19,23,27]
def E0 : Edge := [3,4,5,6,7,8,9,10]
def profile4809 : List Nat := [0,0,0,4,4,0,0,0,0,0,0]

theorem exterior_forces {F : Family} (sh : Shifted F) (ext : Exterior F) : F E0 = true := by
  obtain ⟨a,ma⟩ := List.length_pos_iff_exists_mem.mp ext
  obtain ⟨ha,h⟩ := List.mem_filter.mp ma
  obtain ⟨fa,miss⟩ := Bool.and_eq_true_iff.mp h
  have early := General.first_earlier (n:=33) (by decide) (a:=a) ha
    (by change (!(avoids (first 3) a)) ≠ true; simp [miss])
  apply sh E0 a (by rw [allEdges,mem_picks]; decide +kernel) ⟨ha,fa⟩
  have to_old {a b : Edge} (h : General.Earlier a b) : Earlier a b := by
    induction a generalizing b with
    | nil => cases b <;> exact h
    | cons x xs ih =>
      cases b with
      | nil => exact h
      | cons y ys => exact ⟨h.1,ih h.2⟩
  exact to_old early

theorem exterior_fiber : fiber profile4809 = [E0] := by
  have h := count_product (List.range 11) profile4809 List.nodup_range (by decide +kernel)
  rw [show parts (List.range 11) = points by decide +kernel,
      show profile4809.sum = 8 by decide +kernel,
      show product (List.range 11) profile4809 = 1 by decide +kernel] at h
  have m : E0 ∈ fiber profile4809 := by
    rw [fiber,List.mem_filter,allEdges,mem_picks]
    decide +kernel
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show (fiber profile4809).length = 1 from h)
  rw [ha,List.mem_singleton] at m
  rw [ha,m]

theorem exterior_zero {F : Family} (sh : Shifted F) (ext : Exterior F) :
    missingOn F profile4809 = 0 := by
  simp [missingOn,exterior_fiber,exterior_forces sh ext]

theorem rebuild {a : Edge} (ha : a ∈ allEdges) :
    (List.range 11).flatMap (fun i => a.filter (tag i)) = a := by
  have eq : points.filter (General.mask a) = a :=
    General.image_eq (General.nd_ground 33) (General.sub (r:=8) ha)
      _ (fun x _ => by simp [General.mask])
  have step : (fun i => a.filter (tag i)) = fun i => (group i).filter (General.mask a) := by
    funext i
    have swap : (points.filter (General.mask a)).filter (tag i) =
        (group i).filter (General.mask a) := by
      simp only [group,List.filter_filter,Bool.and_comm]
    rwa [eq] at swap
  rw [step,← List.filter_flatMap,show (List.range 11).flatMap group = points by decide +kernel,eq]

def tailBlocks : List Nat := [4,5,6,7,8,9,10]
def tailCounts : List Nat := [2,1,1,1,1,1,0]
def pool : Edge := [4,5,6] ++ parts tailBlocks
def chosen : Family := restrict (tag 3) 1 (test tailBlocks tailCounts)
def sample := (picks pool 8).filter chosen

theorem sample_size : sample.length = 18432 := by
  have off : ∀ x ∈ parts tailBlocks, tag 3 x = false := by decide +kernel
  have onB : ∀ x ∈ ([4,5,6] : Edge), tag 3 x = true := by decide +kernel
  have inv : ∀ x ∈ ([4,5,6] : Edge), ∀ a,
      test tailBlocks tailCounts (x::a) = test tailBlocks tailCounts a := by
    intro x hx a
    have off' : ∀ x ∈ ([4,5,6] : Edge), ∀ j ∈ tailBlocks, tag j x = false := by decide +kernel
    have eq : counts tailBlocks (x::a) = counts tailBlocks a := by
      apply List.map_congr_left
      intro j hj
      simp [off' x hx j hj]
    rw [test,test,eq]
  have h := section_product [4,5,6] (parts tailBlocks) (tag 3) (test tailBlocks tailCounts)
    onB off inv 1 tailCounts.sum
  rw [count_product tailBlocks tailCounts (by decide +kernel) (by decide +kernel),
    show product tailBlocks tailCounts = 6144 by decide +kernel] at h
  exact h

theorem sample_ok {a : Edge} (ha : a ∈ sample) :
    a ∈ fiber pivot3131 ∧ 3 ∉ a := by
  obtain ⟨ma,hm⟩ := List.mem_filter.mp ha
  obtain ⟨sub,sz⟩ := (mem_picks _ _ _).mp ma
  have off : ∀ x ∈ pool, 4 ≤ x.val := by decide +kernel
  have none : ∀ i, i < 3 → a.filter (tag i) = [] := by
    intro i hi
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have h := off x (sub.subset hx)
    simp [tag,block,show ¬x.val < 3 by omega,show 3 + (x.val - 3) / 4 ≠ i by omega]
  have m : a ∈ allEdges := (mem_picks _ _ _).mpr
    ⟨sub.trans (show pool.Sublist points by decide +kernel),sz⟩
  refine ⟨List.mem_filter.mpr ⟨m,?_⟩,fun h => ?_⟩
  · simp only [chosen,restrict,test,Bool.and_eq_true,beq_iff_eq] at hm
    rw [beq_iff_eq,profile,show List.range 11 = 0::1::2::3::tailBlocks by decide +kernel]
    change (a.filter (tag 0)).length :: (a.filter (tag 1)).length ::
      (a.filter (tag 2)).length :: (a.filter (tag 3)).length :: counts tailBlocks a = pivot3131
    simp only [none 0 (by decide),none 1 (by decide),none 2 (by decide),
      List.length_nil,hm.1]
    exact congrArg (fun l => 0::0::0::1::l) hm.2
  · exact (show (3 : Point) ∉ pool by decide +kernel) (sub.subset h)

theorem pivot_later {a : Edge} (ha : a ∈ fiber pivot3131) (no : 3 ∉ a) : Earlier X a := by
  obtain ⟨ve,pr⟩ := List.mem_filter.mp ha
  have re := rebuild ve
  rw [beq_iff_eq,profile,show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide +kernel] at pr
  simp only [pivot3131,List.map_cons,List.map_nil,List.cons.injEq,and_true] at pr
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := pr
  change (a.filter (tag 0)).length = 0 at a0
  change (a.filter (tag 1)).length = 0 at a1
  change (a.filter (tag 2)).length = 0 at a2
  change (a.filter (tag 10)).length = 0 at a10
  have lower {i : Nat} {x : Point} (h : x ∈ a.filter (tag i)) (hi : 3 ≤ i) :
      4*i ≤ x.val + 9 := by
    have e : block x = i := beq_iff_eq.mp (List.mem_filter.mp h).2
    unfold block at e
    split at e <;> omega
  have one {i : Nat} (h : (a.filter (tag i)).length = 1) (hi : 3 ≤ i) :
      ∃ x, a.filter (tag i) = [x] ∧ 4*i ≤ x.val + 9 ∧ x ∈ a := by
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp h
    have m : x ∈ a.filter (tag i) := by simp [hx]
    exact ⟨x,hx,lower m hi,(List.mem_filter.mp m).1⟩
  obtain ⟨x3,h3,l3,m3⟩ := one a3 (by decide)
  obtain ⟨x5,h5,l5,_⟩ := one a5 (by decide)
  obtain ⟨x6,h6,l6,_⟩ := one a6 (by decide)
  obtain ⟨x7,h7,l7,_⟩ := one a7 (by decide)
  obtain ⟨x8,h8,l8,_⟩ := one a8 (by decide)
  obtain ⟨x9,h9,l9,_⟩ := one a9 (by decide)
  have pair : ∃ u v, a.filter (tag 4) = [u,v] := by
    exact ⟨_,_,List.eq_getElem_of_length_eq_two _ a4⟩
  obtain ⟨u,v,h4⟩ := pair
  have l4 := lower (i:=4) (x:=u) (by simp [h4]) (by decide)
  have uv := List.Pairwise.sublist (List.filter_sublist (p:=tag 4)) (General.sorted_edge (n:=33) (r:=8) ve)
  rw [h4] at uv
  have lt : u.val < v.val := (List.pairwise_cons.mp uv).1 v (by simp)
  have ne : x3.val ≠ 3 := fun e => no ((show x3 = 3 from Fin.ext e) ▸ m3)
  rw [show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide +kernel] at re
  simp only [List.flatMap_cons,List.flatMap_nil,List.eq_nil_of_length_eq_zero a0,
    List.eq_nil_of_length_eq_zero a1,List.eq_nil_of_length_eq_zero a2,
    List.eq_nil_of_length_eq_zero a10,h3,h4,h5,h6,h7,h8,h9,List.nil_append,List.cons_append] at re
  rw [← re]
  simp [X,Earlier]
  omega

theorem low_forces_X {F : Family} (sh : Shifted F) (low : Low F pivot3131 67) :
    F X = true := by
  have nd : sample.Nodup := (picks_nodup (show pool.Nodup by decide +kernel) 8).sublist List.filter_sublist
  apply Classical.byContradiction
  intro nx
  have sub : sample ⊆ ((fiber pivot3131).filter fun a => !(F a)) := by
    intro a ha
    obtain ⟨m,ne⟩ := sample_ok ha
    refine List.mem_filter.mpr ⟨m,?_⟩
    have absent : F a ≠ true := fun fa =>
      nx (sh X a (by rw [allEdges,mem_picks]; decide +kernel)
        ⟨(List.mem_filter.mp m).1,fa⟩ (pivot_later m ne))
    simp [absent]
  have lt : sample.length ≤ missingOn F pivot3131 := nd.length_le_of_subset sub
  rw [sample_size] at lt
  have := (thresholds F).2.2.1.mp low
  omega

end EMC.Leaves
