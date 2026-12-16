import Scatter
import Fallback
namespace EMC.U.Projection.Scatter
open Sampling Coupling
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {n r : Nat} {C : Cert}
/-- Keep the full Cartesian product abstract during unification. -/
theorem witness : ∃ xs : List Layout, xs = draws := ⟨draws,rfl⟩
noncomputable def layouts := Classical.choose witness
theorem layouts_eq : layouts = draws := Classical.choose_spec witness

theorem sampler {k : Nat} {u : Pattern} (h : u ∈ options (plan k)) (f : Edge → Nat) :
    total layouts (fun a => f (out a u)) = mult (plan k) * total (bucket k) f := by
  rw [layouts_eq]
  exact uniform h f
theorem size_layouts {k : Nat} {u : Pattern} (h : u ∈ options (plan k)) :
    layouts.length = mult (plan k) * (bucket k).length :=
  (congrArg List.length layouts_eq).trans (times h)
theorem inside {k : Nat} {u : Pattern} (h : u ∈ options (plan k))
    {a : Layout} (ha : a ∈ layouts) : out a u ∈ bucket k :=
  member h (layouts_eq ▸ ha)
theorem nonempty : 0 < layouts.length := by rw [layouts_eq]; exact pos

abbrev Shuffle := { a : Layout // a ∈ layouts }

/-- There is one pattern per smaller input. It can select marked slots,
unmarked slots and last positions, and can leave out deleted ones. -/
structure Recipe (C : Cert) (n r : Nat) where
  tag : Small n → Nat
  pick : Small n → Pattern
  valid : ∀ u ∈ ground n r, tag u ∈ C.columns.flatten
  pattern : ∀ u ∈ ground n r, pick u ∈ options (plan (key (tag u)))
  /-- Enumerate inputs in the physical order appropriate to each layout.
  This permits permuting the unreserved labels when a block is split. -/
  rename : Shuffle → Small n → Small n
  reorder : ∀ a, ((ground n r).map (rename a)).Perm (ground n r)
  budget : Shuffle → Allocation n
  trace : ∀ a : Shuffle, ∀ u ∈ ground n r, TraceOK (budget a) u (out a.val (pick (rename a u)))

def freq (R : Recipe C n r) (c : Nat) :=
  ((ground n r).filter (fun u => decide (key (R.tag u) = key c))).length
def terms (R : Recipe C n r) := C.columns.flatten.map (fun c => Term.mk c (freq R c))

theorem cover {t j ub} (ok : Checked C t j ub) (hc : Correct C) {e : Edge} (he : e ∈ allEdges) :
    ∃ c ∈ C.columns.flatten, e ∈ bucket (key c) := by
  apply Classical.byContradiction
  intro absent
  have zero : mass C (holes (fun x => !(x == e))) = 0 := by
    unfold mass
    rw [← to_sum,Sampling.congr _ (g:=fun _ => 0) ?_,const,Nat.mul_zero]
    intro c h
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro x hx l
    have eq : x = e := by simpa using l
    subst x
    exact absent ⟨c,h,hx⟩
  have eq := accounting ok hc (fun x => !(x == e))
  have small : allEdges.length = 13884156 := by rw [allEdges,picks_length,points_length,numerical.1]
  rw [zero,Nat.add_zero,card,← small] at eq
  have contra := List.length_filter_eq_length_iff.mp eq e he
  simp at contra

theorem single_hit {e : Edge} {xs : List Edge} (nd : xs.Nodup) (he : e ∈ xs) :
    total xs (fun x => if decide (x = e) then 1 else 0) = 1 := by
  rw [Sampling.count]
  have upper := (nd.sublist (List.filter_sublist (p:=fun x => decide (x = e)))).length_le_of_subset
    (show (xs.filter (fun x => decide (x = e))) ⊆ [e] by
      intro x hx
      exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hx).2))
  have pos := List.length_pos_of_mem (show e ∈ xs.filter (fun x => decide (x = e)) by simp [he])
  simp only [List.length_cons,List.length_nil] at upper
  omega

theorem attached (f : Layout → Nat) :
    total layouts.attach (fun a => f a.val) = total layouts f := by
  have eq (l : List Layout) :
      total l.attach (fun a => f a.val) = total l f := by
    have e := Witness.total_map l.attach Subtype.val f
    rw [List.attach_map_subtype_val] at e
    exact e.symm
  exact eq layouts

theorem pointwise (R : Recipe C n r) (hc : Correct C) {c : Nat} (h : c ∈ C.columns.flatten)
    (hv : valid c = true) {e : Edge} (he : e ∈ bucket (key c))
    {u : Small n} (hu : u ∈ ground n r) :
    common * total layouts.attach (fun a => if decide (out a.val (R.pick u) = e) then 1 else 0) =
      layouts.length * ((common / wt c) * (if decide (key (R.tag u) = key c) then 1 else 0)) := by
  have hx := R.pattern u hu
  rw [attached (fun a => if decide (out a (R.pick u) = e) then 1 else 0)]
  by_cases q : key (R.tag u) = key c
  · rw [q] at hx
    have vol := (profile_info (hc c h)).2.1
    have dvd := (normal_col (hc _ h) hv).2.2
    rw [sampler hx (fun x => if decide (x = e) then 1 else 0),
      single_hit (profile_info (hc _ h)).1 he, size_layouts hx,← vol]
    simp only [q,decide_true,↓reduceIte,Nat.mul_one]
    rw [Nat.mul_assoc,Nat.mul_div_cancel' dvd,Nat.mul_comm]
  · have zero (a : Layout) (ha : a ∈ layouts) : out a (R.pick u) ≠ e := by
      intro eq
      have m := inside hx ha
      rw [eq] at m
      exact q ((((profile_info (hc _ (R.valid u hu))).2.2 e m).2.symm).trans
        ((profile_info (hc _ h)).2.2 e he).2)
    rw [Sampling.congr _ (g:=fun _ => 0) (fun a ha => by simp [zero a ha]),const]
    simp [q]

theorem legal_draw (R : Recipe C n r) (hc : Correct C) (a : Shuffle)
    (u : Small n) (hu : u ∈ ground n r) : out a.val (R.pick (R.rename a u)) ∈ allEdges := by
  have hm := (R.reorder a).mem_iff.mp (List.mem_map_of_mem hu)
  exact ((profile_info (hc _ (R.valid _ hm))).2.2 _ (inside (R.pattern _ hm) a.property)).1

noncomputable def expansion (R : Recipe C n r) (hc : Correct C) : Expansion n r Shuffle where
  draws := layouts.attach
  pos := by rw [List.length_attach]; exact nonempty
  out a u := out a.val (R.pick (R.rename a u))
  legal a _ := legal_draw R hc a
  det a := from_traces (R.budget a) (fun u => out a.val (R.pick (R.rename a u)))
    (legal_draw R hc a) (R.trace a)
  later _ _ _ _ := Trace.earlier_refl _

theorem reorder_total (R : Recipe C n r) (f : Shuffle → Small n → Nat) :
    total layouts.attach (fun a => total (ground n r) (fun u => f a (R.rename a u))) =
      total layouts.attach (fun a => total (ground n r) (f a)) := by
  apply Sampling.congr
  intro a _
  rw [← Witness.total_map]
  exact Cuts.Coordinate.total_perm (R.reorder a) (f a)

theorem distribution {t j ub} (ok : Checked C t j ub) (hc : Correct C) (R : Recipe C n r) :
    Uniform (expansion R hc) (terms R) := by
  constructor
  · intro e he
    obtain ⟨c,a,b⟩ := cover ok hc he
    exact ⟨_,List.mem_map.mpr ⟨c,a,rfl⟩,b⟩
  intro p hp e he
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp hp
  obtain ⟨_,s⟩ := ok.parts
  have hv := (s.spec.1.2.1 c h).2.2
  let f := fun (a : Shuffle) (u : Small n) => if decide (out a.val (R.pick u) = e) then 1 else 0
  rw [multiplicity,← Sampling.count,samples,Draw.total_flat]
  simp only [Witness.total_map,expansion,List.length_attach]
  change common * total layouts.attach (fun a => total (ground n r) (fun u => f a (R.rename a u))) =
    layouts.length * (freq R c * (common / wt c))
  rw [reorder_total R f,interchange layouts.attach (ground n r) f,← Sampling.mul, freq,← Sampling.count,
    Nat.mul_comm _ (common / wt c),← Sampling.mul,← Sampling.mul]
  exact Sampling.congr _ (fun u hu => pointwise R hc h hv he hu)

def FallbackSite (R : Recipe C 25 6) (T : Edge) : Prop :=
  ∀ a : Shuffle, ∀ u ∈ ground 25 6, Nine u → ∃ e ∈ allEdges, TraceOK (R.budget a) u e ∧ Earlier e T

theorem alternative {R : Recipe C 25 6} {T : Edge} (hc : Correct C) (h : FallbackSite R T) :
    Alternatives (expansion R hc) T :=
  fun a _ => ⟨R.budget a,R.trace a,h a⟩

end EMC.U.Projection.Scatter
#print axioms EMC.U.Projection.Scatter.distribution
#print axioms EMC.U.Projection.Scatter.alternative
