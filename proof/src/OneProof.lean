import SingleAxis
namespace EMC.U.Cuts.SingleAxis
open Coordinate Shadows
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
variable {k d z : Nat}

theorem order {b : Bool} {x y : Edge} (h : directed b x y = true) : increasing b x y := by
  cases b <;> exact Order.early_spec h

theorem premise {a b : Bool} (h : (!a || b) = true) (h' : a = true) : b = true := by
  simp [h'] at h
  exact h

structure Valid (k d : Nat) : Prop where
  src : Normal k
  dst : Normal (dest k d)
  nonempty : 0 < (slots k d).length
  srcPos : 0 < (A (shape d)).length
  dstPos : 0 < (B (shape d)).length
  factor : ((slots k d).length * (A (shape d)).length) ∣ common
  localTest : ∀ z ∈ slots k d, admissible k d z = true
  target : ((slots k d).flatMap (fun z => (B (shape d)).map (physical k d z))).Perm (bucket (dest k d))

theorem spec (h : check k d = true) : Valid k d := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.isPerm_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,n⟩,u⟩,v⟩,f⟩,w⟩,p⟩ := h
  exact ⟨Walk.certified a,Walk.certified b,n,u,v,Nat.dvd_of_mod_eq_zero f,w,p⟩

theorem srcPerm (h : Valid k d) (hz : z ∈ slots k d) :
    ((A (shape d)).map (physical k d z)).Perm (bucket k) :=
  List.isPerm_iff.mp ((Bool.and_eq_true _ _).mp (h.localTest z hz)).1

def slice (h : Valid k d) (z : Nat) (hz : z ∈ slots k d) : Slice (shape d) (forward d) where
  src := physical k d z
  dst := physical k d z
  src_ok := fun _ hx => h.src.1 _ ((srcPerm h hz).subset (List.mem_map_of_mem hx))
  dst_ok := fun _ hy => h.dst.1 _ (h.target.subset (List.mem_flatMap.mpr ⟨z,hz,List.mem_map_of_mem hy⟩))
  mono := by
    intro x hx y hy pre
    have localCheck := ((Bool.and_eq_true _ _).mp (h.localTest z hz)).2
    have q := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp localCheck x hx)
    exact order (premise (List.all_eq_true.mp q.1 y hy) pre)
  step := by
    intro x hx y hy a b
    have localCheck := ((Bool.and_eq_true _ _).mp (h.localTest z hz)).2
    have q := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp localCheck x hx)
    exact order (premise (List.all_eq_true.mp q.2 y hy) (shadow_iff.mpr ⟨a,b⟩))

def copies (n : Nat) (xs : List Edge) := (List.range n).flatMap (fun _ => [xs])
theorem similar {xs : List (List Edge)} {ys : List Edge} (ok : ∀ x ∈ xs, x.Perm ys) :
    Similar xs (copies xs.length ys) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    have r : copies (x::xs).length ys = ys :: copies xs.length ys := by
      simp only [copies,List.flatMap_def,List.map_const',List.length_range,List.length_cons,
        List.replicate_succ,List.flatten_cons,List.singleton_append]
    rw [r]
    exact .pair ok.1 (ih ok.2)

theorem repeatPerm {xs : List (List Edge)} {ys : List Edge} (ok : ∀ x ∈ xs, x.Perm ys) :
    xs.flatten.Perm (List.replicate xs.length ys).flatten := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.flatten_cons,List.length_cons,List.replicate_succ,List.flatten_cons]
    exact ok.1.append (ih ok.2)

def family (h : Valid k d) : List (Slice (shape d) (forward d)) :=
  (slots k d).pmap (slice h) (fun _ hx => hx)

theorem sourceAll (h : Valid k d) : ∀ x ∈ (family h).map (fun v => (A (shape d)).map v.src),
    x.Perm (bucket k) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_pmap.mp hv
  exact srcPerm h hz

def cover (h : Valid k d) (good : shape d ∈ shapes) : Var.Cover k (dest k d) where
  shape := shape d
  allowed := good
  right := forward d
  us := family h
  pos := by rw [family,List.length_pmap]; exact h.nonempty
  srcPos := h.srcPos
  dstPos := h.dstPos
  i := (slots k d).length
  j := 1
  source := by
    have res := repeatPerm (sourceAll h)
    simp only [List.length_map,family,List.length_pmap] at res
    rw [Var.repeated,List.flatMap_def,List.flatMap_def,List.map_const',List.length_range]
    exact res
  target := by
    have eq : (family h).map (fun v => (B (shape d)).map v.dst) =
        (slots k d).map (fun z => (B (shape d)).map (physical k d z)) := by
      rw [family,List.map_pmap]
      exact List.pmap_eq_map (f:=fun z => (B (shape d)).map (physical k d z)) (l:=slots k d) (p:=fun z => z ∈ slots k d) (fun _ hz => hz)
    rw [List.flatMap_def,eq,←List.flatMap_def]
    have singleton : Var.repeated 1 (dest k d) = bucket (dest k d) := by
      change bucket (dest k d) ++ [] = _
      exact List.append_nil _
    rw [singleton]
    exact h.target
  factor := common / ((slots k d).length * (A (shape d)).length)
  exactFactor := by
    rw [family,List.length_pmap,Nat.div_mul_cancel h.factor]

def out (xs : List Edge) := xs.headD []
theorem coverage (h : Valid k d) (good : shape d ∈ shapes) :
    aligned out ⟨[],bucket k,[]⟩ (cover h good) := by
  have res := similar (sourceAll h)
  rw [List.length_map,show (family h).length = (slots k d).length from List.length_pmap] at res
  have box : sections out ⟨[],bucket k,[]⟩ = [bucket k] := by
    simp [sections,Var.grid,out]
  unfold aligned
  rw [box]
  exact res

theorem valid {c : Cut} (eq : c.ds = [d]) (good : shape d ∈ shapes)
    (test : check c.k d = true) : Nonempty (Arrangement c) := by
  have h := spec test
  let e : Entry c.k := ⟨d,h.dst,cover h good,rfl,rfl⟩
  refine ⟨⟨[bucket c.k],out,?_,[e],eq.symm,?_⟩⟩
  · have aux (xs : List Edge) : (xs.flatMap fun x => [[x]]).map out = xs := by
      induction xs <;> simp_all [out]
    exact List.Perm.of_eq (aux _)
  · exact .cons (coverage h good) .nil

def Many (cs : List Cut) : Prop :=
  ∀ c ∈ cs, 2 ≤ c.ds.length → Nonempty (Arrangement c)

theorem many {j b cs} (g : ∀ c ∈ cs, Good j b c) (ok : cs.all one = true) (rest : Many cs) :
    Layouts cs := by
  intro c hc ne
  cases e : c.ds with
  | nil => contradiction
  | cons d ds =>
    cases ds with
    | nil =>
      apply valid e ((g c hc).shadows d (by simp [e]))
      have chk := List.all_eq_true.mp ok c hc
      cases c
      simp only at e
      subst_vars
      exact chk
    | cons => exact rest c hc (by simp [e])

end EMC.U.Cuts.SingleAxis
#print axioms EMC.U.Cuts.SingleAxis.many
#check EMC.U.Cuts.SingleAxis.many
