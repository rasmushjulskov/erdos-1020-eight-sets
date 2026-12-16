import Relabel
namespace EMC.U.Projection.Concrete
open Sampling Scatter Cuts.ProductAxis
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def start (p : Point) := if p.val < 3 then p.val else 3+4*((p.val-3)/4)
def stop (p : Point) := if p.val < 3 then p.val+1 else min 33 (start p + 4)
theorem site_bounds (p : Point) : start p ≤ p.val ∧ p.val < stop p ∧ stop p ≤ 33 := by
  unfold stop start
  split <;> omega
theorem intervals (p q : Point) : start p = start q ∨ stop p ≤ start q ∨ stop q ≤ start p := by
  unfold stop start
  split <;> split <;> omega

structure Motion where
  act : Rename 33
  stays : ∀ x, start (act.go x) = start x

variable (s : Motion)
theorem Motion.stop_eq (x : Point) : stop (s.act.go x) = stop x := by
  have e := s.stays x
  unfold stop
  rw [e]
  unfold start at e ⊢
  split at e <;> split at e <;> split <;> omega

theorem Motion.early {x y : Point} (h : x.val < start y) :
    (s.act.go x).val < start y := by
  have a := site_bounds x
  have b := site_bounds (s.act.go x)
  have c := intervals x y
  have d := site_bounds y
  have e := s.stays x
  have w := s.stop_eq x
  omega

theorem parts_perm {bs a : List Edge} (ok : bs.all Scatter.localCheck = true)
    (h : a ∈ Var.grid (bs.map permute)) : a.flatten.Perm bs.flatten := by
  induction bs generalizing a with
  | nil => simp [Var.grid] at h; subst a; exact .refl _
  | cons b bs ih =>
    obtain ⟨hb,tail⟩ := (Bool.and_eq_true _ _).mp ok
    rw [List.map_cons,Var.grid] at h
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
    have p := List.isPerm_iff.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hb).1 x hx)
    rw [List.flatten_cons,List.flatten_cons]
    exact p.append (ih tail hy)

def together (b : Edge) := b.all (fun x => b.all (fun y => start x == start y))
theorem grouped : (bs (plan 0)).all together = true := by decide +kernel

theorem identify {bs a : List Edge} (ok : bs.all Scatter.localCheck = true) (g : bs.all together = true)
    (h : a ∈ Var.grid (bs.map permute)) (f : Point → Point) (eq : bs.flatten.map f = a.flatten) :
    bs.map (List.map f) = a ∧ ∀ x ∈ bs.flatten, start (f x) = start x := by
  induction bs generalizing a with
  | nil => simp [Var.grid] at h; simp [h]
  | cons b bs ih =>
    obtain ⟨hb,tail⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨gb,gt⟩ := (Bool.and_eq_true _ _).mp g
    rw [List.map_cons,Var.grid] at h
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
    have p := List.isPerm_iff.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hb).1 x hx)
    rw [List.flatten_cons,List.map_append,List.flatten_cons] at eq
    have len : (b.map f).length = x.length := (List.length_map _).trans p.length_eq.symm
    have e := List.append_inj_left eq len
    obtain ⟨t,z⟩ := ih tail gt hy (List.append_inj_right eq len)
    refine ⟨by rw [List.map_cons,e,t],?_⟩
    intro w hw
    rcases List.mem_append.mp hw with a|a
    · have mem := p.mem_iff.mp (e ▸ List.mem_map_of_mem (f:=f) a : f w ∈ x)
      exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp gb _ mem) _ a)
    · exact z w a

theorem realize_motion (a : Shuffle) :
    ∃ s : Motion, (bs (plan 0)).map (List.map s.act.go) = a.val := by
  have ha : a.val ∈ draws := layouts_eq ▸ a.property
  have p : a.val.flatten.Perm points := parts_perm Scatter.allBlocks ha
  obtain ⟨f,eq⟩ := assign (List.nodup_finRange _) p.length_eq.symm
  obtain ⟨r,rfl⟩ := from_map f (by rw [eq]; exact p)
  obtain ⟨e,good⟩ := identify Scatter.allBlocks grouped ha r.go eq
  exact ⟨⟨r, fun x => good x (List.mem_finRange _)⟩,e⟩

noncomputable def motion (a : Shuffle) := Classical.choose (realize_motion a)
theorem motion_spec (a : Shuffle) : (bs (plan 0)).map (List.map (motion a).act.go) = a.val :=
  Classical.choose_spec (realize_motion a)

theorem index_range (b : Edge) : (List.range b.length).map (fun i => b.getD i 0) = b := by
  apply List.ext_getElem (by simp)
  intro i h k
  simp only [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem k,Option.getD_some]

theorem draw_perm {b : Edge} {is' : List Nat} (h : is'.Sublist (List.range b.length)) (f : Point → Point) :
    (draw (b.map f) is').Perm ((is'.map (fun i => b.getD i 0)).map f) := by
  rw [draw,List.map_map]
  apply (norm_perm _).trans
  have eq : is'.map (fun i => (b.map f).getD i 0) = is'.map (fun i => f (b.getD i 0)) := by
    apply List.map_congr_left
    intro i hi
    have j := List.mem_range.mp (h.subset hi)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem j,
      Option.map_some,Option.getD_some]
  rw [eq]
  exact .refl _

theorem pattern_exists {p : Plan} {e : Edge} (he : e ∈ realize p) :
    ∃ u ∈ options p, ∀ f : Point → Point, (out ((bs p).map (List.map f)) u).Perm (e.map f) := by
  induction p generalizing e with
  | nil =>
    simp [realize] at he
    subst e
    exact ⟨[],by simp [options,Var.grid],fun _ => .refl _⟩
  | cons z p ih =>
    rcases z with ⟨b,k⟩
    rw [realize] at he
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
    obtain ⟨sub,sz⟩ := (mem_picks _ _ _).mp hx
    have sm : x.Sublist ((List.range b.length).map fun i => b.getD i 0) := by rw [index_range];exact sub
    obtain ⟨i,hi,rfl⟩ := List.sublist_map_iff.mp sm
    obtain ⟨u,hu,good⟩ := ih hy
    refine ⟨i::u,?_,?_⟩
    · rw [options,List.map_cons,Var.grid]
      exact List.mem_flatMap.mpr ⟨i,(mem_picks _ _ _).mpr ⟨hi,by simpa using sz⟩,
        List.mem_map.mpr ⟨u,hu,rfl⟩⟩
    · intro f
      rw [bs,List.map_cons,List.map_cons,out,List.map_append]
      exact (draw_perm hi f).append (good f)

end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.pattern_exists
#print axioms EMC.U.Projection.Concrete.realize_motion
