import TileCover
namespace EMC.U.Cuts.ProductAxis
open Coordinate Carry Sampling
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def idle (k : Nat) := (plan k).filter (fun x => x.2 == 0 || x.2 == x.1.length)
def groups (k : Nat) (ds : List Nat) := ds.map fun d => (atKey k d).active
def exterior (k : Nat) (t : Tile) := ((plan k).erase (t.u,t.r)).erase (t.v,t.s)

def placed (pool : Index) (k d : Nat) :=
  let t := atKey k d
  let r := exterior k t
  pool.member (number k d) && Walk.normal (dest k d) &&
  (r ++ t.other ++ t.active).isPerm (plan k) &&
  (r ++ t.next).isPerm (plan (dest k d)) && common % (t.i * volume (plan k)) == 0

def check (pool : Index) (c : Cut) :=
  Walk.normal c.k && volume (idle c.k) == 1 &&
  (idle c.k ++ (groups c.k c.ds).flatten).isPerm (plan c.k) &&
  c.ds.all (placed pool c.k)

theorem one {pool : Index} (h : Verified pool) {k d : Nat}
    (good : shape d ∈ Shadows.shapes) (a : Normal k) (p : placed pool k d = true) :
    Real (atKey k d) k (exterior k (atKey k d)) := by
  simp only [placed,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at p
  obtain ⟨⟨⟨⟨mem,n⟩,s⟩,t⟩,f⟩ := p
  refine ⟨h _ mem,?_,a,?_,s,?_,Nat.dvd_of_mod_eq_zero f⟩
  · rwa [direction]
  · rw [direction]; exact Walk.certified n
  · rw [direction]; exact t

theorem extract {k : Nat} {t : Tile} {rest i : Plan} {pre post : List Plan}
    (r : Real t k rest) (hyp : (i ++ (pre ++ t.active::post).flatten).Perm (plan k)) :
    (rest ++ t.other).Perm (i ++ (pre++post).flatten) := by
  apply (List.perm_append_right_iff t.active).mp
  refine (r.source.trans hyp.symm).trans ?_
  simp only [List.flatten_append,List.flatten_cons,List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

theorem putAxes {k : Nat} {ds : List Nat} {i : Plan} {c : Edge}
    (only : dist i = [c]) (pre : List Plan)
    (shapeOK : (i ++ (pre ++ groups k ds).flatten).Perm (plan k))
    (ok : ∀ d ∈ ds, Real (atKey k d) k (exterior k (atKey k d))) :
    ∃ es : List (Entry k), es.map Entry.d = ds ∧
      Placement (output c) k (axesOf (axes pre) (axes (groups k ds))) es := by
  induction ds generalizing pre with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons d ds ih =>
    let t := atKey k d
    have r : Real t k (exterior k t) := ok d (by simp)
    have agree : (i ++ (pre ++ t.active::groups k ds).flatten).Perm (plan k) := shapeOK
    obtain ⟨es,lab,placement⟩ := ih (pre ++ [t.active]) (by
      rw [List.append_assoc,List.singleton_append]; exact agree) (fun u hu => ok u (by simp [hu]))
    refine ⟨r.entry::es,?_,?_⟩
    · rw [List.map_cons,lab]; exact congrArg (· :: ds) (direction k d)
    · change Placement _ _ (axesOf (axes pre) (dist t.active :: axes (groups k ds))) _
      rw [axesOf]
      apply Placement.cons (r.placed only (extract r agree))
      simpa only [axes,List.map_append,List.map_cons,List.map_nil] using placement

theorem arrange {pool : Index} (h : Verified pool) {c : Cut}
    (sg : ∀ d ∈ c.ds, shape d ∈ Shadows.shapes) (ok : check pool c = true) :
    Nonempty (Arrangement c) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.isPerm_iff] at ok
  obtain ⟨⟨⟨a,n⟩,shapeOK⟩,all⟩ := ok
  have count : (dist (idle c.k)).length = 1 := by rw [dist,List.length_map,realize_length,n]
  obtain ⟨y,only⟩ := List.length_eq_one_iff.mp count
  obtain ⟨es,lab,placement⟩ := putAxes (ds:=c.ds) (k:=c.k) only [] shapeOK
    (fun d hd => one h (sg d hd) (Walk.certified a) (all d hd))
  refine ⟨⟨axes (groups c.k c.ds),output y,?_,es,lab,placement⟩⟩
  rw [foldGrid _ _ _ only,← dist_bucket]
  exact dist_perm shapeOK

def multi (pool : Index) (c : Cut) := if c.ds.length < 2 then true else check pool c

theorem multiple {pool : Index} (h : Verified pool) {j b cs}
    (g : ∀ c ∈ cs, Good j b c) (ok : cs.all (multi pool) = true) : SingleAxis.Many cs := by
  intro c hc ge
  have res := List.all_eq_true.mp ok c hc
  rw [multi,ite_eq_right (Nat.not_lt.mpr ge)] at res
  exact arrange h (g c hc).shadows res
end EMC.U.Cuts.ProductAxis
#print axioms EMC.U.Cuts.ProductAxis.multiple
