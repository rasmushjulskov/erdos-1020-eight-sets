import Truncation
namespace EMC.U.Projection.Concrete
open Sampling Deadline
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n} {u : Small n} {b : Band n} (s : Motion) (q : Rename n)

def moveMark (x : Mark n) : Mark n := (q.back x.1,s.act.go x.2)

def moved (b : Band n) (hb : b.ok = true) : Group n where
  marks := b.marks.map (moveMark s q)
  last := s.act.go b.last
  three := by rw [List.length_map];exact eq_of_beq ((Bool.and_eq_true _ _).mp hb).1
  earlier := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have low := s.early (y:=b.last) (Band.before_cut hb (List.mem_map_of_mem hx))
    have high := (site_bounds (s.act.go b.last)).1
    rw [s.stays] at high
    exact Nat.lt_of_lt_of_le low high

def freeMark (f : Frame n) (i : Fin n) : Mark n := (i,s.act.go (f.free (q.go i)))
def unreserved (f : Frame n) := (List.finRange n).map (freeMark s q f)
def groups (h : Valid r f) : List (Group n) :=
  f.bands.attach.map (fun b => moved s q b.val (h.each _ b.property))

theorem groups_total (h : Valid r f) (g : Group n → Nat) (k : Band n → Nat)
    (e : ∀ b hb, g (moved s q b (h.each b hb)) = k b) :
    total (groups s q h) g = total f.bands k := by
  rw [groups,Witness.total_map]
  have z := Witness.total_map f.bands.attach Subtype.val k
  rw [List.attach_map_subtype_val] at z
  rw [z]
  exact Sampling.congr _ (fun b _ => e _ b.property)

theorem cnt_as_sum (t : Nat) (x : Edge) : cnt t x =
    total x (fun p => if p.val < t then 1 else 0) := by
  rw [cnt,← Sampling.count]
  exact Sampling.congr _ (by intro a _; simp [first])

theorem sum_flat {α : Type} (gs : List α) (w : α → Edge) (t : Nat) :
    cnt t (gs.flatMap w) = total gs (fun b => cnt t (w b)) := by
  induction gs with
  | nil => rfl
  | cons b gs ih => rw [List.flatMap_cons,cnt_add,ih,total]

theorem capacity_eq (xs : List (Mark n)) (t : Nat) :
    capacity t xs = cnt t (xs.map Prod.snd) := by
  rw [cnt_as_sum,Witness.total_map]; rfl

theorem unreserved_perm (f : Frame n) :
    ((unreserved s q f).map Prod.snd).Perm (f.pool.map s.act.go) := by
  rw [unreserved,Frame.pool,List.map_map,List.map_map]
  have e := q.perm.map (s.act.go ∘ f.free)
  rw [List.map_map] at e
  exact e

theorem singleton (x : Point) (t : Nat) :
    cnt t [x] = if x.val < t then 1 else 0 := by rw [cnt_as_sum,total,total,Nat.add_zero]

theorem reservations_total (h : Valid r f) (t : Nat) :
    total (groups s q h) (reserved t) = cnt t ((f.bands.flatMap Band.all).map s.act.go) := by
  rw [List.map_flatMap,sum_flat]
  apply groups_total
  intro b hb
  rw [reserved,capacity_eq,Band.all,List.map_append,cnt_add,List.map_cons,List.map_nil,singleton]
  simp only [moved,Band.held,List.map_map,moveMark,Function.comp_def]
  rfl

theorem full_pool (h : Valid r f) : (f.sites.map s.act.go).Perm points :=
  (h.full.map s.act.go).trans s.act.perm

def budget (h : Valid r f) : Allocation n where
  free := unreserved s q f
  groups := groups s q h
  space := by
    intro t
    have e := ((unreserved_perm s q f).filter (first t)).length_eq
    rw [capacity_eq,cnt,e,reservations_total]
    change cnt t (f.pool.map s.act.go) + _ ≤ _
    rw [← cnt_add,← List.map_append]
    exact Nat.le_of_eq (((full_pool s h).filter (first t)).length_eq)

theorem free_pay (f : Frame n) (hu : u ∈ ground n r) (t : Nat) :
    cnt t (((renamed q u).map f.free).map s.act.go) =
      pay u t (unreserved s q f) := by
  have p := General.canon_perm (nodup_map (General.edge_nd (n:=n) (r:=r) hu)
    (f:=q.go) (fun _ _ _ _ e => q.inj e))
  have sub := ((mem_picks _ _ _).mp hu).1
  have eq := General.image_eq (List.nodup_finRange _) sub
    (fun x => decide (x ∈ u)) (fun _ _ => by simp)
  rw [cnt_as_sum,renamed,Cuts.Coordinate.total_perm ((p.map _).map _)]
  simp only [Witness.total_map,pay,unreserved]
  conv => lhs; arg 1; rw [← eq]
  rw [Sampling.restricted]
  exact Sampling.congr _ (by intro i _; simp [freeMark,one,site];rfl)

end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.budget
