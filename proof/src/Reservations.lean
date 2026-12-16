import Motion

/-! The free labels of a map and the triples of marks that reserve the
other labels.  A band may activate its first hit or all of its hits. -/
namespace EMC.U.Projection.Concrete
open Sampling Deadline
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Band (n : Nat) where
  marks : List (Mark n)
  last : Point
  multi : Bool

structure Frame (n : Nat) where
  slots : Edge
  bands : List (Band n)
  cap : Nat

variable {n r : Nat} {f : Frame n} {b : Band n} {u : Small n}
def Band.held (b : Band n) := b.marks.map Prod.snd
def Band.all (b : Band n) := b.held ++ [b.last]
def Band.ok (b : Band n) : Bool :=
  b.marks.length == 3 && b.marks.all fun z => decide (z.2.val < start b.last)
def Band.cut (b : Band n) := start b.last
def Frame.free (f : Frame n) (i : Fin n) : Point := f.slots.getD i.val 0
def Frame.pool (f : Frame n) := (List.finRange n).map f.free
def Frame.sites (f : Frame n) := f.pool ++ f.bands.flatMap Band.all
def Frame.firsts (f : Frame n) := f.bands.flatMap Band.held
def Frame.lasts (f : Frame n) := f.bands.map Band.last

def Frame.good (r : Nat) (f : Frame n) :=
  f.sites.isPerm points && f.bands.all Band.ok &&
  decide (f.bands.Pairwise (fun a b => a.cut ≤ b.cut)) &&
  r + f.bands.length == 8

structure Valid (r : Nat) (f : Frame n) : Prop where
  full : f.sites.Perm points
  ordered : f.bands.Pairwise (fun a b => a.cut ≤ b.cut)
  each : ∀ b ∈ f.bands, b.ok = true
  count : r + f.bands.length = 8

theorem good_valid (h : f.good r = true) : Valid r f := by
  simp only [Frame.good,Bool.and_eq_true,List.isPerm_iff,List.all_eq_true,
    decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.2,h.1.1.2,h.2⟩

theorem Valid.distinct (h : Valid r f) : f.sites.Nodup :=
  h.full.nodup_iff.mpr (List.nodup_finRange _)
theorem Band.before_cut (hb : b.ok = true) {x : Point} (hx : x ∈ b.held) : x.val < b.cut := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hb).2 z hz)

def Band.hit (b : Band n) (u : Small n) :=
  let xs := b.marks.filter fun z => decide (z.1 ∈ u)
  if b.multi then xs else xs.take 1
def Band.bonus (b : Band n) (u : Small n) : Edge :=
  if (b.hit u).isEmpty then [b.last] else (b.hit u).map Prod.snd
def Band.debt (b : Band n) (u : Small n) := (b.hit u).length - 1
def Band.step (b : Band n) (u : Small n) : Drop := ⟨b.cut,b.debt u⟩

def raw (f : Frame n) (u : Small n) :=
  u.map f.free ++ f.bands.flatMap (fun b => b.bonus u)
def route (u : Small n) (bs : List (Band n)) (x : Edge) :=
  run (bs.map (fun b => b.step u)) x
def output (f : Frame n) (u : Small n) := route u f.bands (General.canon (raw f u))

theorem Band.sub (b : Band n) (u : Small n) :
    (b.hit u).Sublist (b.marks.filter fun z => decide (z.1 ∈ u)) := by
  simp only [hit]
  split
  · exact .refl _
  · exact List.take_sublist _ _

theorem Band.legal (b : Band n) (u : Small n) : (b.bonus u).Sublist b.all := by
  unfold bonus all
  split
  · exact List.sublist_append_right _ _
  · exact (((b.sub u).trans List.filter_sublist).map Prod.snd).trans (List.sublist_append_left _ _)

theorem raw_sub (f : Frame n) (hu : u ∈ ground n r) : (raw f u).Sublist f.sites := by
  refine List.Sublist.append (((mem_picks _ _ _).mp hu).1.map _) ?_
  generalize f.bands = bs
  induction bs with
  | nil => exact .refl _
  | cons b bs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (b.legal u).append ih

theorem raw_len (f : Frame n) (u : Small n) :
    (raw f u).length = u.length + f.bands.length + total f.bands (fun b => b.debt u) := by
  rw [raw,List.length_append,List.length_map,Nat.add_assoc]
  apply congrArg (u.length + ·)
  generalize f.bands = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have e : (b.bonus u).length = 1 + b.debt u := by
      unfold Band.bonus Band.debt
      cases b.hit u <;> simp [Nat.add_comm]
    rw [List.flatMap_cons,List.length_append,e,ih,List.length_cons,total]
    omega

def dueBy (u : Small n) (t : Nat) (b : Band n) := if b.cut ≤ t then b.debt u else 0
def Enough (u : Small n) (bs : List (Band n)) (x : Edge) :=
  ∀ t, total bs (dueBy u t) ≤ cnt t x

theorem supply (hb : b.ok = true) (u : Small n) (t : Nat) : dueBy u t b ≤ cnt t (b.bonus u) := by
  unfold dueBy
  split
  · rename_i le
    unfold Band.bonus Band.debt
    split
    · rename_i empty
      rw [List.isEmpty_iff.mp empty]
      exact Nat.zero_le _
    · have eq : ((b.hit u).map Prod.snd).filter (first t) = (b.hit u).map Prod.snd := by
        apply List.filter_eq_self.mpr
        intro z hz
        exact decide_eq_true (Nat.lt_of_lt_of_le (Band.before_cut hb
          ((((b.sub u).trans List.filter_sublist).map Prod.snd).subset hz)) le)
      rw [cnt,eq,List.length_map]
      exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem cnt_add (x y : Edge) (t : Nat) : cnt t (x++y) = cnt t x + cnt t y := by
  rw [cnt,List.filter_append,List.length_append];rfl

theorem initial_supply (h : Valid r f) (hu : u ∈ ground n r) :
    Enough u f.bands (General.canon (raw f u)) := by
  intro t
  have eq := General.canon_perm (h.distinct.sublist (raw_sub f hu))
  rw [cnt,(eq.filter _).length_eq]
  change _ ≤ cnt t (raw f u)
  rw [raw,cnt_add]
  apply Nat.le_add_left_of_le
  have each := h.each
  clear h
  generalize f.bands = bs at *
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [total,List.flatMap_cons,cnt_add]
    exact Nat.add_le_add (supply (each b (by simp)) u t) (ih (fun g hg => each _ (List.mem_cons_of_mem _ hg)))

end EMC.U.Projection.Concrete
