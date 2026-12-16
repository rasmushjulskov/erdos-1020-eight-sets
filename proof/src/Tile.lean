import Sections

/-! A local comparison has one active group, a possibly empty partner
block, and the two changed blocks at its destination. -/
namespace EMC.U.Cuts.ProductAxis
open Coordinate Carry Sampling Shadows
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Seed := Edge × Point
abbrev Context := Edge × Seed
structure Tile where
  d : Nat
  u : Edge
  v : Edge
  r : Nat
  s : Nat

namespace Tile
def active (t : Tile) : Plan :=
  if mode t.d == 1 then [(t.u,t.r)]
  else if mode t.d == 2 then [(t.v,t.s)] else [(t.u,t.r),(t.v,t.s)]
def other (t : Tile) : Plan :=
  if mode t.d == 1 then [(t.v,t.s)]
  else if mode t.d == 2 then [(t.u,t.r)] else []
def next (t : Tile) : Plan := [(t.u,t.r-1),(t.v,t.s+1)]
def i (t : Tile) :=
  if mode t.d == 1 then t.v.length-t.s else if mode t.d == 2 then t.r else 1
def j (t : Tile) :=
  if mode t.d == 1 then t.s+1 else if mode t.d == 2 then t.u.length-t.r+1 else 1
def pool (t : Tile) (x : Edge) : Edge :=
  if mode t.d == 1 then t.v.filter (fun y => !(x.contains y))
  else if mode t.d == 2 then x else [0]
def seeds (t : Tile) : List Seed :=
  (dist t.other).flatMap (fun x => (t.pool x).map (fun p => (x,p)))
def act (t : Tile) (z : Seed) (p : Pair) : Edge :=
  mix (if mode t.d == 2 then (if p.1.isEmpty then z.1.erase z.2 else z.1)
       else SingleAxis.select t.d t.u p.1)
      (if mode t.d == 1 then (if p.2.isEmpty then z.1 else z.2::z.1)
       else SingleAxis.select t.d t.v p.2)
def src (t : Tile) := A (shape t.d)
def dst (t : Tile) := B (shape t.d)
def right (t : Tile) := SingleAxis.forward t.d

def rowOK (t : Tile) (z : Seed) :=
  let f := t.act z
  (t.src.map f).isPerm (rows t.active z.1) &&
  t.src.all (fun a =>
    t.src.all (fun b => !(precedes a b) || SingleAxis.directed t.right (f a) (f b)) &&
    t.dst.all (fun b => !(shadow a b) || SingleAxis.directed t.right (f a) (f b)))

def check (t : Tile) :=
  decide (0 < t.i) && decide (0 < t.src.length) && decide (0 < t.dst.length) &&
  t.seeds.all t.rowOK &&
  (t.seeds.map Prod.fst).isPerm (copies t.i (dist t.other)) &&
  (t.seeds.flatMap (fun z => t.dst.map (t.act z))).isPerm (copies t.j (dist t.next))

structure Good (t : Tile) : Prop where
  pos : 0 < t.i
  sp : 0 < t.src.length
  dp : 0 < t.dst.length
  valid : ∀ z ∈ t.seeds, t.rowOK z = true
  contexts : (t.seeds.map Prod.fst).Perm (copies t.i (dist t.other))
  target : (t.seeds.flatMap (fun z => t.dst.map (t.act z))).Perm (copies t.j (dist t.next))

theorem spec {t : Tile} (h : t.check = true) : t.Good := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.isPerm_iff] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

def spaces (t : Tile) (rest : Plan) : List Context :=
  (dist rest).flatMap (fun x => t.seeds.map (x,·))
def face (t : Tile) (a : Context) (p : Pair) := mix a.1 (t.act a.2 p)
def orig (t : Tile) (a : Context) := t.src.map (t.face a)
def image (t : Tile) (a : Context) := t.dst.map (t.face a)
def expectRow (t : Tile) (a : Context) := rows t.active (mix a.1 a.2.1)

theorem inside {t : Tile} {rest : Plan} {a : Context} (m : a ∈ t.spaces rest) :
    a.2 ∈ t.seeds := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp m
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact hz

theorem localRow {t : Tile} (ok : t.Good) {a : Context} (hz : a.2 ∈ t.seeds) :
    (t.orig a).Perm (t.expectRow a) := by
  have p := List.isPerm_iff.mp ((Bool.and_eq_true _ _).mp (ok.valid a.2 hz)).1
  have q := p.map (mix a.1)
  unfold orig expectRow face
  simp only [rows,List.map_map,Function.comp_def,← assoc] at q ⊢
  exact q

theorem sourceRows {t : Tile} (ok : t.Good) (rest : Plan) :
    ((t.spaces rest).map t.expectRow).Perm
      (copies t.i ((dist (rest++t.other)).map (rows t.active))) := by
  have p : (prod (dist rest) (t.seeds.map Prod.fst)).Perm
      (copies t.i (dist (rest++t.other))) := by
    rw [dist_append]
    exact (perm_inside (fun x _ => ok.contexts.map (mix x))).trans (prod_copies _ _ _)
  simpa only [spaces,prod,copies,List.map_flatMap,List.map_map,Function.comp_def,expectRow]
    using p.map (rows t.active)

theorem covering {t : Tile} (ok : t.Good) (rest : Plan) :
    ((t.spaces rest).flatMap t.orig).Perm (copies t.i (dist (rest++t.other++t.active))) := by
  have p := (t.sourceRows ok rest).flatten
  have q : ((t.spaces rest).flatMap t.expectRow).Perm
      (copies t.i (dist (rest++t.other++t.active))) := by
    rw [dist_append (rest++t.other) t.active]
    change List.Perm _ (copies t.i ((dist (rest++t.other)).flatMap (rows t.active)))
    unfold copies at p ⊢
    rw [List.flatMap_def]
    simpa only [List.flatMap_def,List.map_const',List.length_range,List.flatten_flatten,List.map_replicate] using p
  exact (perm_inside (fun a ha => localRow ok (inside ha))).trans q

theorem landing {t : Tile} (ok : t.Good) (rest : Plan) :
    ((t.spaces rest).flatMap t.image).Perm (copies t.j (dist (rest++t.next))) := by
  rw [dist_append]
  refine List.Perm.trans ?_ (prod_copies _ _ _)
  unfold spaces prod
  rw [List.flatMap_assoc]
  apply perm_inside
  intro x _
  have aux := ok.target.map (mix x)
  simp only [List.flatMap_map,image,List.map_flatMap,List.map_map,Function.comp_def] at aux ⊢
  exact aux

theorem monotone {t : Tile} (ok : t.Good) {a : Context} (hz : a.2 ∈ t.seeds)
    {x y : Pair} (hx : x ∈ t.src) (hy : y ∈ t.src) (pre : precedes x y = true) :
    increasing t.right (t.face a x) (t.face a y) := by
  have h := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp
    ((Bool.and_eq_true _ _).mp (ok.valid _ hz)).2) x hx)
  have both := SingleAxis.order (SingleAxis.premise (List.all_eq_true.mp h.1 y hy) pre)
  unfold face
  rw [mix_put _ (show Carry.sorted (t.act a.2 x) from put_sorted _ List.Pairwise.nil),
      mix_put _ (show Carry.sorted (t.act a.2 y) from put_sorted _ List.Pairwise.nil)]
  exact put_directed _ both

theorem transfer {t : Tile} (ok : t.Good) {a : Context} (hz : a.2 ∈ t.seeds)
    {x y : Pair} (hx : x ∈ t.src) (hy : y ∈ t.dst) (pre : y.1 ⊆ x.1) (post : x.2 ⊆ y.2) :
    increasing t.right (t.face a x) (t.face a y) := by
  have h := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp
    ((Bool.and_eq_true _ _).mp (ok.valid _ hz)).2) x hx)
  have both := SingleAxis.order (SingleAxis.premise (List.all_eq_true.mp h.2 y hy)
    (shadow_iff.mpr ⟨pre,post⟩))
  unfold face
  rw [mix_put _ (show Carry.sorted (t.act a.2 x) from put_sorted _ List.Pairwise.nil),
      mix_put _ (show Carry.sorted (t.act a.2 y) from put_sorted _ List.Pairwise.nil)]
  exact put_directed _ both

end Tile
end EMC.U.Cuts.ProductAxis
