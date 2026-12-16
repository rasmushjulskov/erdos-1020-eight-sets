import Coordinate

namespace EMC.U.Cuts.Coordinate
open Sampling
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev Grid := List (List Edge)
abbrev Output := List Edge → Edge
structure Axis where
  pre : Grid
  xs : List Edge
  post : Grid

def axesOf : Grid → Grid → List Axis
  | _, [] => []
  | pre, xs :: post => ⟨pre,xs,post⟩ :: axesOf (pre ++ [xs]) post

def sections (out : Output) (s : Axis) : List (List Edge) :=
  (Var.grid s.pre).flatMap fun p =>
    (Var.grid s.post).map fun q => s.xs.map fun x => out (p ++ (x::q))

def missing (F : Family) (e : Edge) := !(F e)
def score (F : Family) (es : List Edge) := Var.spread es (missing F)
def influence (out : Output) (F : Family) (s : Axis) :=
  (sections out s).length * total (sections out s) (score F)

theorem spread_map {α : Type} (out : α → Edge) (F : Family) (xs : List α) :
    score F (xs.map out) = Var.spread xs (fun x => !(F (out x))) := by
  simp only [score,Var.spread,Var.count,List.filter_map,List.length_map,Function.comp_def,missing]

theorem spread_marked {α : Type} (out : α → Edge) (F : Family) (xs : List α) (b : Bool) :
    score F (xs.map out) = Var.spread xs (fun x => Shadows.marked b F (out x)) := by
  rw [spread_map]
  cases b with
  | true => rfl
  | false =>
    have h := complementary xs (fun x => F (out x))
    simp only [Var.spread,Var.count,Shadows.marked,Bool.false_eq_true,ite_false]
    rw [show xs.length - (xs.filter fun x => !(F (out x))).length =
               (xs.filter fun x => F (out x)).length by omega,
        show xs.length - (xs.filter fun x => F (out x)).length =
               (xs.filter fun x => !(F (out x))).length by omega,Nat.mul_comm]

theorem score_eq (out : Output) (F : Family) (p : Grid) (xs : List Edge) (q : Grid) :
    influence out F ⟨p,xs,q⟩ =
      (Var.grid p).length * (Var.grid q).length *
      total (Var.grid p) (fun u => total (Var.grid q)
        (fun v => Var.spread xs (fun x => !(F (out (u ++ x::v)))))) := by
  simp only [influence,sections,Draw.length_flat,List.length_map,const,Draw.total_flat,
    Witness.total_map,spread_map]

theorem extend (p : Grid) (xs : List Edge) :
    Var.grid (p ++ [xs]) = (Var.grid p).flatMap (fun u => xs.map (fun x => u ++ [x])) := by
  induction p with
  | nil =>
    simp [Var.grid]
    induction xs <;> simp_all
  | cons ys p ih =>
    rw [List.cons_append,Var.grid,Var.grid,ih]
    simp only [List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,List.cons_append]

theorem splitCost (out : Output) (F : Family) (p q : Grid) :
    (Var.grid p).length * total (Var.grid p) (fun u =>
      Var.cost q (fun v => !(F (out (u ++ v))))) =
      total (axesOf p q) (influence out F) := by
  induction q generalizing p with
  | nil => simp [Var.cost,axesOf,total,const]
  | cons xs q ih =>
    rw [axesOf,total,← ih,extend,score_eq]
    simp only [Var.cost,Sampling.add,Sampling.mul,Nat.mul_add,Draw.length_flat,List.length_map,
      const,Draw.total_flat,Witness.total_map,List.append_assoc,List.singleton_append,Nat.mul_assoc]

theorem cost_axes (out : Output) (F : Family) (g : Grid) :
    Var.cost g (fun u => !(F (out u))) = total (axesOf [] g) (influence out F) := by
  simpa only [Var.grid,List.length_cons,List.length_nil,total,List.nil_append,Nat.add_zero,
    Nat.zero_add,Nat.one_mul] using splitCost out F [] g

inductive Similar : List (List Edge) → List (List Edge) → Prop where
  | nil : Similar [] []
  | pair {x y xs ys} : x.Perm y → Similar xs ys → Similar (x::xs) (y::ys)
  | perm {xs ys zs} : xs.Perm ys → Similar ys zs → Similar xs zs

theorem total_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => rw [total,total,total,total];omega
  | trans _ _ a b => exact a.trans b

theorem Similar.totals {xs ys} (p : Similar xs ys) (F : Family) :
    xs.length = ys.length ∧ total xs (score F) = total ys (score F) := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | @pair x y xs ys h _ ih =>
    have value : score F x = score F y := by
      simp only [score,Var.spread,Var.count,h.length_eq,(h.filter (missing F)).length_eq]
    rw [List.length_cons,List.length_cons,total,total,value,ih.1,ih.2]
    exact ⟨rfl,rfl⟩
  | perm h _ ih => exact ⟨h.length_eq.trans ih.1,(total_perm h _).trans ih.2⟩

variable {k l : Nat}
def aligned (out : Output) (s : Axis) (u : Var.Cover k l) : Prop :=
  Similar (u.us.map (fun v => (Shadows.A u.shape).map v.src))
    ((List.range u.i).flatMap (fun _ => sections out s))

theorem aligned.energy_eq {out s} {e : Entry k} (h : aligned out s e.witness) (F : Family) :
    common*common * influence out F s =
      (bucket k).length * (bucket k).length * energy F e := by
  let u := e.witness
  have matchSize := u.source.length_eq
  simp only [Var.repeated,Draw.length_flat,List.length_map,const,List.length_range] at matchSize
  have factor : common = u.factor * (u.i * (bucket k).length) :=
    u.exactFactor.trans (congrArg (u.factor * ·) matchSize)
  have both := Similar.totals h F
  simp only [List.length_map,Draw.length_flat,const,List.length_range,Draw.total_flat,Witness.total_map] at both
  have equal : total u.us (fun x => Var.spread (Shadows.A u.shape) (Shadows.srcMark F x)) =
      u.i * total (sections out s) (score F) := by
    rw [← both.2]
    apply Sampling.congr
    intro x _
    exact (spread_marked x.src F _ u.right).symm
  unfold influence energy
  dsimp only
  unfold u at factor equal
  rw [factor,equal,both.1]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

inductive Placement (out : Output) (k : Nat) : List Axis → List (Entry k) → Prop where
  | nil : Placement out k [] []
  | cons {s ss e es} : aligned out s e.witness → Placement out k ss es →
      Placement out k (s::ss) (e::es)

theorem Placement.total_energy {out k ss es} (ok : Placement out k ss es) (F : Family) :
    common*common * total ss (influence out F) =
      (bucket k).length * (bucket k).length * total es (energy F) := by
  induction ok with
  | nil => simp [total]
  | @cons s ss e es h _ ih =>
    rw [total,total,Nat.mul_add,Nat.mul_add,ih,aligned.energy_eq (e:=e) h]

structure Arrangement (c : Cut) where
  axes : Grid
  out : Output
  grid : ((Var.grid axes).map out).Perm (bucket c.k)
  es : List (Entry c.k)
  order : es.map Entry.d = c.ds
  placement : Placement out c.k (axesOf [] axes) es

def Arrangement.geometry {c} (a : Arrangement c) : Geometry c :=
  ⟨a.axes,a.out,a.grid,a.es,a.order,fun F => by
    rw [cost_axes]
    exact a.placement.total_energy F⟩

def Layouts (cs : List Cut) : Prop :=
  ∀ c ∈ cs, c.ds ≠ [] → Nonempty (Arrangement c)

theorem layouts {cs} (h : Layouts cs) : Nontrivial cs := by
  intro c hc ne
  obtain ⟨a⟩ := h c hc ne
  exact ⟨a.geometry⟩

end EMC.U.Cuts.Coordinate
#print axioms EMC.U.Cuts.Coordinate.layouts
#check EMC.U.Cuts.Coordinate.layouts
