import Carry
/-! Product distributions of physical sublists. Sorting after a union
makes reordering disjoint blocks harmless, even for interleaved groups. -/
namespace EMC.U.Cuts.ProductAxis
open Coordinate Carry Sampling
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def norm (x : Edge) := put x []
def mix (x y : Edge) := norm (x++y)
def collect (x : List Edge) := norm x.flatten

theorem norm_perm (x : Edge) : (norm x).Perm x := by
  simpa only [norm,List.append_nil] using put_perm x []
theorem norm_eq {x y : Edge} (h : x.Perm y) : norm x = norm y :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Fin.ext (Nat.le_antisymm a b))
    (put_sorted x List.Pairwise.nil) (put_sorted y List.Pairwise.nil)
    ((norm_perm x).trans (h.trans (norm_perm y).symm))

theorem norm_id {x : Edge} (h : Carry.sorted x) : norm x = x :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Fin.ext (Nat.le_antisymm a b))
    (put_sorted x List.Pairwise.nil) h (norm_perm x)
theorem mix_perm (x y : Edge) : (mix x y).Perm (x++y) := norm_perm _
theorem mix_comm (x y : Edge) : mix x y = mix y x := norm_eq List.perm_append_comm
theorem assoc (x y z : Edge) : mix (mix x y) z = mix x (mix y z) := by
  apply norm_eq
  exact ((mix_perm x y).append_right z).trans (by rw [List.append_assoc]; exact List.Perm.append_left _ (mix_perm y z).symm)
theorem pull (x y z : Edge) : mix x (mix y z) = mix y (mix x z) := by
  rw [←assoc,mix_comm x y,assoc]
theorem mix_right (x y : Edge) : mix x (norm y) = mix x y :=
  norm_eq (List.Perm.append_left _ (norm_perm _))
theorem mix_left (x y : Edge) : mix (norm x) y = mix x y :=
  norm_eq ((norm_perm _).append_right _)
theorem mix_put (x : Edge) {y : Edge} (h : Carry.sorted y) : mix x y = put x y := by
  exact (norm_eq (put_perm _ _).symm).trans (norm_id (put_sorted _ h))

theorem transpose {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun x => ys.map (f x)).Perm (ys.flatMap fun y => xs.map (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    refine ((List.Perm.refl _).append ih).trans ?_
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ig =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_cons,List.cons_append,
        List.cons_append]
      apply List.Perm.cons
      refine List.Perm.trans ?_ (List.Perm.append_left _ ig)
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _

def dist (p : Plan) := (realize p).map norm
def prod (xs ys : List Edge) := xs.flatMap (fun x => ys.map (mix x))

theorem prod_comm (x y : List Edge) : (prod x y).Perm (prod y x) := by
  refine (transpose x y mix).trans (List.Perm.of_eq ?_)
  exact congrArg (fun f => y.flatMap f) (funext fun b => congrArg (fun f => x.map f)
    (funext fun a => mix_comm a b))

theorem dist_cons (b : Edge) (n : Nat) (p : Plan) :
    dist ((b,n)::p) = prod (picks b n) (dist p) := by
  simp only [dist,prod,realize,List.map_flatMap,List.map_map,Function.comp_def,mix_right]; rfl

theorem dist_append (p q : Plan) : dist (p++q) = prod (dist p) (dist q) := by
  induction p with
  | nil =>
    simp only [List.nil_append,prod,dist,realize,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_map,Function.comp_def,mix_right]
    rfl
  | cons x p ih =>
    obtain ⟨b,n⟩ := x
    rw [List.cons_append,dist_cons,ih,dist_cons]
    simp only [prod,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,← assoc]

theorem dist_perm {p q : Plan} (h : p.Perm q) : (dist p).Perm (dist q) := by
  induction h with
  | nil => exact List.Perm.refl _
  | @cons x a b h ih =>
    change (dist ([x]++a)).Perm (dist ([x]++b))
    rw [dist_append [x] a,dist_append [x] b]
    exact (prod_comm _ _).trans ((List.Perm.flatMap_right _ ih).trans (prod_comm _ _))
  | swap x y p =>
    change (dist ([y]++[x]++p)).Perm (dist ([x]++[y]++p))
    rw [dist_append ([y]++[x]) p,dist_append ([x]++[y]) p,dist_append,dist_append]
    exact List.Perm.flatMap_right _ (prod_comm _ _)
  | trans _ _ a b => exact a.trans b

theorem dist_bucket (k : Nat) : dist (plan k) = bucket k := by
  have h : Carry.sorted points := by unfold Carry.sorted; decide +kernel
  exact (List.map_congr_left (g:=id) (fun x hx => norm_id
    (h.sublist (by simpa only [sites_plan,id] using (realize_mem hx).1)))).trans (List.map_id _)

def axes (ps : List Plan) : Grid := ps.map dist
def output (c : Edge) (xs : List Edge) := mix c xs.flatten

theorem grouped (ps : List Plan) : (Var.grid (axes ps)).map collect = dist ps.flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatten_cons,dist_append,← ih,axes,List.map_cons,Var.grid]
    simp only [prod,List.map_flatMap,List.map_map,Function.comp_def,collect,List.flatten_cons,
      mix_right,axes]
    rfl

theorem foldGrid (ps : List Plan) (i : Plan) (c : Edge) (only : dist i = [c]) :
    (Var.grid (axes ps)).map (output c) = dist (i ++ ps.flatten) := by
  rw [dist_append,only,← grouped,prod,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_map]
  simp only [Function.comp_def,collect,mix_right]; rfl
end EMC.U.Cuts.ProductAxis
