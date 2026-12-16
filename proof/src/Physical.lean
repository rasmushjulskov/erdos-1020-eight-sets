import Profiles
import Shapes
import Variance

namespace EMC.U
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Boolean tensorization for a physical profile. A coordinate can be a
whole block or the cartesian product of two blocks. The latter is a
single coordinate in the independent product. -/
def choices (p : Plan) := p.map fun s => picks s.1 s.2

theorem grid_realize (p : Plan) :
    (Var.grid (choices p)).map List.flatten = realize p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rcases s with ⟨b,k⟩
    change (Var.grid (picks b k :: choices p)).map List.flatten = _
    rw [Var.grid,realize,List.map_flatMap,← ih]
    simp only [List.map_map,Function.comp_def,List.flatten_cons]

theorem spread_preserved {α : Type} (G : List (List α)) (out : List α → Edge)
    (F : Family) (k : Nat) (perm : ((Var.grid G).map out).Perm (bucket k)) :
    holes F k * ((bucket k).length - holes F k) ≤
      Var.cost G (fun u => !(F (out u))) := by
  have n := perm.length_eq
  rw [List.length_map] at n
  have m := (perm.filter (fun e => !(F e))).length_eq
  rw [List.filter_map,List.length_map] at m
  have h := Var.tensor G (fun u => !(F (out u)))
  unfold Var.spread Var.count at h
  unfold holes
  simpa only [Function.comp_def,n,← m] using h

theorem profile_tensor (F : Family) (k : Nat) :
    holes F k * ((bucket k).length - holes F k) ≤
      Var.cost (choices (plan k)) (fun u => !(F u.flatten)) :=
  spread_preserved _ List.flatten F k (by rw [grid_realize];exact List.Perm.refl _)

namespace Shadows

/-- For a rightward comparison the counted class is the missing class.
For a leftward comparison it is the present class, with the local
coordinates already reflected in the two physical maps. -/
def marked (right : Bool) (F : Family) (e : Edge) : Bool :=
  if right then !(F e) else F e

def increasing (right : Bool) (a b : Edge) : Prop :=
  if right then Earlier a b else Earlier b a

theorem marked_mono {F : Family} (sh : Shifted F) {right : Bool} {a b : Edge}
    (sa : a ∈ allEdges) (sb : b ∈ allEdges) (ord : increasing right a b)
    (ha : marked right F a = true) : marked right F b = true := by
  cases right with
  | false => exact sh _ _ sb ⟨sa,ha⟩ ord
  | true =>
    simp only [marked,↓reduceIte,Bool.not_eq_true'] at ha ⊢
    cases m : F b with
    | false => rfl
    | true => have := sh _ _ sa ⟨sb,m⟩ ord; simp [ha] at this

structure Slice (s : Shape) (right : Bool) where
  src : Pair → Edge
  dst : Pair → Edge
  src_ok : ∀ x ∈ A s, src x ∈ allEdges
  dst_ok : ∀ y ∈ B s, dst y ∈ allEdges
  mono : ∀ x ∈ A s, ∀ y ∈ A s, precedes x y = true → increasing right (src x) (src y)
  step : ∀ x ∈ A s, ∀ y ∈ B s, y.1 ⊆ x.1 → x.2 ⊆ y.2 → increasing right (src x) (dst y)

def srcMark {s : Shape} {r : Bool} (F : Family) (u : Slice s r) (x : Pair) :=
  marked r F (u.src x)
def dstMark {s : Shape} {r : Bool} (F : Family) (u : Slice s r) (x : Pair) :=
  marked r F (u.dst x)

theorem slice_bound {F : Family} (sh : Shifted F) {s : Shape} (hs : s ∈ shapes)
    {r : Bool} (u : Slice s r) :
    let N := (A s).length
    let M := (B s).length
    let n := ((A s).filter (srcMark F u)).length
    let m := ((B s).filter (dstMark F u)).length
    16*(N-n)*n*M + s.a*N*(n*M) ≤ s.a*N*(m*N) := by
  let f := fun x => !(srcMark F u x)
  have down : Down (A s) precedes f := by
    intro x hx y hy rel h
    cases z : srcMark F u y with
    | false => simp [f,z]
    | true =>
      have m : srcMark F u x = true :=
        marked_mono sh (u.src_ok y hy) (u.src_ok x hx) (u.mono y hy x hx rel) z
      simp [f,m] at h
  have forced : Forces (A s) (B s) shadow f (dstMark F u) := by
    intro x hx y hy h rel
    obtain ⟨a,b⟩ := shadow_iff.mp rel
    have m : srcMark F u x = true := by simpa [f] using h
    exact marked_mono sh (u.src_ok x hx) (u.dst_ok y hy) (u.step x hx y hy a b) m
  have bound := twoBlock hs f (dstMark F u) down forced
  dsimp only at bound ⊢
  have eq : ((A s).filter (srcMark F u)).length + ((A s).filter f).length =
      (A s).length := complementary _ _
  rw [show (A s).length - ((A s).filter f).length = ((A s).filter (srcMark F u)).length
    by omega] at bound
  rw [show (A s).length - ((A s).filter (srcMark F u)).length = ((A s).filter f).length
    by omega]
  exact bound

theorem average {F : Family} (sh : Shifted F) {s : Shape} (hs : s ∈ shapes)
    {r : Bool} (us : List (Slice s r)) :
    let N := (A s).length
    let M := (B s).length
    let e := total us (fun u => Var.spread (A s) (srcMark F u))
    let n := total us (fun u => ((A s).filter (srcMark F u)).length)
    let m := total us (fun u => ((B s).filter (dstMark F u)).length)
    (16*M)*e + (s.a*N*M)*n ≤ (s.a*N*N)*m := by
  dsimp only
  rw [← Sampling.mul,← Sampling.mul,← Sampling.mul,← Sampling.add]
  apply Sampling.mono
  intro u _
  have bound := slice_bound sh hs u
  dsimp only at bound
  unfold Var.spread Var.count
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound

end Shadows
end EMC.U
#print axioms EMC.U.profile_tensor
#print axioms EMC.U.Shadows.slice_bound
#print axioms EMC.U.Shadows.average
#check EMC.U.Shadows.average
