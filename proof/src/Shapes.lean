import Shadows
namespace EMC.U.Shadows
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev Pair := List Nat × List Nat

def space (b r d s : Nat) : List Pair :=
  (picks (List.range b) r).reverse.flatMap fun x =>
    (picks (List.range d) s).reverse.map fun y => (x,y)

def early : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x ≤ y) && early xs ys
  | _, _ => false

def precedes (x y : Pair) : Bool := early x.1 y.1 && early x.2 y.2
def shadow (x y : Pair) : Bool :=
  y.1.all (fun z => x.1.contains z) && x.2.all (fun z => y.2.contains z)

theorem shadow_iff {x y : Pair} :
    shadow x y = true ↔ y.1 ⊆ x.1 ∧ x.2 ⊆ y.2 := by
  simp only [shadow,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  rfl

structure Shape where
  b : Nat
  r : Nat
  d : Nat
  s : Nat
  a : Nat

def A (x : Shape) := space x.b x.r x.d x.s
def B (x : Shape) := space x.b (x.r-1) x.d (x.s+1)
def testShape (x : Shape) := passes (A x) (B x) precedes shadow x.a

def shapes : List Shape := [
  ⟨2,1,1,0,8⟩,
  ⟨1,1,2,1,8⟩,
  ⟨4,1,1,0,12⟩,
  ⟨1,1,4,1,12⟩,
  ⟨4,2,1,0,16⟩,
  ⟨1,1,4,2,16⟩,
  ⟨4,3,1,0,12⟩,
  ⟨1,1,4,3,12⟩,
  ⟨4,1,4,1,15⟩,
  ⟨4,1,4,2,16⟩,
  ⟨4,1,4,3,15⟩,
  ⟨4,2,4,1,16⟩,
  ⟨4,2,4,2,16⟩,
  ⟨4,2,4,3,16⟩,
  ⟨4,3,4,1,15⟩,
  ⟨4,3,4,2,16⟩,
  ⟨4,3,4,3,15⟩,
  ⟨4,1,2,1,14⟩,
  ⟨4,2,2,1,16⟩,
  ⟨4,3,2,1,14⟩,
  ⟨2,1,4,1,14⟩,
  ⟨2,1,4,2,16⟩,
  ⟨2,1,4,3,14⟩]
theorem sh0 : testShape ⟨2,1,1,0,8⟩ = true := by decide +kernel
theorem sh1 : testShape ⟨1,1,2,1,8⟩ = true := by decide +kernel
theorem sh2 : testShape ⟨4,1,1,0,12⟩ = true := by decide +kernel
theorem sh3 : testShape ⟨1,1,4,1,12⟩ = true := by decide +kernel
theorem sh4 : testShape ⟨4,2,1,0,16⟩ = true := by decide +kernel
theorem sh5 : testShape ⟨1,1,4,2,16⟩ = true := by decide +kernel
theorem sh6 : testShape ⟨4,3,1,0,12⟩ = true := by decide +kernel
theorem sh7 : testShape ⟨1,1,4,3,12⟩ = true := by decide +kernel
theorem sh8 : testShape ⟨4,1,4,1,15⟩ = true := by decide +kernel
theorem sh9 : testShape ⟨4,1,4,2,16⟩ = true := by decide +kernel
theorem sh10 : testShape ⟨4,1,4,3,15⟩ = true := by decide +kernel
theorem sh11 : testShape ⟨4,2,4,1,16⟩ = true := by decide +kernel
theorem sh12 : testShape ⟨4,2,4,2,16⟩ = true := by decide +kernel
theorem sh13 : testShape ⟨4,2,4,3,16⟩ = true := by decide +kernel
theorem sh14 : testShape ⟨4,3,4,1,15⟩ = true := by decide +kernel
theorem sh15 : testShape ⟨4,3,4,2,16⟩ = true := by decide +kernel
theorem sh16 : testShape ⟨4,3,4,3,15⟩ = true := by decide +kernel
theorem sh17 : testShape ⟨4,1,2,1,14⟩ = true := by decide +kernel
theorem sh18 : testShape ⟨4,2,2,1,16⟩ = true := by decide +kernel
theorem sh19 : testShape ⟨4,3,2,1,14⟩ = true := by decide +kernel
theorem sh20 : testShape ⟨2,1,4,1,14⟩ = true := by decide +kernel
theorem sh21 : testShape ⟨2,1,4,2,16⟩ = true := by decide +kernel
theorem sh22 : testShape ⟨2,1,4,3,14⟩ = true := by decide +kernel

theorem verified (x : Shape) (h : x ∈ shapes) : testShape x = true := by
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sh0
  · exact sh1
  · exact sh2
  · exact sh3
  · exact sh4
  · exact sh5
  · exact sh6
  · exact sh7
  · exact sh8
  · exact sh9
  · exact sh10
  · exact sh11
  · exact sh12
  · exact sh13
  · exact sh14
  · exact sh15
  · exact sh16
  · exact sh17
  · exact sh18
  · exact sh19
  · exact sh20
  · exact sh21
  · exact sh22

theorem twoBlock {x : Shape} (h : x ∈ shapes) (f g : Pair → Bool)
    (down : Down (A x) precedes f) (forced : Forces (A x) (B x) shadow f g) :
    let N := (A x).length
    let M := (B x).length
    let n := ((A x).filter f).length
    let m := ((B x).filter g).length
    16*n*(N-n)*M + x.a*N*((N-n)*M) ≤ x.a*N*(m*N) :=
  sound (verified x h) down forced

end EMC.U.Shadows
#print axioms EMC.U.Shadows.verified
#print axioms EMC.U.Shadows.twoBlock
#check EMC.U.Shadows.twoBlock
