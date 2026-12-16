import Couplings
namespace EMC.U.Projection
open Sampling Deadline Coupling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev Small (n : Nat) := List (Fin n)
def ground (n r : Nat) := picks (List.finRange n) r
def disj {n} (x y : Small n) := ∀ i ∈ x, i ∉ y

def FourFree {n} (r : Nat) (G : Small n → Bool) : Prop :=
  ∀ a ∈ ground n r, ∀ b ∈ ground n r, ∀ c ∈ ground n r, ∀ d ∈ ground n r,
    G a = true → G b = true → G c = true → G d = true →
    disj a b → disj a c → disj a d → disj b c → disj b d → disj c d → False

def Upper (n r B : Nat) : Prop :=
  ∀ G : Small n → Bool, FourFree r G → ((ground n r).filter G).length ≤ B

theorem upper29 (h : Lopez29) : Upper 29 7 902980 := h
def Clique (G : Small 25 → Bool) : Prop :=
  ∀ e ∈ ground 25 6, (∀ x ∈ e, x.val < 9) → G e = true

/-- Separate lower-rank inputs, with the stronger one needed only for a
clique on nine labels. No unproved result is introduced as a declaration. -/
def RankSix := Upper 25 6 102487
def RestrictedSix : Prop :=
  ∀ G : Small 25 → Bool, FourFree 6 G → Clique G →
    ((ground 25 6).filter G).length ≤ 100947

structure Lift (n r : Nat) where
  out : Small n → Edge
  legal : ∀ a ∈ ground n r, out a ∈ allEdges
  budget : ∀ a ∈ ground n r, ∀ b ∈ ground n r, ∀ c ∈ ground n r, ∀ d ∈ ground n r,
    disj a b → disj a c → disj a d → disj b c → disj b d → disj c d →
    Fits (out a) (out b) (out c) (out d)

variable {n r : Nat} {F : Family}
def induced (F : Family) (L : Lift n r) := fun x => F (L.out x)

theorem free (sh : Shifted F) (nf : NoFour F) (L : Lift n r) :
    FourFree r (induced F L) := by
  intro a ha b hb c hc d hd ma mb mc md ab ac ad bc bd cd
  exact no_four sh nf ⟨L.legal a ha,ma⟩ ⟨L.legal b hb,mb⟩ ⟨L.legal c hc,mc⟩
    ⟨L.legal d hd,md⟩ (L.budget a ha b hb c hc d hd ab ac ad bc bd cd)

def loss (F : Family) (r : Nat) (f : Small n → Edge) :=
  total (ground n r) (fun u => missed F (f u))

theorem loss_eq (F : Family) (r : Nat) (f : Small n → Edge) :
    loss F r f = ((ground n r).filter (fun u => !(F (f u)))).length := by
  rw [loss,← Sampling.count]
  apply Sampling.congr
  intro u _
  cases h : F (f u) <;> simp [missed,h]

theorem ordinary {B : Nat} (lower : Upper n r B) (sh : Shifted F) (nf : NoFour F)
    (L : Lift n r) : binom n r - B ≤ loss F r L.out := by
  have count := complementary (ground n r) (induced F L)
  have size : (ground n r).length = binom n r := by simp [ground,picks_length]
  have z := lower _ (free sh nf L)
  unfold induced at count z
  rw [← loss_eq] at count
  omega

theorem seven (lower : Lopez29) (sh : Shifted F) (nf : NoFour F)
    (L : Lift 29 7) : 657800 ≤ loss F 7 L.out :=
  (show binom 29 7 - 902980 = 657800 by decide +kernel) ▸ ordinary (upper29 lower) sh nf L

theorem six (lower : RankSix) (sh : Shifted F) (nf : NoFour F)
    (L : Lift 25 6) : 74613 ≤ loss F 6 L.out :=
  (show binom 25 6 - 102487 = 74613 by decide +kernel) ▸ ordinary lower sh nf L

theorem six_clique (lower : RestrictedSix) (sh : Shifted F) (nf : NoFour F)
    (L : Lift 25 6) {T : Edge} (mt : Member F T)
    (cap : ∀ a ∈ ground 25 6, (∀ x ∈ a, x.val < 9) → Earlier (L.out a) T) :
    74613 + 1540 ≤ loss F 6 L.out := by
  have clique : Clique (induced F L) :=
    fun a ha small => sh _ _ (L.legal a ha) mt (cap a ha small)
  have z := lower _ (free sh nf L) clique
  have count := complementary (ground 25 6) (induced F L)
  have size : (ground 25 6).length = 177100 := by
    rw [ground,picks_length,List.length_finRange]; decide +kernel
  unfold induced at count z
  rw [← loss_eq] at count
  omega

theorem relax (sh : Shifted F) (L : Lift n r) (g : Small n → Edge)
    (legal : ∀ a ∈ ground n r, g a ∈ allEdges)
    (after : ∀ a ∈ ground n r, Earlier (L.out a) (g a)) :
    loss F r L.out ≤ loss F r g := by
  apply mono
  intro a ha
  cases h : F (g a) with
  | true =>
    have e := sh _ _ (L.legal a ha) ⟨legal a ha,h⟩ (after a ha)
    simp [missed,h,e]
  | false =>
    cases m : F (L.out a) <;> simp [missed,h,m]

/-- A valid randomized lift with a count z per column. Uniformity here
is an equality of multiplicities for each physical edge, independently
of F. This can cover random tie breaks and repeated outputs. -/
structure Expansion (n r : Nat) (α : Type) where
  draws : List α
  pos : 0 < draws.length
  det : α → Lift n r
  out : α → Small n → Edge
  legal : ∀ i ∈ draws, ∀ u ∈ ground n r, out i u ∈ allEdges
  later : ∀ i ∈ draws, ∀ u ∈ ground n r, Earlier ((det i).out u) (out i u)

def samples {α : Type} (L : Expansion n r α) :=
  L.draws.flatMap fun i => (ground n r).map (fun u => (i,u))

theorem lower_average {α : Type} (sh : Shifted F) (L : Expansion n r α)
    (M : Nat) (all : ∀ i ∈ L.draws, M ≤ loss F r (L.det i).out) :
    L.draws.length * M ≤ total (samples L) (fun z => missed F (L.out z.1 z.2)) := by
  rw [← const]
  simp only [samples,Draw.total_flat,Witness.total_map]
  apply mono
  intro i hi
  exact Nat.le_trans (all i hi) (relax sh (L.det i) (L.out i) (L.legal i hi) (L.later i hi))

structure Term where
  c : Nat
  z : Nat

def liftsum (F : Family) (terms : List Term) :=
  total terms (fun p => p.z * (2654208 / wt p.c) * holes F (key p.c))

def Uniform {α : Type} (L : Expansion n r α) (terms : List Term) : Prop :=
  (∀ e ∈ allEdges, ∃ t ∈ terms, e ∈ bucket (key t.c)) ∧
  ∀ t ∈ terms, ∀ e ∈ bucket (key t.c),
    2654208 * multiplicity (samples L) (fun x => L.out x.1 x.2) e =
    L.draws.length * (t.z * (2654208 / wt t.c))

theorem projected_row {α : Type} (sh : Shifted F) (L : Expansion n r α)
    (M : Nat) (all : ∀ i ∈ L.draws, M ≤ loss F r (L.det i).out)
    (terms : List Term) (uni : Uniform L terms) :
    2654208 * M ≤ liftsum F terms := by
  let f := fun z : α × Small n => L.out z.1 z.2
  have support : ∀ z ∈ samples L, f z ∈ terms.flatMap (fun t => bucket (key t.c)) := by
    intro z hz
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact List.mem_flatMap.mpr (uni.1 _ (L.legal i hi _ hu))
  have bound := Nat.le_trans (lower_average sh L M all) (fiber F (samples L) f _ support)
  apply Nat.le_of_mul_le_mul_left _ L.pos
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
  rw [List.filter_flatMap,Draw.total_flat,liftsum,← Sampling.mul,← Sampling.mul]
  apply mono
  intro t ht
  rw [← Sampling.mul,← Nat.mul_assoc L.draws.length,Nat.mul_comm _ (holes _ _),holes,← const]
  apply mono
  intro e he
  exact Nat.le_of_eq (uni.2 t ht e (List.mem_filter.mp he).1)

end EMC.U.Projection
#print axioms EMC.U.Projection.seven
#print axioms EMC.U.Projection.six
#print axioms EMC.U.Projection.six_clique
#print axioms EMC.U.Projection.projected_row
#check EMC.U.Projection.projected_row
