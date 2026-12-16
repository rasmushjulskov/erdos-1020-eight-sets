import Variation
namespace EMC.U.Assembly
open Projection Cuts
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
/-! An integer numerator proof for the premium, including anchors
whose eligible region is only part of the witness profile. -/
def premium (ts : List Term) (k a N base : Nat) (m : Vector) : Int :=
  (a : Int)*amount ts m + up (1540*(a : Int)*(bucket k).length) N * rate m k -
    ((a : Int)*76153 + (1540*(a : Int)*base)/N)*common

theorem premium_round {k} (ok : Normal k) {N : Nat} (pos : 0 < N) (ts : List Term)
    (a base : Nat) (m : Vector) :
    (a : Int) * premiumGap ts k N base m ≤ (N : Int) * premium ts k a N base m := by
  have hp : (0 : Int) < N := by omega
  have step := up_term (1540*(a : Int)*(bucket k).length) N hp (rate m k)
  have cut := down_term (1540*(a : Int)*base) N hp common
  have scale : (common : Int)*m k = ((bucket k).length : Int)*rate m k := by
    rw [← Int.natCast_mul,← Int.natCast_mul,exact_rate ok]
  have core : (a : Int) * premiumGap ts k N base m =
      (N : Int)*((a : Int)*amount ts m) + 1540*(a : Int)*(bucket k).length*rate m k -
      ((N : Int)*((a : Int)*76153*common) + 1540*(a : Int)*base*common) := by
    unfold premiumGap
    simp only [Int.natCast_mul,Int.natCast_add]
    unfold common at *
    grind
  rw [core,premium,Int.mul_sub (N : Int),Int.mul_add (N : Int),Int.add_mul,Int.mul_add (N : Int)]
  exact Int.sub_le_sub (Int.add_le_add (Int.le_refl _) step)
    (Int.add_le_add (Int.le_refl _) cut)

theorem weighted_premium {v j t b ts k N base} (ok : Normal k) (pos : 0 < N)
    (d : Derived v j t b (premiumGap ts k N base)) (a : Nat) :
    Derived v j t b (premium ts k a N base) :=
  .round a N pos d (premium_round ok pos ts a base)

theorem reindex {v j t b} {α : Type} (xs : List α) (f : α → Form)
    (all : ∀ x ∈ xs, Derived v j t b (f x)) {g : Form}
    (eq : ∀ m, g m = Z xs (fun x => f x m)) : Derived v j t b g := by
  rw [show g = fun m => Z xs (fun x => f x m) from funext eq]
  exact collect xs f all

structure Transfer where
  k : Nat
  l : Nat
  a : Nat

def flow (x : Transfer) (m : Vector) := (x.a : Int) * orderGap x.k x.l m
def Routes (r : Cert) : Prop :=
  ∃ xs : List Transfer, (∀ x ∈ xs, To x.k x.l) ∧
    ∀ m : Vector, margin r orderS r.ord m = Z xs (fun x => flow x m)

theorem order_rows {v j t b r} (routes : Routes r) :
    Derived v j t b (margin r orderS r.ord) := by
  obtain ⟨xs,ok,h⟩ := routes
  apply reindex xs flow _ h
  intro x hx
  exact .round x.a 1 (by decide) (.move (ok x hx)) (fun m => by simp [flow])

/-- For either kind of deadline row give the block layout, global
slot decoding, and the four physical outputs for each joint sample.
The proved local bounds and slack propagation do the remaining work. -/
structure Service (v : Region) where
  vs : List Blocks.Table
  a : Nat
  ss : List (Coupling.Slot (List Blocks.Draw))
  listed : ∀ w ∈ vs, w ∈ Blocks.catalogue
  chain : Blocks.Chain 0 vs
  positions : ∀ z ∈ Blocks.samples vs, ∃ w x y u,
    allows v ss z w ∧ allows v ss z x ∧ allows v ss z y ∧ allows v ss z u ∧
    ∀ t, Deadline.cnt t w + Deadline.cnt t x + Deadline.cnt t y + Deadline.cnt t u =
      Blocks.load vs z (Deadline.cnt t points)
  support : ∀ s ∈ ss, ∀ z ∈ Blocks.samples vs, s.draw z ∈ bucket (key s.col)
  decode : ∀ s ∈ ss, ∀ e ∈ bucket (key s.col), ∃ us : List Blocks.Target,
      Blocks.inputs us = vs.map Blocks.Table.sample ∧ 0 < (us.map Blocks.den).prod ∧
      (∀ z ∈ Blocks.samples vs, s.draw z = e → Blocks.accepts us z = true) ∧
      a * 2654208 * (us.map Blocks.num).prod ≤
        (s.coef * (2654208 / wt s.col)) * (us.map Blocks.den).prod

def charge {v} (x : Service v) := serviceGap x.a x.ss
theorem service_row {v j t b} (x : Service v) : Derived v j t b (charge x) := by
  apply Derived.row (Blocks.samples x.vs) x.a x.ss (Blocks.sample_pos x.listed)
  · intro z hz
    obtain ⟨w,u,y,r,hw,hu,hy,hr,h⟩ := x.positions z hz
    exact ⟨w,u,y,r,Blocks.passes rfl x.chain hz h,hw,hu,hy,hr⟩
  · exact fun s hs => Blocks.product_marginal (x.support s hs) (x.decode s hs)

def Services (v : Region) (g : Form) :=
  ∃ xs : List (Service v), ∀ m, g m = Z xs (fun x => charge x m)
theorem service_rows {v j t b g} (h : Services v g) : Derived v j t b g := by
  obtain ⟨xs,eq⟩ := h
  exact reindex xs charge (fun x _ => service_row x) eq
end EMC.U.Assembly
#print axioms EMC.U.Assembly.weighted_premium
#print axioms EMC.U.Assembly.order_rows
#print axioms EMC.U.Assembly.service_rows
#check EMC.U.Assembly.weighted_premium
#check EMC.U.Assembly.service_rows
