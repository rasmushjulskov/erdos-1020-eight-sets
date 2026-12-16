import Prices
import ProjectionRows

/-! A projection entry consists of a map number, a weight, and a rule.
Positive terms depend on the deterministic recipes. The subtracted
constant and the choice of rule do not depend on them. -/
namespace EMC.U.Projection.Pricing
open Assembly Scatter
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def pages : List (List Quote) :=
  [batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,
   batch11,batch12,batch13,batch14,batch15,batch16,batch17,batch18,batch19,batch20,batch21,batch22]
theorem pages_ok : pages.flatten = quotes := by
  simp only [pages,List.flatten_cons,List.flatten_nil,List.append_nil,quotes,List.append_assoc]

def atQuote (i : Nat) : Quote :=
  (pages[i / 64]?.getD [])[i % 64]?.getD ⟨116075905175811,8912912,36,36,0,true⟩
def atFixed (i : Nat) : Fixed :=
  anchored[i]?.getD ⟨71414790009221,115882835358342⟩

theorem quote_ok (i : Nat) : Details (atQuote i) := by
  unfold atQuote
  cases h : pages[i / 64]? with
  | none =>
    simp only [Option.getD_none,List.getElem?_nil]
    exact sound (by decide +kernel)
  | some xs =>
    rw [Option.getD_some]
    cases e : xs[i%64]? with
    | none => exact sound (by decide +kernel)
    | some q =>
      apply checked
      rw [← pages_ok]
      exact List.mem_flatten.mpr ⟨xs,List.mem_of_getElem? h,List.mem_of_getElem? e⟩
theorem fixed_ok (i : Nat) : Dominates (atFixed i) := by
  unfold atFixed
  cases e : anchored[i]? with
  | none => exact fixed_sound (by decide +kernel)
  | some p => exact dominated _ (List.mem_of_getElem? e)

inductive Kind where
  | seven
  | six
  | anchor (i : Nat)
  | quoteAt (i : Nat)
structure Entry where
  id : Nat
  a : Nat
  kind : Kind

def charge (a : Nat) : Kind → Int
  | .seven => (a : Int)*657800
  | .six => (a : Int)*74613
  | .anchor _ => (a : Int)*76153
  | .quoteAt i => (a : Int)*76153 + (1540*(a : Int)*(atQuote i).base)/(atQuote i).count

def expected (e : Entry) := charge e.a e.kind

def regionOK (v : Region) : Kind → Bool
  | .seven | .six => true
  | .anchor i =>
    i < 84 && match v with
    | .p1 => unpack (atFixed i).target == P
    | .q1 => unpack (atFixed i).target == Q
    | .q0low => unpack (atFixed i).target == X
    | .q0high => false
  | .quoteAt i =>
    i < 1449 && match v with
    | .q0low | .q0high => true
    | _ => !(atQuote i).partialOnly

def ready (v : Region) (e : Entry) : Bool :=
  e.id < 1012 && decide (0 < e.a) && regionOK v e.kind

variable {v : Region} {C : Cert} {t j : Int} {ub : Nat}

theorem anchor_rule {i} (h : regionOK v (.anchor i) = true) :
    Anchor v (unpack (atFixed i).target) := by
  cases v <;> simp only [regionOK,Bool.and_eq_true,beq_iff_eq] at h
  · rw [h.2]; exact .p
  · rw [h.2]; exact .q
  · exact Bool.noConfusion h.2
  · rw [h.2]; exact .x

theorem regional {i} (h : regionOK v (.quoteAt i) = true)
    (part : (atQuote i).partialOnly = true) : v = .q0high ∨ v = .q0low := by
  cases v <;> simp [regionOK,part] at *

structure Book (C : Cert) where
  seven : Nat → Recipe C 29 7
  six : Nat → Recipe C 25 6

def caps (B : Book C) (id : Nat) : Kind → Prop
  | .seven | .six => True
  | .anchor i => ∀ s, capCheck ((B.six id).budget s) (unpack (atFixed i).code) = true
  | .quoteAt i => ∀ s, capCheck ((B.six id).budget s) (unpack (atQuote i).code) = true

def linear (B : Book C) (id a : Nat) (k : Kind) (m : Vector) : Int :=
  match k with
  | .seven => (a : Int) * amount (terms (B.seven id)) m
  | .six | .anchor _ => (a : Int) * amount (terms (B.six id)) m
  | .quoteAt i =>
    let q := atQuote i
    (a : Int) * amount (terms (B.six id)) m + Cuts.up (1540*(a : Int)*q.volume) q.count * rate m q.key

def form (B : Book C) (e : Entry) : Form :=
  fun m => linear B e.id e.a e.kind m - H * expected e

theorem transfer {f g : Form} (h : Flexible v f) (eq : ∀ m, g m = f m) : Flexible v g :=
  (funext eq).symm ▸ h

theorem rule (h : Checked C t j ub) (b : Bounds v C) (B : Book C) (e : Entry)
    (ok : ready v e = true) (c : caps B e.id e.kind) : Flexible v (form B e) := by
  rcases e with ⟨id,a,k⟩
  have scope : regionOK v k = true := ((Bool.and_eq_true _ _).mp ok).2
  cases k with
  | seven =>
    refine transfer (row7 h b a (B.seven id)) ?_
    intro m
    simp only [form,linear,expected,charge,Assembly.weighted,liftGap,H,Int.natCast_mul]
    grind
  | six =>
    refine transfer (row6 h b a (B.six id)) ?_
    intro m
    simp only [form,linear,expected,charge,Assembly.weighted,liftGap,H,Int.natCast_mul]
    grind
  | anchor i =>
    refine transfer (anchored_row h b a (B.six id) _ (fixed_ok i) (anchor_rule scope) c) ?_
    intro m
    simp only [form,linear,expected,charge,Assembly.weighted,liftGap,H,Int.natCast_mul]
    grind
  | quoteAt i =>
    refine transfer (quoted_row h b a (B.six id) _ (quote_ok i) (regional scope) c) ?_
    intro m
    simp only [form,linear,expected,charge,premium,(quote_ok i).2.2.1]
    rw [Int.mul_comm H]
    rfl
end EMC.U.Projection.Pricing

namespace EMC.U.Projection.Pricing
open Assembly
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {v : Region} {C : Cert} {t j : Int} {ub : Nat}

def decode (x : Nat) : Entry :=
  let k := x / 1024 % 2048
  ⟨x%1024, x/2097152, if k == 0 then .seven else if k == 1 then .six else
    if k < 86 then .anchor (k-2) else .quoteAt (k-86)⟩

def Audited (v : Region) (C : Cert) (xs : List Entry) :=
  xs.all (ready v) = true ∧ Z C.lift stream = Z xs expected

def Pending (C : Cert) (xs : List Entry) :=
  ∃ B : Book C, (∀ x ∈ xs, caps B x.id x.kind) ∧
    ∀ m : Vector, Z C.columns.flatten (fun c => stream (liftS c) * y m c) =
      Z xs (fun x => linear B x.id x.a x.kind m)

theorem identity_sum (B : Book C) (m : Vector) (xs : List Entry) :
    Z (xs.map (form B)) (fun f => f m) =
      Z xs (fun x => linear B x.id x.a x.kind m) - H * Z xs expected := by
  induction xs with
  | nil => simp [Z]
  | cons x xs ih =>
    rw [List.map_cons,Z,ih,Z,Z,Int.mul_add,form]
    omega

theorem finish {xs : List Entry} (h : Checked C t j ub) (b : Bounds v C)
    (cert : Audited v C xs) (p : Pending C xs) : Lifts v C := by
  obtain ⟨B,hcap,hsum⟩ := p
  refine ⟨xs.map (form B),?_,?_⟩
  · intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact rule h b B x (List.all_eq_true.mp cert.1 x hx) (hcap x hx)
  · intro m
    rw [margin,identity_sum,hsum m,cert.2]
end EMC.U.Projection.Pricing
#print axioms EMC.U.Projection.Pricing.finish
