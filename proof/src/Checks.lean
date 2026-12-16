import Radix
import Dictionary
namespace EMC.U.Projection.Concrete
open Pricing
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def keyPages := P1High.cert.columns.map (List.map key)
def keys := keyPages.flatten
theorem distinct_keys : keys.Nodup := by
  obtain ⟨_,u⟩ := P1High.checked.parts
  rw [keys,keyPages,← List.map_flatten]
  apply List.pairwise_map.mpr
  exact u.spec.1.2.2.imp (fun lt => Nat.ne_of_lt lt)

def located (i : Nat) : Bool :=
  lookup keyPages (address i) == some (atQuote i).key
def extra (x : Entry) : Int :=
  match x.kind with
  | .quoteAt i => surcharge x.a i
  | _ => 0
def correctRow (x : Entry) : Bool :=
  connected x && (match x.kind with
    | .quoteAt i => located i && decide (0 ≤ surcharge x.a i)
    | _ => true)
def limit (x : Entry) : Int := (x.a : Int)*1560780 + extra x
def word (x : Entry) : Int :=
  (x.a : Int) * (histogram x.id : Int) +
    match x.kind with
    | .quoteAt i => place (address i) * surcharge x.a i
    | _ => 0

def goal (c : Nat) := stream (liftS c)
def validWidths (cs : List (List Nat)) : Bool :=
  cs.all (fun page => page.all fun c => decide (0 ≤ goal c ∧ goal c < radix))
def goodWords (xs : List Entry) : Bool := xs.all correctRow && decide (Z xs limit < radix)
def consistent (cs : List (List Nat)) := cs.map (List.map key) == keyPages
end EMC.U.Projection.Concrete
