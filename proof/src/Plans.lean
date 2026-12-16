import Reservations
namespace EMC.U.Projection.Concrete
open Sampling Deadline Pricing
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

/-! A lower bound on fallback credit at the cut just after p. Count
fourth sites using both ends of the block. The other reserved sites
give a second bound on the combined number of fourth and free sites. -/
def floorAt (f : Frame 25) (p : Point) :=
  let t := p.val+1
  let l := start p
  let h := stop p
  let fourth := max (cnt l f.lasts) (cnt h f.lasts - (h-t))
  let union := max (l - cnt l f.firsts) (t - cnt h f.firsts)
  min (6 + fourth) (max fourth (union - 3))

def screened (f : Frame 25) :=
  points.all fun p => decide (cnt (p.val+1) (unpack f.cap) ≤ floorAt f p)
def sixTest (f : Frame 25) := f.good 6 && screened f
def sevenTest (f : Frame 29) := f.good 7

def atPage {α : Type} (pages : List (List α)) (fallback : α) (i : Nat) :=
  (pages[i/32]?.getD [])[i%32]?.getD fallback

theorem atPage_ok {α : Type} {pages : List (List α)} {fallback : α} {p : α → Bool}
    (first : p fallback = true) (h : pages.all (fun xs => xs.all p) = true) (i : Nat) :
    p (atPage pages fallback i) = true := by
  unfold atPage
  cases e : pages[i/32]? with
  | none => simpa only [Option.getD_none,List.getElem?_nil] using first
  | some xs =>
    rw [Option.getD_some]
    cases z : xs[i%32]? with
    | none => exact first
    | some a => exact List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_of_getElem? e)) a (List.mem_of_getElem? z)

end EMC.U.Projection.Concrete
