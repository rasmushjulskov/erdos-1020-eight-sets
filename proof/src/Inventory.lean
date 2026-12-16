import PlanSix00
import PlanSix01
import PlanSix02
import PlanSix03
import PlanSix04
import PlanSix05
import PlanSix06
import PlanSix07
import PlanSix08
import PlanSix09
import PlanSix10
import PlanSix11
import PlanSix12
import PlanSix13
import PlanSix14
import PlanSix15
import PlanSix16
import PlanSix17
import PlanSix18
import PlanSix19
import PlanSix20
import PlanSix21
import PlanSix22
import PlanSix23
import PlanSix24
import PlanSeven00
import PlanSeven01
import PlanSeven02
import PlanSeven03
import PlanSeven04
import PlanSeven05
import PlanSeven06
import PlanSeven07
namespace EMC.U.Projection.Concrete
open Pricing
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
def sixPages : List (List (Frame 25)) := [sixP0,sixP1,sixP2,sixP3,sixP4,sixP5,sixP6,sixP7,sixP8,sixP9,sixP10,sixP11,sixP12,sixP13,sixP14,sixP15,sixP16,sixP17,sixP18,sixP19,sixP20,sixP21,sixP22,sixP23,sixP24]
def sixDefault : Frame 25 := ⟨[7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],[⟨[(2, 0),(1, 1),(0, 2)],6,true⟩,⟨[(10, 5),(9, 4),(8, 3)],10,true⟩],71414790009478⟩
def sixAt (i : Nat) := atPage sixPages sixDefault (i-0)
theorem sixChecked (i : Nat) : sixTest (sixAt i) = true := by
  apply atPage_ok (p:=sixTest) (by decide +kernel)
  simp only [sixPages,List.all_cons,List.all_nil,sixP0OK,sixP1OK,sixP2OK,sixP3OK,sixP4OK,sixP5OK,sixP6OK,sixP7OK,sixP8OK,sixP9OK,sixP10OK,sixP11OK,sixP12OK,sixP13OK,sixP14OK,sixP15OK,sixP16OK,sixP17OK,sixP18OK,sixP19OK,sixP20OK,sixP21OK,sixP22OK,sixP23OK,sixP24OK,Bool.and_self]
theorem sixCount : sixPages.flatten.length = 769 := by decide +kernel
def sevenPages : List (List (Frame 29)) := [sevenP0,sevenP1,sevenP2,sevenP3,sevenP4,sevenP5,sevenP6,sevenP7]
def sevenDefault : Frame 29 := ⟨[3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],[⟨[(2, 0),(1, 1),(0, 2)],6,true⟩],0⟩
def sevenAt (i : Nat) := atPage sevenPages sevenDefault (i-769)
theorem sevenChecked (i : Nat) : sevenTest (sevenAt i) = true := by
  apply atPage_ok (p:=sevenTest) (by decide +kernel)
  simp only [sevenPages,List.all_cons,List.all_nil,sevenP0OK,sevenP1OK,sevenP2OK,sevenP3OK,sevenP4OK,sevenP5OK,sevenP6OK,sevenP7OK,Bool.and_self]
theorem sevenCount : sevenPages.flatten.length = 243 := by decide +kernel
def connected (x : Entry) : Bool :=
  match x.kind with
  | .seven => decide (769 ≤ x.id ∧ x.id < 1012)
  | .six => decide (x.id < 769)
  | .anchor i => x.id < 769 && (sixAt x.id).cap == (atFixed i).code
  | .quoteAt i => x.id < 769 && (sixAt x.id).cap == (atQuote i).code
#print axioms sixChecked
#print axioms sevenChecked
end EMC.U.Projection.Concrete
