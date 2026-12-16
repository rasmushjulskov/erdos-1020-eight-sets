import ExactStatement
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Supplemental inspection of the loaded declarations. Run with the
working directory set to src. This file is outside the proof graph. -/
open Lean
namespace Review
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def allowed : NameSet := .ofList [``propext, ``Classical.choice, ``Quot.sound]

/-- Walk through types and values directly, without using stored axiom lists. -/
def inspect (env : Environment) (roots : Array Name) : CoreM Unit := do
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  let mut todo := roots
  let mut files : NameSet := {}
  repeat
    if todo.isEmpty then break
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.checked.get.find? name
      | throwError "Cannot find {name}"
    if let some idx := env.getModuleIdxFor? name then
      files := files.insert env.header.moduleNames[idx.toNat]!
    if let .axiomInfo _ := ci then
      unless allowed.contains name do throwError "Unexpected axiom {name}"
      axs := axs.insert name
    for used in ci.getUsedConstantsAsSet do
      if !seen.contains used then todo := todo.push used
  IO.println s!"Direct traversal of {roots.size} roots reached {seen.size} constants from {files.size} modules."
  IO.println s!"Axioms reached by traversal {axs.toList}"

def run : CoreM Unit := do
  let env ← getEnv
  let mut mods := 0
  let mut declarations := 0
  let mut theorems := 0
  let mut roots := #[]
  for file in ← System.FilePath.readDir "." do
    unless file.path.extension == some "lean" do continue
    let some mod := file.path.fileStem | throwError "Missing module name"
    let some idx := env.getModuleIdx? mod.toName
      | throwError "Module {mod} is not imported"
    mods := mods + 1
    let data := env.header.moduleData[idx.toNat]!
    for ci in data.constants do
      declarations := declarations + 1
      if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
      if let .thmInfo _ := ci then
        theorems := theorems + 1
        if mod == "ExactStatement" then roots := roots.push ci.name
      for ax in ← collectAxioms ci.name do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {ci.name}"
  unless mods == 2106 && roots.size >= 16 do throwError "Incomplete input"
  IO.println s!"Inspected {declarations} local declarations including {theorems} theorems from {mods} imported modules."
  IO.println "No locally declared axioms. All local axiom lists passed."
  inspect env roots

#eval run
end Review
