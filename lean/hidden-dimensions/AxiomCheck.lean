import LeanHidden
import Geomlib
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut own : Array Name := #[]
  let mods := env.header.moduleNames
  let data := env.header.moduleData
  for i in [0:mods.size] do
    let m := mods[i]!
    if (`Geomlib).isPrefixOf m || (`LeanHidden).isPrefixOf m then
      for c in data[i]!.constNames do
        match env.find? c with
        | some (ConstantInfo.axiomInfo _) => own := own.push c
        | some (ConstantInfo.thmInfo _) =>
          n := n + 1
          let ax ← liftCoreM (collectAxioms c)
          let ex := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
          if !ex.isEmpty then bad := bad.push (c, ex)
        | _ => pure ()
  logInfo m!"theorems {toString n}, own axioms {own}, bad {bad}"
