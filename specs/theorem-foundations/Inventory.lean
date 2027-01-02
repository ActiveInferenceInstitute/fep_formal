import Lean
-- IMPORTS

/-! Read the kernel declarations from the imported modules. The driver supplies
the complete module list and inserts the appropriate imports above. -/
open Lean

namespace FepInventory

private def emit (record : Json) : IO Unit := IO.println ("FEP_INVENTORY " ++ record.compress)

private def code (env : Environment) (name : Name) : String :=
  if isNoncomputable env name then "noncomputable"
  else match IR.findEnvDecl env name with
    | some (.fdecl _ _ ty _ info) =>
      if info.sorryDep?.isSome then "sorry"
      else if ty == .erased || ty == .void then "erased" else "compiled"
    | some (.extern ..) => "external"
    | none => "unknown"

private abbrev Cache := NameMap (Array Name)

private def summarize (env : Environment) (owners : NameSet) (modName : Name)
    (cache : Cache) : Elab.Command.CommandElabM Cache := do
  let mut seen := cache
  let some idx := env.getModuleIdx? modName | throwError "module not loaded: {modName}"
  let mut count := 0
  for c in env.header.moduleData[idx.toNat]!.constants do
    unless c.isTheorem || c.isAxiom do continue
    unless (env.find? c.name).isSome do throwError "missing declaration: {c.name}"
    let ax ← collectAxioms c.name
    let mut statement : NameSet := {}
    let mut symbols := #[]
    for dep in c.type.getUsedConstants do
      let deps ← match seen.find? dep with
        | some cached => pure cached
        | none => collectAxioms dep
      seen := seen.insert dep deps
      for a in deps do statement := statement.insert a
      if let some i := env.getModuleIdxFor? dep then
        let owner := env.header.moduleNames[i.toNat]!
        if !owners.contains owner then continue
        if let some ci := env.find? dep then
          if ci.isDefinition then
            symbols := symbols.push (toString owner, toString dep, code env dep)
    let range ← findDeclarationRanges? c.name
    let result := c.type.getForallBody.consumeMData.getAppFn.constName?
    emit <| Json.mkObj [
      ("module", toJson modName.toString),
      ("kind", toJson (if c.isAxiom then "axiom" else "theorem")),
      ("name", toJson c.name.toString),
      ("line", toJson (range.map fun r => r.selectionRange.pos.line)),
      ("private", toJson (isPrivateName c.name)),
      ("internal", toJson (privateToUserName c.name).isInternal),
      ("axioms", toJson (ax.map toString)),
      ("statement_axioms", toJson (statement.toArray.map toString)),
      ("conclusion", toJson (result.map toString)),
      ("definitions", toJson symbols)]
    count := count + 1
  emit <| Json.mkObj [("module", toJson modName.toString), ("count", toJson count)]
  return seen

set_option maxHeartbeats 50000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : List String := [] -- MODULES
  let projects : List String := [] -- OWNERS
  let owners := projects.foldl (fun (s : NameSet) n => s.insert n.toName) {}
  let mut cache : Cache := {}
  for name in modules do
    cache ← summarize env owners name.toName cache

end FepInventory
