module

public import Lean

public section

/-!
Audit all kernel declarations in modules rooted at Kirchhoff. Use the private
environment and inspect expressions directly, including opaque bodies. We do
not consult the cached axiom summaries in the imported environment extensions.

The companion Python driver checks the module manifest, filters the inventory
and formats the resulting TSV. The transport here is one JSON array per line.
-/

open Lean

namespace Inventory

abbrev Names := Std.HashSet Name
abbrev Parents := Std.HashMap Name (List Name)

def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def visibility (n : Name) : String :=
  if isPrivateName n then "private"
  else if n.isInternalDetail then "internal"
  else "public"

/-- The dependencies examined by the kernel axiom inspection command. -/
def references (ci : ConstantInfo) : Array Name := Id.run do
  let ids := ci.type.getUsedConstants
  if let some value := ci.value? (allowOpaque := true) then
    return ids ++ value.getUsedConstants
  if let .inductInfo v := ci then return ids ++ v.ctors.toArray
  return ids

structure Entry where
  mod : Name
  decl : Name
  cat : String
  refs : Array Name

/-- Retain duplicate equation lemmas serialized in distinct modules. -/
def entries (env : Environment) (requireTarget : Bool) : IO (Array Entry × Names) := do
  let mut rows := #[]
  let mut names : Names := {}
  let mut foundTarget := false
  let mut foundStatement := false
  for m in env.header.modules, md in env.header.moduleData do
    unless (`Kirchhoff).isPrefixOf m.module do continue
    unless m.hasData && m.importAll do
      throw (IO.userError s!"incomplete private import of {m.module}")
    unless md.constants.size == md.constNames.size do
      throw (IO.userError s!"inconsistent declaration count in {m.module}")
    IO.println (Json.arr #[toJson (toString m.module), toJson md.constants.size] |>.compress)
    for ci in md.constants, name in md.constNames do
      unless ci.name == name && (env.checked.get.find? name).isSome do
        throw (IO.userError s!"missing kernel declaration {ci.name} in {m.module}")
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"forbidden local axiom {ci.name} in {m.module}")
      if requireTarget && ci.name == `Kirchhoff.classical_blowup then
        unless !foundTarget && ci.isTheorem && ci.levelParams.isEmpty &&
            ci.type.consumeMData == .const `Kirchhoff.ClassicalBlowup [] do
          throw (IO.userError s!"wrong target signature for {ci.name}")
        foundTarget := true
      if requireTarget && ci.name == `Kirchhoff.ClassicalBlowup then
        unless !foundStatement && m.module == `Kirchhoff.Statement && ci.isDefinition &&
            ci.levelParams.isEmpty && ci.type.consumeMData == .sort .zero do
          throw (IO.userError s!"wrong statement signature or module for {ci.name}")
        foundStatement := true
      names := names.insert ci.name
      rows := rows.push ({ mod := m.module, decl := ci.name, cat := kind ci,
                           refs := references ci } : Entry)
  if rows.isEmpty then throw (IO.userError "no local declarations")
  if requireTarget && !(foundStatement && foundTarget) then
    throw (IO.userError "expected Kirchhoff.classical_blowup : Kirchhoff.ClassicalBlowup")
  return (rows, names)

/--
Every local type and body is a separate audit root. Traverse the union of
their dependency graphs once. Store reverse edges, with a root name on each
work item for diagnostics. Look up dependencies in the kernel environment.
-/
def inspect (env : Environment) (rows : Array Entry) : IO Parents := do
  let mut todo : List (Name × Name) := []
  let mut parents : Parents := {}
  for row in rows do
    for dep in row.refs do
      unless parents.contains dep do
        parents := parents.insert dep []
        todo := (dep, row.decl) :: todo
  repeat
    let (name, root) :: tail := todo | break
    todo := tail
    let some ci := env.checked.get.find? name
      | throw (IO.userError s!"unknown dependency {name} reachable from {root}")
    if let .axiomInfo _ := ci then
      unless allowed.contains name do
        throw (IO.userError s!"forbidden axiom {name} reachable from {root}")
    for dep in references ci do
      let prev := parents[dep]?
      if prev.isNone then todo := (dep, root) :: todo
      parents := parents.insert dep (name :: prev.getD [])
  return parents

/-- A reverse traversal for each of the three permitted axioms also handles
recursive groups and inductive types with mutually dependent constructors. -/
def reaches (parents : Parents) (seed : Name) : Names := Id.run do
  let mut todo := [seed]
  let mut seen := ({} : Names).insert seed
  repeat
    let name :: tail := todo | break
    todo := tail
    for parent in parents.getD name [] do
      unless seen.contains parent do
        seen := seen.insert parent
        todo := parent :: todo
  return seen

def audit (path : System.FilePath) (requireTarget : Bool) : IO Unit := do
  unless (← (path / "Kirchhoff.olean").pathExists) do
    throw (IO.userError s!"missing {path}/Kirchhoff.olean")
  initSearchPath (← findSysroot) [path]
  let env ← importModules #[{module := `Kirchhoff}] {} (leakEnv := true) (loadExts := false)
  let (rows, names) ← entries env requireTarget
  let parents ← inspect env rows
  let byAxiom := allowed.map fun ax => (ax, reaches parents ax)
  for row in rows do
    let direct := row.refs.filter fun n => names.contains n && n != row.decl
    let axs := byAxiom.filterMap fun (ax, users) =>
      if row.refs.any users.contains then some (toString ax) else none
    IO.println (Json.arr #[toJson (toString row.mod), toJson (toString row.decl),
      toJson row.cat, toJson (visibility row.decl), toJson (direct.map toString), toJson axs]
      |>.compress)
  IO.eprintln s!"Inspected {rows.size} local declarations and {parents.size} distinct dependencies."

end Inventory

def main (args : List String) : IO Unit :=
  match args with
  | [path] => Inventory.audit path false
  | [path, "--require-target"] => Inventory.audit path true
  | _ => throw (IO.userError "expected an olean directory and optional --require-target")
