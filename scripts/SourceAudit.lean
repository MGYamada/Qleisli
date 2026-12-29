import Lean

/-!
Build-time source policy for the pinned Lean frontend. The executable package
does not import this module. Every project import used during elaboration must
have been produced by this same check in a fresh, isolated search path.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/

open Lean Elab

namespace SourceAudit

structure Module where
  name : String
  imports : Array String
  deriving ToJson, FromJson

def testOnly (name : Name) := (`QleisliKernel.Tests).isPrefixOf name

def transport (name : Name) :=
  name == `Main || (`Protocol).isPrefixOf name ||
    (name != `Cli && (`Cli).isPrefixOf name)

def reference (name : Name) := (`Qleisli.Semantics).isPrefixOf name

def owned (name : Name) :=
  (`QleisliKernel).isPrefixOf name || transport name

def canonicalName (name : Name) :=
  !name.isAnonymous && name.components.all (fun c => c.isStr && !c.getString!.isEmpty &&
    c.getString!.toList.all (fun ch => ch.isAlphanum || ch == '_'))

def pathFor (name : Name) : System.FilePath :=
  let dir := if reference name then "lean" else "lean-kernel"
  dir ++ "/" ++ name.toString.replace "." "/" ++ ".lean"

def reject {α : Type} (input : Parser.InputContext) (stx : Syntax) (reason : String) : IO α := do
  let p := stx.getPos?.getD 0
  let a := input.fileMap.toPosition p
  let b := input.fileMap.toPosition (stx.getTailPos?.getD p)
  throw <| IO.userError s!"{input.fileName}:{a.line}:{a.column}-{b.line}:{b.column}: {reason}"

def checkLog (name : Name) (step : String) (log : MessageLog) (forLake := false) : IO Unit := do
  for msg in log.reportedPlusUnreported do
    if msg.severity != .information then
      throw <| IO.userError s!"{name}: {step}: {← msg.toString}"
  -- Preserve Lean's --json stream for Lake, including #check and #print
  -- axioms. The separate private worker uses stdout for its own reply.
  if forLake then
    for msg in log.unreported do
      unless msg.isSilent do IO.println (← msg.toJson).compress

/-- Review explicit imports exactly. Lean 4.35 also inserts Init and meta Init. -/
def checkedHeader (name : Name) (forLake := false) :
    IO (Parser.InputContext × HeaderSyntax × Parser.ModuleParserState × Array Name) := do
  let file := pathFor name
  let input := Parser.mkInputContext (← IO.FS.readFile file) file.toString
  let (header, state, log) ← Parser.parseHeader input
  checkLog name "header parse" log forLake
  if state.recovering || header.raw.hasMissing then
    reject input header.raw "header recovery or missing syntax"
  if HeaderSyntax.isModule header || !header.raw[1].isNone then
    reject input header.raw "only ordinary headers with the implicit prelude are allowed"
  let mut deps := #[]
  for imp in header.raw[2].getArgs do
    unless imp.isOfKind ``Parser.Module.import && imp.getNumArgs == 6 &&
        imp[0].isNone && imp[1].isNone && imp[3].isNone && imp[4].isIdent && imp[5].isNone do
      reject input imp "unexpected import form"
    let dep := imp[4].getId
    -- Do not permit a quoted single component containing a path separator or
    -- a dot to impersonate a namespace, even on a case-insensitive filesystem.
    unless canonicalName dep do
      reject input imp s!"noncanonical import {dep}"
    deps := deps.push dep
  unless deps == (HeaderSyntax.imports header false).map (·.module) do
    reject input header.raw "header and importer disagree"
  return (input, header, state, deps)

def libraryImports : List Name := [
  `Init, `Init.Data.List.Nat.TakeDrop, `Init.Data.List.Zip, `Init.Omega, `Init.System.IO,
  `Std, `Std.Data.TreeMap.Raw.Basic, `Std.Data.TreeMap.Raw.Lemmas, `Std.Data.TreeMap.Raw.WF
]

def auditImports : List Name := [
  `Lean.Util.CollectAxioms, `Lean.Compiler.ImplementedByAttr, `Lean.Compiler.InitAttr,
  `Lean.Compiler.ExternAttr, `Lean.Compiler.NoncomputableAttr, `Lean.Elab.Command
]

def checkEdge (name dep : Name) (all : NameSet) : Except String Unit := do
  if reference name then
    -- Only the direction of these Mathlib reference imports is in scope.
    unless [`Init, `Std, `Mathlib].any (·.isPrefixOf dep) ||
        [`Qleisli.Semantics, `QleisliKernel.Semantics].any
          (fun base => base != dep && base.isPrefixOf dep) do
      throw "complex reference semantics imports checker/transport"
    return
  if libraryImports.contains dep then return
  if name == `Audit && auditImports.contains dep then return
  if transport name && [`Lean.Data.Json.Parser, `Lean.Data.Json].contains dep then return
  unless owned dep && all.contains dep do throw "missing or forbidden kernel import"
  if (`QleisliKernel.Semantics).isPrefixOf name &&
      !(`QleisliKernel.Semantics).isPrefixOf dep then
    throw "reference semantics imports checker/transport"
  if owned name && !testOnly name && testOnly dep then
    throw "production module imports test-only module"
  if (`QleisliKernel).isPrefixOf name && transport dep then
    throw "pure kernel imports transport module"

/-- Reachability from runtime roots is independent of the reduction tests. -/
partial def visit (graph : NameMap (Array Name)) (name : Name) (stack seen : NameSet) :
    IO NameSet := do
  if stack.contains name then throw <| IO.userError s!"cyclic kernel import: {name}"
  if seen.contains name then return seen
  let mut seen := seen.insert name
  for dep in graph.getD name #[] do
    if graph.contains dep then seen ← visit graph dep (stack.insert name) seen
  return seen

/-- Parse all headers and check every edge, including disconnected modules,
before allowing any process to import any project .olean. -/
def plan (names : Array String) : IO (Array Module) := do
  let all := names.foldl (fun s n => s.insert n.toName) ({} : NameSet)
  for root in [`Main, `QleisliKernel, `Tests, `Audit] do
    unless all.contains root do throw <| IO.userError s!"missing kernel root: {root}"
  let mut graph : NameMap (Array Name) := {}
  let mut modules := #[]
  for text in names do
    let name := text.toName
    unless canonicalName name && name.toString == text &&
        (owned name || name == `Tests || name == `Audit ||
        reference name) do
      throw <| IO.userError s!"unaudited kernel source module: {text}"
    let (input, header, _, deps) ← checkedHeader name
    for dep in deps, stx in header.raw[2].getArgs do
      if let .error reason := checkEdge name dep all then
        reject input stx s!"{reason}: {name} -> {dep}"
    if !reference name then
      graph := graph.insert name deps
      modules := modules.push { name := text, imports := deps.map Name.toString : Module }
  let audit := graph.getD `Audit #[]
  unless audit.contains `QleisliKernel && audit.contains `Main do
    throw <| IO.userError "compiled audit must import both QleisliKernel and Main"
  let roots := (graph.getD `Tests #[]).filter testOnly
  let checks := audit.filter testOnly
  unless roots.all checks.contains && checks.all roots.contains do
    throw <| IO.userError "Tests.lean and Audit.lean must import the same test-only roots"
  let pureSet ← visit graph `QleisliKernel {} {}
  let runtime ← visit graph `Main {} pureSet
  let tests ← visit graph `Tests {} {}
  for (name, _) in graph do
    if testOnly name then
      unless tests.contains name do
        throw <| IO.userError s!"test-only module absent from test/audit roots: {name}"
    else if owned name && !runtime.contains name then
      throw <| IO.userError s!"kernel module absent from root import/audit: {name}"
  return modules

/-- Keys are full parser node kinds. Each list allows only immediate atom
children of that kind. Literal payloads are handled separately. -/
abbrev Rules := Std.HashMap String (List String)

def rules : Rules := Id.run do
  let mut table := {}
  for line in (include_str "lean-syntax.txt").splitOn "\n" do
    if !line.isEmpty then
      let kind :: tokens := line.splitOn " " | unreachable!
      table := table.insert kind tokens
  return table

def checkedOption (s : Syntax) : Bool :=
  s.getNumArgs == 4 && s[2].isNone &&
  match s[1].getId with
  | `maxRecDepth => [2048, 10000, 100000].contains (s[3].isNatLit?.getD 0)
  | `maxHeartbeats => [800000, 2000000].contains (s[3].isNatLit?.getD 0)
  | `cbv.maxSteps => s[3].isNatLit? == some 2000000
  | `genSizeOf | `Elab.async => s[3].getAtomVal == "false"
  | _ => false

def checkedConfig (tactic : Name) (config : Syntax) : Bool := Id.run do
  let items := config[0].getArgs
  if items.isEmpty then return true
  unless items.size == 1 do return false
  let item := items[0]![0]
  if tactic == `Lean.Parser.Tactic.decide then
    return item.isOfKind `Lean.Parser.Tactic.posConfigItem && item[1].getId == `kernel
  if tactic == `Lean.Parser.Tactic.simpAll then
    return item.isOfKind `Lean.Parser.Tactic.valConfigItem && item[1].getId == `config &&
      (item[3] matches `(term| { failIfUnchanged := true }))
  return false

def checkSpecial (name : Name) (fixtures : Array String) (parent : Name) (s : Syntax) :
    Except String Unit := do
  match s.getKind with
  | `Lean.Parser.Command.set_option =>
    unless checkedOption s do throw s!"unreviewed option or value for {s[1].getId}"
  | `Lean.Parser.Term.attrInstance =>
    let attr := s[1]
    unless s[0][0].isNone &&
        ((attr.isOfKind `Lean.Parser.Attr.simple && attr[0].getId == `match_pattern &&
          attr[1].isNone) ||
         (attr.isOfKind `Lean.Parser.Attr.simp && (attr.getArgs.extract 1).all Syntax.isNone)) do
      throw s!"unreviewed attribute {attr.getKind} {attr[0].getId}"
  | `Lean.Parser.Command.derivingClass =>
    unless s[0].isNone && s[1].isIdent &&
        [`BEq, `DecidableEq, `Repr, `ReflBEq, `LawfulBEq].contains s[1].getId do
      throw s!"unreviewed deriving handler {s[1].getId}"
  | `Lean.Parser.Tactic.optConfig =>
    unless checkedConfig parent s do throw s!"unreviewed tactic configuration for {parent}"
  | `Lean.guardMsgsCmd =>
    unless name == `Tests && s[2].isNone && s[4].isOfKind `Lean.Parser.Command.printAxioms do
      throw "only the Tests.lean axiom report may be wrapped in #guard_msgs"
  | `Lean.includeStr =>
    unless testOnly name && name.getNumParts == 3 &&
        fixtures.any (fun path => s[1].isStrLit? == some ("../../../" ++ path)) do
      throw "include_str requires an explicit test fixture"
  | _ => return

/-- Walk original syntax, including all choices, interpolation arguments,
nested commands, binders, proof terms, tactics and local declarations. -/
def compilerName (id : Name) : Bool :=
  id.components.any fun part => [`_unsafe_rec, `_redArg, `_boxed].contains part

def syntaxDecl (env : Environment) (id : Name) : Bool := Id.run do
  if id == ``autoParam || compilerName id then return true
  unless (`Lean).isPrefixOf id do return false
  let syntaxName := fun n => (``Lean.Syntax).isPrefixOf n || (``Lean.TSyntax).isPrefixOf n
  if syntaxName id then return true
  -- Include builders outside the Syntax namespace. Use the resolved
  -- declaration, so an unrelated user type named Syntax stays available.
  let some info := env.find? id (skipRealize := true) | return false
  return (info.type.find? fun e => e.constName?.any syntaxName).isSome

def checkDefaults (fileName : String) (env : Environment) : IO Unit := do
  -- Check the declarations added by this module, including private helpers.
  -- Imported defaults supplied by the pinned toolchain remain available.
  let projectDefault := fun (e : Expr) => e.isAutoParam && match e.appArg!.getAppFn.constName? with
    | none => true
    | some n => match env.getModuleIdxFor? n with
      | none => true
      | some i => owned env.header.moduleNames[i]!
  for (id, info) in env.constants.map₂.toList do
    if (info.type.find? projectDefault).isSome ||
        (info.value? true).any (fun value => (value.find? projectDefault).isSome) then
      throw <| IO.userError s!"{fileName}: {id}: project autoParam tactic"

partial def checkSyntax (ctx : Parser.ParserModuleContext) (name : Name) (fixtures : Array String) (s : Syntax)
    (parent := Name.anonymous) (included : Array String := #[]) :
    Except (Syntax × String) (Array String) := do
  let mut included := included
  match s with
  | .missing => throw (s, "missing syntax")
  | .ident _ _ id _ =>
    if compilerName id then throw (s, s!"reserved compiler identifier {id}")
    -- A constructor declaration and its leading-dot spelling do not refer
    -- to an open namespace's constant (e.g. FiniteCodec.Mode.quote).
    unless [`Lean.Parser.Command.ctor, `Lean.Parser.Command.declId,
            `Lean.Parser.Term.dotIdent].contains parent do
      for (target, _) in ResolveName.resolveGlobalName ctx.env ctx.options ctx.currNamespace ctx.openDecls id do
        if syntaxDecl ctx.env target then
          throw (s, s!"forbidden elaborator reference {target}")
    -- These primitives need no special syntax. Retain the independent compiled
    -- axiom and replacement audit even when the reference is indirect.
    if id.isStr && ["sorryAx", "ofReduceBool", "ofReduceNat", "trustCompiler",
        "addDecl", "ParserDescr", "TrailingParserDescr", "unsafe", "partial"].contains
        id.getString! then throw (s, s!"forbidden primitive identifier {id}")
  | .atom .. => throw (s, "unexpected standalone atom")
  | .node _ k children =>
    let some tokens := rules[k.toString]? | throw (s, s!"unreviewed syntax kind {k}")
    if let .error reason := checkSpecial name fixtures parent s then
      throw (s, reason)
    if k == `Lean.includeStr then
      -- checkSpecial already verified the exact fixture and relative prefix.
      let some path := s[1].isStrLit? | throw (s, "expected a literal test fixture")
      included := included.push (path.drop "../../../".length).copy
    let literal := [strLitKind, charLitKind, numLitKind, `fieldIdx,
      `interpolatedStrLitKind, `Lean.Parser.Command.docComment,
      `Lean.Parser.Command.moduleDoc].contains k
    for child in children do
      if let .atom _ value := child then
        unless literal || tokens.contains value do throw (child, s!"unreviewed atom {value} in {k}")
      else
        included ← checkSyntax ctx name fixtures child k included
  return included

structure Request extends Module where
  fixtures : Array String
  output : String
  deriving FromJson

def checkModule (request : Request) (artifacts? : Option (String × String) := none) :
    IO (Nat × Array String) := do
  let name := request.name.toName
  unless canonicalName name && request.name == name.toString && (owned name || name == `Tests) do
    throw <| IO.userError s!"invalid source target {name}"
  let (input, header, initial, deps) ← checkedHeader name artifacts?.isSome
  unless deps.map Name.toString == request.imports do
    reject input header.raw "imports differ from checked plan"
  -- The plan proves closure and reachability. Independently recheck the
  -- boundary even if this low-level worker is called with a forged edge.
  let planned := deps.foldl (fun known dep => known.insert dep) ({} : NameSet)
  for dep in deps, stx in header.raw[2].getArgs do
    if let .error reason := checkEdge name dep planned then
      reject input stx s!"{reason}: {name} -> {dep}"

  -- This is Lean's frontend initializer. Only a freshly checked dependency
  -- closure and the pinned toolchain are on the search path, in a new
  -- one-module process. No plugins, project dynlibs or incremental snapshots.
  initSearchPath (← findSysroot)
  unsafe Lean.enableInitializersExecution
  let opts := Elab.async.set (warningAsError.set (autoImplicit.set {} false) true) true
  let (env, messages) ← processHeaderCore header.startPos header.imports false opts {} input
    (leakEnv := true) (mainModule := name) (package? := some "qleisli_kernel")
    (headerStx? := some header)
  checkLog name "loading approved imports" messages artifacts?.isSome
  let mut state := Command.mkState env {} opts
  let mut ps := initial
  let mut commands := #[]
  let mut included := #[]
  let mut trees := #[]
  repeat
    let scope := state.scopes.head!
    let ctx : Parser.ParserModuleContext := {
      env := state.env, options := scope.opts
      currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, next, log) := Parser.parseCommand input ctx ps {}
    checkLog name "command parse" log artifacts?.isSome
    if next.recovering || cmd.hasMissing then reject input cmd "command recovery or missing syntax"
    let done := cmd.isOfKind ``Parser.Command.eoi
    if done then
      unless next.pos == input.endPos && ps.pos == input.endPos do
        reject input cmd "unconsumed input at end of module"
    else
      if Parser.isTerminalCommand cmd || next.pos <= ps.pos then
        reject input cmd s!"unexpected terminal or stalled command {cmd.getKind}"
      match checkSyntax ctx name request.fixtures cmd (included := included) with
      | .ok paths => included := paths
      | .error (bad, reason) => reject input bad s!"{name}: {reason}"
    let action := Frontend.runCommandElabM (Command.elabCommandTopLevel cmd commands)
    let (_, result) ← action { inputCtx := input } |>.run {
      commandState := { state with snapshotTasks := #[], traceState := {}, messages := {} }
      parserState := next, cmdPos := ps.pos }
    state := result.commandState
    checkLog name "command elaboration" state.messages artifacts?.isSome
    for task in state.snapshotTasks do
      for snapshot in task.get.getAll do
        checkLog name "command elaboration" snapshot.diagnostics.msgLog artifacts?.isSome
    if artifacts?.isSome then
      for tree in state.infoState.substituteLazy.get.trees do
        trees := trees.push tree
    if done then break
    commands := commands.push cmd
    ps := next
  checkDefaults input.fileName state.env
  if name != `Tests then
    let mut env := state.env
    for task in state.codeQualityEntryTasks do
      env := Lean.Linter.codeQualityLogExt.modifyState env fun entries => entries ++ task.get
    writeModule env request.output
    if let some (ileanFile, cFile) := artifacts? then
      let references := Server.findModuleRefs input.fileMap trees (localVars := false)
      let (moduleRefs, decls) ← references.toLspModuleRefs
      let ilean : Server.Ilean := {
        module := name, directImports := Server.collectImports header
        references := moduleRefs, decls }
      IO.FS.writeFile ileanFile (toJson ilean).compress
      let generated ← Compiler.LCNF.emitC name
        |>.toIO' { fileName := input.fileName, fileMap := input.fileMap } { env }
      IO.FS.writeFile cFile generated
  return (commands.size, included)

structure LakeRequest extends Request where
  dependencies : Array String
  deriving FromJson

/-- The only command Lake can issue to the checked frontend is the pinned
package's ordinary module build. Reject extra options, paths and extensions. -/
def lakeModule (args : List String) : IO Unit := do
  let [source, "-o", olean, "-i", ilean, "-c", cFile, "--setup", setupFile, "--json"] := args
    | throw <| IO.userError "unexpected Lean build arguments"
  let setup ← ModuleSetup.load setupFile
  let package ← IO.currentDir
  let build := package / ".lake" / "build"
  let lib := build / "lib" / "lean"
  let name := setup.name
  let relative := name.toString.replace "." "/"
  let options := Json.mkObj [("autoImplicit", .bool false), ("warningAsError", .bool true)]
  unless canonicalName name && owned name && !setup.isModule &&
      setup.imports?.isNone && setup.plugins.isEmpty && setup.dynlibs.isEmpty &&
      setup.package? == some "qleisli_kernel" && toJson setup.options == options &&
      source == (package / (relative ++ ".lean")).toString &&
      olean == (lib / (relative ++ ".olean")).toString &&
      ilean == (lib / (relative ++ ".ilean")).toString &&
      cFile == (build / "ir" / (relative ++ ".c")).toString &&
      setupFile == (build / "ir" / (relative ++ ".setup.json")).toString &&
      (← IO.getEnv "LEAN_PATH") == some lib.toString do
    throw <| IO.userError s!"unexpected module setup for {name}"
  let tool := (← IO.appPath).parent.get!
  let raw ← IO.FS.readFile (tool / "plans" / name.toString)
  let request : LakeRequest ← IO.ofExcept (Json.parse raw >>= fromJson?)
  unless request.name == name.toString && request.output == olean do
    throw <| IO.userError s!"unplanned build for {name}"
  -- The private loader resolves ordinary imports itself. Require Lake's
  -- transitive artifact choices to agree before loading any project module.
  let required := request.dependencies.foldl (fun s n => s.insert n.toName) ({} : NameSet)
  let receipts := tool / "results"
  let mut count := 0
  for (dep, imported) in setup.importArts do
    let path := lib / (dep.toString.replace "." "/" ++ ".olean")
    unless required.contains dep && imported.toArrays == #[#[path]] do
      throw <| IO.userError s!"unexpected import artifact for {name}: {dep}"
    unless ← (receipts / dep.toString / "ok").pathExists do
      throw <| IO.userError s!"missing audited dependency for {name}: {dep}"
    count := count + 1
  unless count == request.dependencies.size do
    throw <| IO.userError s!"incomplete import artifacts for {name}"
  -- Create a unique attempt before any project command can elaborate. Lake
  -- must call once per planned module, including the small bootstrap roots.
  let receipt := receipts / name.toString
  if ← receipt.pathExists then
    throw <| IO.userError s!"duplicate audited Lake frontend invocation for {name}"
  IO.FS.createDir receipt
  IO.FS.writeFile (receipt / "args") (toJson args).compress
  IO.Process.setCurrentDir package.parent.get!
  let result ← checkModule request.toRequest (some (ilean, cFile))
  IO.FS.writeFile (receipt / "ok") (toJson result).compress

def readRequest {α} [FromJson α] : IO α := do
  IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd) >>= fromJson?)

end SourceAudit

def main (args : List String) : IO Unit := do
  match args with
  | ["plan"] => IO.println (toJson (← SourceAudit.plan (← SourceAudit.readRequest))).compress
  | ["check"] => IO.println (toJson (← SourceAudit.checkModule (← SourceAudit.readRequest))).compress
  | _ => SourceAudit.lakeModule args
