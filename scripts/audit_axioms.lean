module

meta import Lean
import Lean.Data.Json

/-! Run the registered-case audit with `python3 -B scripts/audit_axioms.py`. -/

open Lean Elab Command

private meta def caseNumber? (mod : Name) : Option Nat := do
  let .str .anonymous "DiskCovering" :: .str .anonymous part :: _ := mod.components | none
  let n ← (part.drop 1).toString.toNat?
  guard (part == s!"N{n}")
  return n

/-- The namespace part of `name`: the components before its first prefix that is itself declared.
Identifiers such as `N2Bound` (and auxiliaries such as `N2Bound.eq_1`) are not namespaces. -/
private meta def namespacePart (declared : Name → Bool) (name : Name) : Name := Id.run do
  let mut pre := Name.anonymous
  for c in name.components do
    let next := pre ++ c
    if declared next then return pre
    pre := next
  return name.getPrefix

/-- A namespace component naming another case (`N<k>` or `N<k>Suffix`, `k ≠ n`). -/
private meta def foreignCaseTag? (n : Nat) (ns : Name) : Option String :=
  ns.components.findSome? fun
    | .str .anonymous tag => do
      guard (tag.startsWith "N")
      let chars := (tag.drop 1).toString.toList
      let digits := chars.takeWhile Char.isDigit
      let m ← (String.ofList digits).toNat?
      guard (m != n && digits.head? != some '0')
      let suffix := chars.drop digits.length
      guard (suffix.isEmpty || suffix.head?.any Char.isUpper)
      return tag
    | _ => none

private meta def sourcePath (mod : Name) : System.FilePath :=
  System.FilePath.mk (mod.toString.replace "." "/" ++ ".lean")

/-- Parse project headers in the compiled closure of the registered results. -/
private meta def auditImports (modules : Array Name) : CommandElabM (NameMap (Array Import)) := do
  let mut headers : NameMap (Array Import) := {}
  for mod in modules do
    if (`DiskCovering).isPrefixOf mod then
      let path := sourcePath mod
      let source ← liftIO <| IO.FS.readFile path
      let (imports, _, messages) ← liftIO <| Lean.Elab.parseImports source path.toString
      if messages.hasErrors then
        let errors ← liftIO <| messages.toList.mapM (m := BaseIO) Message.toString
        throwError "Invalid import header in {path}: {String.intercalate "" errors}"
      for imp in imports do
        if imp.importAll then
          throwError "Forbidden import all in {mod}: {imp.module}"
      if let some n := caseNumber? mod then
        for imp in imports do
          if let some m := caseNumber? imp.module then
            if n != m then
              throwError "Cross-case import: {mod} imports {imp.module}"
      headers := headers.insert mod imports
  return headers

private meta partial def publicModules (headers : NameMap (Array Import))
    (mod : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains mod then return seen
  let mut seen := seen.insert mod
  for imp in (headers.find? mod).getD #[] do
    if imp.isExported && !imp.isMeta then
      seen := publicModules headers imp.module seen
  return seen

private meta def auditContract (env : Environment) (facade : Name) (n : Nat)
    (headers : NameMap (Array Import)) (analytic : Bool) : CommandElabM Unit := do
  let upper := facade ++ `Upper.Cover
  let lower := facade ++ `Lower.Bound
  let completion := facade ++ `Completion
  let bounds := facade ++ `Root.RadiusBounds
  let iso := facade ++ `Root.Isolation
  let imports := (headers.find? completion).getD #[]
  unless imports.any (fun imp => imp.module == upper && imp.isExported && !imp.isMeta) do
    throwError "{completion} must publicly import {upper}"
  unless imports.any (fun imp => imp.module == lower && !imp.isExported && !imp.isMeta) do
    throwError "{completion} must privately import {lower}"
  let exports := publicModules headers facade {}
  if exports.contains lower then
    throwError "{facade} exposes {lower}"
  let members := [
    (facade ++ `covers_optimal, upper),
    (facade ++ `Lower.no_strict_cover, lower),
    (Name.str facade s!"optimalRadius_{n}", completion),
    (facade ++ `radius_pos, bounds),
    (facade ++ `radius_bounds, bounds)] ++
    (if analytic then [] else [(facade ++ `Root.root_exists_unique, iso)])
  for (decl, expected) in members do
    let some (.thmInfo _) := env.find? decl | throwError "Missing theorem {decl}"
    let some idx := env.getModuleIdxFor? decl | throwError "Missing owner for {decl}"
    let owner := env.allImportedModuleNames[idx.toNat]!
    unless owner == expected && (expected == lower || exports.contains owner) do
      throwError "Invalid owner or public visibility for {decl}: expected {expected}, got {owner}"

private meta def readAnalyticCases : CommandElabM (Array Nat) := do
  let text ← liftIO <| IO.FS.readFile (System.FilePath.mk "data/radii.json")
  let decoded : Except String (Array Nat) := do
    let json ← Json.parse text
    let rows ← json.getObjValAs? (Array Json) "cases"
    let mut out : Array Nat := #[]
    for row in rows do
      let n ← row.getObjValAs? Nat "n"
      match row.getObjVal? "analytic_expression" with
      | .ok .null => pure ()
      | .ok (.str _) => out := out.push n
      | .ok other => throw s!"Unexpected analytic_expression for N{n}: {other}"
      | .error err => throw s!"Missing analytic_expression for N{n}: {err}"
    return out
  match decoded with
  | .error err => throwError "Invalid data/radii.json: {err}"
  | .ok cases => return cases

private meta def auditResults (headers : NameMap (Array Import)) (analyticCases : Array Nat) :
    CommandElabM (Array Name) := do
  let env ← getEnv
  let mut results := #[]
  let imports := (headers.find? `DiskCovering.Results).getD #[]
  for imp in imports do
    if let some n := caseNumber? imp.module then
      let facade := Name.str `DiskCovering s!"N{n}"
      unless imp.module == facade && imp.isExported && !imp.isMeta do
        throwError "Register {facade} in DiskCovering.Results using a public import of its facade"
      let exports := publicModules headers facade {}
      let result := s!"optimalRadius_{n}"
      let members := ["radius", "centers", "radius_pos", "radius_bounds", "covers_optimal", result]
      -- Analytic cases expose `radius_eq`; isolated-root cases expose `Root.root_exists_unique`.
      let members := if analyticCases.contains n then
        "radius_eq" :: members else members
      for member in members do
        let decl := Name.str facade member
        unless env.contains decl do
          throwError "Missing public case export {decl}"
        let some idx := env.getModuleIdxFor? decl
          | throwError "Missing public case export {decl}"
        let owner := env.allImportedModuleNames[idx.toNat]!
        unless exports.contains owner do
          throwError "{facade} does not publicly export {decl} from {owner}"
      unless analyticCases.contains n do
        let uniq := facade ++ `Root.root_exists_unique
        let iso := facade ++ `Root.Isolation
        unless env.contains uniq do
          throwError "Missing public isolated-root uniqueness theorem {uniq}"
        let some idx := env.getModuleIdxFor? uniq
          | throwError "Missing owner for public isolated-root uniqueness theorem {uniq}"
        let owner := env.allImportedModuleNames[idx.toNat]!
        unless owner == iso && exports.contains owner do
          throwError "{facade} does not publicly export {uniq} from {iso} (got {owner})"
      results := results.push (Name.str facade result)
  if results.isEmpty then
    throwError "No disk cases registered in DiskCovering.Results"
  return results

/-- Match the private auxiliary names generated by Lean 4.36's native decision tactic. -/
private meta def nativeSite? (mod ax : Name) : Option (Name × String) := do
  let userName ← privateToUserName? ax
  guard (ax == mkPrivateNameCore mod userName)
  let .str (.str (.str parent "_native") tactic) suffix := userName | none
  let "ax" :: indices := suffix.splitOn "_" | none
  guard (!indices.isEmpty && indices.all (fun index =>
    index.toNat?.any (fun n => n > 0 && toString n == index)))
  match tactic with
  | "native_decide" => return (parent, "native_decide")
  | "decide" => return (parent, "decide +native")
  | _ => none

private meta def rangePositions (source : FileMap) (decl : Name) :
    CommandElabM (String.Pos source.source × String.Pos source.source) := do
  let some { range, .. } ← findDeclarationRanges? decl
    | throwError "Missing declaration source range for {decl}"
  let some first := source.source.pos? (source.ofPosition range.pos)
    | throwError "Invalid declaration source range for {decl}"
  let some last := source.source.pos? (source.ofPosition range.endPos)
    | throwError "Invalid declaration source range for {decl}"
  return (first, last)

private meta def auditNative (mod : Name) (ax : AxiomVal) (source : FileMap) :
    CommandElabM Unit := do
  let some (parent, tactic) := nativeSite? mod ax.name
    | throwError "Unapproved axiom {ax.name} declared in {mod}"
  let type := ax.type
  let #[eqType, lhs, rhs] := type.getAppArgs
    | throwError "Unexpected compiler axiom type for {ax.name}"
  let #[_, _] := lhs.getAppArgs
    | throwError "Unexpected compiler axiom type for {ax.name}"
  unless type.isAppOf ``Eq && eqType.isConstOf ``Bool && rhs.isConstOf ``Bool.true &&
      lhs.isAppOf ``Decidable.decide && ax.levelParams.isEmpty && !ax.isUnsafe &&
      !type.hasFVar && !type.hasMVar && !type.hasLooseBVars do
    throwError "Expected a closed Bool decision equality for {ax.name}"

  let (first, last) ← rangePositions source ax.name
  unless source.source.extract first last == tactic do
    throwError "Compiler axiom {ax.name} does not point to a {tactic} tactic"

  let env ← getEnv
  let candidates := [env.find? (mkPrivateNameCore mod parent), env.find? parent].filterMap id
  -- A native decision may prove a subgoal after case splitting or simplification.
  let hasOwner ← candidates.anyM fun check => do
    unless (← findModuleOf? check.name) == some mod do
      return false
    let (parentFirst, parentLast) ← rangePositions source check.name
    unless parentFirst ≤ first && last ≤ parentLast do
      return false
    let referencesAxiom (e : Expr) := (e.find? (·.isConstOf ax.name)).isSome
    if referencesAxiom check.type || (check.value? (allowOpaque := true)).any referencesAxiom then
      return true
    return (← collectAxioms check.name).contains ax.name
  unless hasOwner do
    throwError "No proof owner in {mod} uses {ax.name} at its recorded source range"

private meta def stripLambdas : Expr → Nat → Option Expr
  | e, 0 => some e
  | .lam _ _ body _, k + 1 => stripLambdas body k
  | _, _ => none

/-- Match Lean 4.36's compiler-generated `<Inductive>.ctorIdx._impl` unsafe helper. -/
private meta def isBuiltinCtorIdxImpl (env : Environment) (mod n : Name) (ci : ConstantInfo) : Bool :=
  match n with
  | .str (.str ind "ctorIdx") "_impl" =>
    match env.find? ind with
    | some (.inductInfo indVal) =>
      indVal.numCtors > 1 &&
      (declRangeExt.find? env n).isNone &&
      (declRangeExt.find? env (.str ind "ctorIdx")).isNone &&
      (env.getModuleIdxFor? ind).map (env.allImportedModuleNames[·.toNat]!) == some mod &&
      ci.isUnsafe &&
      Lean.Compiler.getImplementedBy? env (.str ind "ctorIdx") == some n &&
      match ci.value? (allowOpaque := true) with
      | some v =>
        match stripLambdas v (indVal.numParams + indVal.numIndices) with
        | some (.lam _ _ (.app (.app (.const `getObjTagNat _) _) (.bvar 0)) _) => true
        | _ => false
      | none => false
    | _ => false
  | _ => false

/-- Match Lean 4.36's compiler-generated `<Inductive>.ctorIdx` safe wrapper. -/
private meta def isBuiltinCtorIdx (env : Environment) (mod n : Name) : Bool :=
  match n with
  | .str _ "ctorIdx" =>
    match Lean.Compiler.getImplementedBy? env n with
    | some target =>
      target == .str n "_impl" &&
      match env.find? target with
      | some tci => isBuiltinCtorIdxImpl env mod target tci
      | none => false
    | none => false
  | _ => false

private structure PrivateAudit where
  cases : Array Nat := #[]
  modules : NameSet := {}
  declarations : Nat := 0
  nativeAxioms : NameSet := {}

private meta def auditPrivateClosure (env : Environment) (initial : PrivateAudit) :
    CommandElabM PrivateAudit := withEnv env do
  let mut audit := initial
  -- User names of private declarations anywhere in the closure, so `namespacePart` sees them as declared.
  let mut privateNames : NameSet := {}
  for mod in env.allImportedModuleNames, data in env.header.moduleData do
    if (`DiskCovering).isPrefixOf mod then
      for info in data.constants do
        if let some user := privateToUserName? info.name then
          privateNames := privateNames.insert user
  let declared := fun n => env.contains n || privateNames.contains n
  for mod in env.allImportedModuleNames, data in env.header.moduleData do
    if (`DiskCovering).isPrefixOf mod && !audit.modules.contains mod then
      audit := { audit with modules := audit.modules.insert mod,
                            declarations := audit.declarations + data.constants.size }
      unless data.isModule do
        throwError "Expected module-system artifacts for {mod}"
      let mut source : Option FileMap := none
      for info in data.constants do
        if let some n := caseNumber? mod then
          let name := (privateToUserName? info.name).getD info.name
          if let some tag := foreignCaseTag? n (namespacePart declared name) then
            throwError "Cross-case namespace tag {tag} in {name} from {mod}"
          let kernel := (Name.str `DiskCovering s!"N{n}") ++ `Lower.NativeKernel
          let isCompilerAux : Bool :=
            (privateToUserName? info.name).isSome &&
            (name.isInternalDetail ||
              match name with
              | .str (.str _ s) "splitter" => s.startsWith "match_"
              | _ => false)
          if mod == kernel && !kernel.isPrefixOf name && !isCompilerAux then
            throwError "Native kernel declaration {name} is outside {kernel}"
        if let .axiomInfo ax := info then
          let fileMap ← match source with
            | some fileMap => pure fileMap
            | none => do
              pure <| FileMap.ofString (← liftIO <| IO.FS.readFile (sourcePath mod))
          source := some fileMap
          auditNative mod ax fileMap
          audit := { audit with nativeAxioms := audit.nativeAxioms.insert ax.name }
        if info.isUnsafe && !isBuiltinCtorIdxImpl env mod info.name info then
          throwError "Unsafe declaration {info.name} in {mod}"
        if Lean.isExtern env info.name then
          throwError "Forbidden @[extern] declaration {info.name} in {mod}"
        if (Lean.Compiler.getImplementedBy? env info.name).isSome && !isBuiltinCtorIdx env mod info.name then
          throwError "Forbidden @[implemented_by] declaration {info.name} in {mod}"
        if info.type.hasSorry || (info.value? (allowOpaque := true)).any Expr.hasSorry then
          throwError "sorryAx occurs in {info.name} from {mod}"
  return audit

-- Preserve the distinction between string and numeric components of private names.
private abbrev NameComponents := List (Option String × Nat)

private meta def encodeName : Name → NameComponents
  | .anonymous => []
  | .str parent s => encodeName parent ++ [(some s, 0)]
  | .num parent i => encodeName parent ++ [(none, i)]

private meta def decodeName (components : NameComponents) : Name :=
  components.foldl (fun n part => match part with
    | (some s, _) => .str n s
    | (none, i) => .num n i) .anonymous

private meta def readAudit (path : System.FilePath) : CommandElabM PrivateAudit := do
  let file ← liftIO <| IO.FS.readFile path
  let decoded : Except String (Array Nat × Array NameComponents × Nat × Array NameComponents) := do
    let json ← Json.parse file
    let cases ← json.getObjValAs? (Array Nat) "cases"
    let modules ← json.getObjValAs? (Array NameComponents) "modules"
    let declarations ← json.getObjValAs? Nat "declarations"
    let axioms ← json.getObjValAs? (Array NameComponents) "nativeAxioms"
    return (cases, modules, declarations, axioms)
  match decoded with
  | .error err => throwError "Invalid audit snapshot {path}: {err}"
  | .ok (cases, modules, declarations, axioms) =>
    return {
      cases
      modules := modules.foldl (fun s n => s.insert (decodeName n)) {}
      declarations
      nativeAxioms := axioms.foldl (fun s n => s.insert (decodeName n)) {}
    }

private meta def writeAudit (path : System.FilePath) (audit : PrivateAudit) : CommandElabM Unit := do
  let modules := audit.modules.toArray
  let axioms := audit.nativeAxioms.toArray
  for n in modules ++ axioms do
    unless decodeName (encodeName n) == n do
      throwError "Audit snapshot name round-trip failed for {n}"
  let json := Json.mkObj [
    ("cases", toJson audit.cases),
    ("modules", toJson (modules.map encodeName)),
    ("declarations", toJson audit.declarations),
    ("nativeAxioms", toJson (axioms.map encodeName))]
  liftIO <| IO.FS.writeFile path (json.compress ++ "\n")

/-- Each process imports the private closure of one facade. -/
private meta def auditCase (n : Nat) (path : System.FilePath) : CommandElabM Unit := do
  let prior ← readAudit path
  if prior.cases.contains n then
    throwError "Duplicate private audit for N{n}"
  let facade := Name.str `DiskCovering s!"N{n}"
  let analyticCases ← readAnalyticCases
  let env ← liftIO <| importModules #[{ module := facade }] {}
  let headers ← auditImports env.allImportedModuleNames
  auditContract env facade n headers (analyticCases.contains n)
  let audit ← auditPrivateClosure env prior
  unless audit.modules.contains facade do
    throwError "Private audit did not cover {facade}"
  writeAudit path { audit with cases := audit.cases.push n }
  logInfo m!"Private audit passed for {facade}."

/-- Read the declarations of a presentation module without merging private case environments. -/
private meta def presentationDeclarations (mod : Name) : CommandElabM (Array ConstantInfo) := do
  let parts ← liftIO do
    let olean ← findOLean mod
    readModuleDataParts #[olean, olean.addExtension "server", olean.addExtension "private"]
  unless parts.all (fun (data, _) => data.isModule) do
    throwError "Expected module-system artifacts for {mod}"
  -- The public and server parts can represent opaque theorem bodies as axioms.
  let some (data, _) := parts.back? | throwError "Missing private artifact for {mod}"
  return data.constants

private meta def auditPresentation (results : Array Name) (analyticCases : Array Nat) :
    CommandElabM (Array Name) := do
  unless (← presentationDeclarations `DiskCovering).isEmpty do
    throwError "Expected DiskCovering to be an import-only module"
  let env ← getEnv
  let mut expected := #[]
  for result in results do
    let some n := caseNumber? result | throwError "Invalid case result {result}"
    let analytic := analyticCases.contains n
    let name := Name.str `DiskCovering
    let value := name s!"optimalRadius_{n}_value"
    let bounds := name s!"optimalRadius_{n}_bounds"
    unless env.contains bounds do
      throwError "Missing public radius bounds presentation {bounds} for N{n}"
    unless env.contains value == analytic do
      throwError "Unexpected closed-form presentation {value} for N{n}"
    expected := expected ++ (if analytic then #[value] else #[]) ++ #[bounds,
      name s!"optimalRadius_{n}_attained", name s!"covers_{n}_optimal"]
  let mut found : NameSet := {}
  for decl in ← presentationDeclarations `DiskCovering.Results do
    let .thmInfo theoremInfo := decl
      | throwError "Unexpected declaration {decl.name} in DiskCovering.Results"
    unless expected.contains decl.name && env.contains decl.name do
      throwError "Unexpected theorem {decl.name} in DiskCovering.Results"
    if theoremInfo.type.hasSorry || theoremInfo.value.hasSorry then
      throwError "sorryAx occurs in {decl.name}"
    found := found.insert decl.name
  for name in expected do
    unless found.contains name do
      throwError "Missing public presentation theorem {name}"
  return expected

private meta def auditPublic (audit : PrivateAudit) : CommandElabM Unit := do
  let publicEnv ← getEnv
  let analyticCases ← readAnalyticCases
  let publicHeaders ← auditImports publicEnv.allImportedModuleNames
  let results ← auditResults publicHeaders analyticCases
  let aggregators := #[`DiskCovering, `DiskCovering.Results]
  let presentation ← auditPresentation results analyticCases
  unless audit.cases.size == results.size do
    throwError "Expected {results.size} private case audits, got {audit.cases.size}"
  for result in results do
    let some n := caseNumber? result | throwError "Invalid case result {result}"
    unless audit.cases.contains n do
      throwError "Missing private audit for N{n}"
  for (mod, _) in publicHeaders.toList do
    unless aggregators.contains mod || audit.modules.contains mod do
      throwError "No private proof audit covered {mod}"
  let headers ← auditImports (audit.modules.toArray ++ aggregators)
  let standardAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  let mut resultNativeAxioms : NameSet := {}
  for result in results do
    let axioms ← collectAxioms result
    let mut nativeCount : Nat := 0
    for ax in axioms do
      unless standardAxioms.contains ax do
        unless audit.nativeAxioms.contains ax do
          throwError "Unapproved axiom {ax} in {result}"
        nativeCount := nativeCount + 1
        resultNativeAxioms := resultNativeAxioms.insert ax
    let foundational := standardAxioms.filter axioms.contains
    logInfo m!"{result} uses {foundational} and {nativeCount} compiler-native decision axioms."

  for result in presentation do
    for ax in ← collectAxioms result do
      unless standardAxioms.contains ax || audit.nativeAxioms.contains ax do
        throwError "Unapproved axiom {ax} in {result}"
  logInfo m!"Presentation audit passed for {presentation.size} public theorems."

  let caseModules := audit.modules.toArray.countP (fun mod => (caseNumber? mod).isSome)
  logInfo m!"Structure audit passed for {headers.toList.length} source modules and {results.size} case facades. No cross-case imports."
  logInfo m!"Axiom audit passed for {results.size} results, {audit.modules.toArray.size + aggregators.size} project modules \
    ({caseModules} case modules), {audit.declarations} declarations, and {audit.nativeAxioms.toArray.size} \
    compiler-native decision axioms ({resultNativeAxioms.toArray.size} used by the results)."

set_option maxHeartbeats 0 in
run_cmd do
  let some snapshot ← liftIO (IO.getEnv "DISK_COVERING_AUDIT_SNAPSHOT")
    | throwError "Run this audit with python3 -B scripts/audit_axioms.py"
  let path := System.FilePath.mk snapshot
  match ← liftIO (IO.getEnv "DISK_COVERING_AUDIT_CASE") with
  | some caseText =>
    let some n := caseText.toNat? | throwError "Invalid audit case {caseText}"
    auditCase n path
  | none =>
    let audit ← readAudit path
    auditPublic audit
