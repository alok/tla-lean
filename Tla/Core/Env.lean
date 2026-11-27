import Std.Data.HashMap
import Std.Data.HashSet
import Tla.Syntax.Ast
import Tla.Core.Value
import Tla.Core.StdModules

/-!
# TLA+ Module Environment, Loader & Action Splitter (`Tla.Core.Env`)

Builds the resolved runtime environment (`EvalEnv`) from parsed TLA+ ASTs and `ModelConfig`:
- Multi-file module loading across search paths (`EXTENDS`, `INSTANCE`/`WITH`, `LOCAL`, nested submodules)
- Flat variable slot table (`varNames : Array String`, `varIndex : Std.HashMap String Nat`)
- Constant binding (`C = val`, `C = [Mod] val`), operator lookup overrides (`Op(a, b) = val`),
  and operator substitutions (`Op <- Target`, `Op <- [Mod] Target`)
- `SPECIFICATION` decomposition into `(Init, Next, subscript, fairness)`
- Top-level `Next` disjunct action splitter (`splitNextActions`) preserving exact TLA+ operator
  names for `pstack/statechart` and counterexample trace labels.
-/

namespace Tla.Core

open Tla.Syntax
open TlaValue

/-- Resolved named `INSTANCE M WITH ...` target. -/
structure InstantiatedModule where
  aliasName    : String
  moduleName   : String
  params       : Array OpParam
  substs       : Array InstanceSubst
  opDefs       : Std.HashMap String OpDef
  localOpDefs  : Std.HashMap String OpDef
  subInstances : Std.HashMap String String  -- nested alias -> qualified key in `env.instances`
  deriving Inhabited

/-- Fairness constraint extracted from `SPECIFICATION` (`WF_v(A)` or `SF_v(A)`). -/
structure FairnessClause where
  isStrong  : Bool
  subscript : Expr
  action    : Expr
  deriving Repr, BEq, Inhabited

/-- Components extracted from a `SPECIFICATION` operator definition. -/
structure SpecComponents where
  initExpr      : Option Expr := none
  nextExpr      : Option Expr := none
  subscriptExpr : Option Expr := none
  fairness      : Array FairnessClause := #[]
  temporalProps : Array Expr := #[]
  deriving Repr, Inhabited

/-- A single top-level action disjunct split from `Next`, preserving exact operator naming
    for `pstack/statechart` and trace step labeling. -/
structure ActionDisjunct where
  name  : String
  expr  : Expr
  index : Nat
  deriving Repr, Inhabited

/-- Complete resolved evaluation environment for a TLA+ specification and model configuration. -/
structure EvalEnv where
  rootModuleName    : String
  varNames          : Array String := #[]
  varIndex          : Std.HashMap String Nat := {}
  constants         : Std.HashMap String TlaValue := {}
  moduleConstants   : Std.HashMap (String × String) TlaValue := {}
  opDefs            : Std.HashMap String OpDef := {}
  moduleOpDefs      : Std.HashMap (String × String) OpDef := {}
  opOverrides       : Std.HashMap String String := {}
  moduleOpOverrides : Std.HashMap (String × String) String := {}
  opArgOverrides    : Std.HashMap String (Array (Array TlaValue × TlaValue)) := {}
  instances         : Std.HashMap String InstantiatedModule := {}
  activeStdModules  : Std.HashSet String := {}
  assumptions       : Array AssumeDecl := #[]
  config            : ModelConfig := {}
  maxSetSize        : Nat := defaultMaxSetSize
  modelRanks        : Std.HashMap String UInt32 := {}
  hasCustomOpDefs   : Bool := false
  deriving Inhabited

/-! ### `ConfigValue` Conversion -/

/-- Convert a `.cfg` `ConfigValue` literal into a canonical `TlaValue`. -/
partial def configValueToTlaValue : ConfigValue → TlaValue
  | .int n => .int n
  | .str s => .str s
  | .bool b => .bool b
  | .modelVal name => .modelVal name
  | .set elems => mkSet (elems.map configValueToTlaValue)

/-- Collect all model value names appearing inside a `TlaValue` for deterministic rank assignment. -/
partial def collectModelVals (v : TlaValue) (acc : Array String) : Array String :=
  match v with
  | .modelVal name => acc.push name
  | .set elems | .tuple elems => elems.foldl (fun a e => collectModelVals e a) acc
  | .record fields => fields.foldl (fun a (_, val) => collectModelVals val a) acc
  | .fn entries => entries.foldl (fun a (k, val) => collectModelVals val (collectModelVals k a)) acc
  | _ => acc

/-! ### Multi-File Module Loader (`IO`) -/

/-- Collect all referenced module names (`EXTENDS` and `INSTANCE`) from a `Module` and its submodules. -/
partial def collectReferencedModules (m : Module) : Array String := Id.run do
  let mut refs : Array String := m.extendsList
  for inst in m.instances do
    refs := refs.push inst.moduleName
  for sub in m.submodules do
    refs := refs ++ collectReferencedModules sub
  return refs

/-- Collect nested submodules into a lookup map by module name. -/
partial def collectSubmodules (m : Module) (acc : Std.HashMap String Module) : Std.HashMap String Module :=
  m.submodules.foldl (fun map sub =>
    let map := map.insert sub.name sub
    collectSubmodules sub map) acc

/-- Search for `<modName>.tla` in the ordered search directories. -/
def findModuleFileIO (modName : String) (searchPaths : Array System.FilePath) : IO (Option System.FilePath) := do
  let fileName := modName ++ ".tla"
  for dir in searchPaths do
    let candidate := dir / fileName
    if ← candidate.pathExists then
      return some candidate
  return none

/-- Recursively load all non-standard modules referenced via `EXTENDS` or `INSTANCE` from disk.
    Accepts `parseMod : String → Except String Module` to stay cleanly decoupled from parser internals. -/
partial def loadModuleTreeIO (root : Module) (searchPaths : Array System.FilePath)
    (parseMod : String → Except String Module) : IO (Except TlaError (Std.HashMap String Module)) := do
  let mut loaded : Std.HashMap String Module := {}
  loaded := loaded.insert root.name root
  loaded := collectSubmodules root loaded
  let mut queue : Array String := collectReferencedModules root
  let mut idx : Nat := 0
  while idx < queue.size do
    let modName := queue[idx]!
    idx := idx + 1
    if isStandardModule modName || loaded.contains modName then
      continue
    match ← findModuleFileIO modName searchPaths with
    | none =>
      return .error {
        kind := .moduleError
        message := s!"Cannot find module '{modName}.tla' in search paths."
      }
    | some path =>
      let src ← try
        let text ← IO.FS.readFile path
        pure (Except.ok text)
      catch e =>
        pure (Except.error { kind := .moduleError, message := s!"Failed to read {path}: {e}" })
      match src with
      | .error err => return .error err
      | .ok text =>
        match parseMod text with
        | .error msg =>
          return .error { kind := .moduleError, message := s!"Failed to parse module '{modName}' ({path}): {msg}" }
        | .ok parsed =>
          loaded := loaded.insert modName parsed
          loaded := collectSubmodules parsed loaded
          for ref in collectReferencedModules parsed do
            if !isStandardModule ref && !loaded.contains ref then
              queue := queue.push ref
  return .ok loaded

/-! ### Expression Substitution Helper for `INSTANCE M WITH ...` -/

/-- Apply syntactic `INSTANCE WITH` substitutions (`target <- replacement`) to an `Expr`,
    respecting lexical shadowing from quantifiers, `LET`, `LAMBDA`, and function bounds. -/
partial def substExpr (substMap : Std.HashMap String Expr) (e : Expr) : Expr :=
  if substMap.isEmpty then e
  else
    let dropNames (names : Array Ident) : Std.HashMap String Expr :=
      names.foldl (fun m n => m.erase n) substMap
    let boundNames (b : Bound) : Array Ident :=
      match b.pattern with
      | .var n => #[n]
      | .tuple ns => ns
    match e with
    | .ident name =>
      match substMap.get? name with
      | some repl => repl
      | none => e
    | .apply op args =>
      let args' := args.map (substExpr substMap)
      match substMap.get? op with
      | some (.ident newOp) => .apply newOp args'
      | some (.opRef newOp) => .apply newOp args'
      | _ => .apply op args'
    | .unary op arg => .unary op (substExpr substMap arg)
    | .binary op l r => .binary op (substExpr substMap l) (substExpr substMap r)
    | .conj items b => .conj (items.map (substExpr substMap)) b
    | .disj items b => .disj (items.map (substExpr substMap)) b
    | .product fs => .product (fs.map (substExpr substMap))
    | .ite c t f => .ite (substExpr substMap c) (substExpr substMap t) (substExpr substMap f)
    | .caseExpr arms other =>
      .caseExpr (arms.map fun a => .mk (substExpr substMap a.cond) (substExpr substMap a.body))
        (other.map (substExpr substMap))
    | .letIn defs body =>
      let shadowed := defs.foldl (fun m d =>
        match d with
        | .opDef od => m.erase od.name
        | .instanceDecl inst => match inst.name with | some n => m.erase n | none => m
        | .recursive _ _ => m) substMap
      let defs' := defs.map fun d =>
        match d with
        | .opDef od =>
          let inner := dropNames (od.params.map (·.name))
          .opDef (.mk od.name od.params (substExpr inner od.body) od.isLocal od.isRecursive od.isFuncDef od.span)
        | .instanceDecl inst =>
          let ss := inst.substitutions.map fun s => .mk s.target (substExpr substMap s.expr) s.span
          .instanceDecl (.mk inst.name inst.params inst.moduleName ss inst.isLocal inst.span)
        | other => other
      .letIn defs' (substExpr shadowed body)
    | .lambda params body =>
      .lambda params (substExpr (dropNames params) body)
    | .forallExpr bounds body =>
      let bounds' := bounds.map fun b => .mk b.pattern (substExpr substMap b.domain)
      let inner := bounds.foldl (fun m b => (boundNames b).foldl (·.erase ·) m) substMap
      .forallExpr bounds' (substExpr inner body)
    | .existsExpr bounds body =>
      let bounds' := bounds.map fun b => .mk b.pattern (substExpr substMap b.domain)
      let inner := bounds.foldl (fun m b => (boundNames b).foldl (·.erase ·) m) substMap
      .existsExpr bounds' (substExpr inner body)
    | .unboundedQuant isF isT vars body =>
      .unboundedQuant isF isT vars (substExpr (dropNames vars) body)
    | .choose pat domOpt body =>
      let domOpt' := domOpt.map (substExpr substMap)
      let ns := match pat with | .var n => #[n] | .tuple ns => ns
      .choose pat domOpt' (substExpr (dropNames ns) body)
    | .setEnum elems => .setEnum (elems.map (substExpr substMap))
    | .setFilter b pred =>
      let b' := .mk b.pattern (substExpr substMap b.domain)
      .setFilter b' (substExpr (dropNames (boundNames b)) pred)
    | .setMap body bounds =>
      let bounds' := bounds.map fun b => .mk b.pattern (substExpr substMap b.domain)
      let inner := bounds.foldl (fun m b => (boundNames b).foldl (·.erase ·) m) substMap
      .setMap (substExpr inner body) bounds'
    | .tuple elems => .tuple (elems.map (substExpr substMap))
    | .fnConstruct bounds body =>
      let bounds' := bounds.map fun b => .mk b.pattern (substExpr substMap b.domain)
      let inner := bounds.foldl (fun m b => (boundNames b).foldl (·.erase ·) m) substMap
      .fnConstruct bounds' (substExpr inner body)
    | .fnSet d r => .fnSet (substExpr substMap d) (substExpr substMap r)
    | .fnApply f args => .fnApply (substExpr substMap f) (args.map (substExpr substMap))
    | .record fs => .record (fs.map fun (k, v) => (k, substExpr substMap v))
    | .recordSet fs => .recordSet (fs.map fun (k, v) => (k, substExpr substMap v))
    | .fieldAccess r f => .fieldAccess (substExpr substMap r) f
    | .except f us =>
      let us' := us.map fun u =>
        let path' := u.path.map fun p =>
          match p with
          | .field n => .field n
          | .index args => .index (args.map (substExpr substMap))
        .mk path' (substExpr substMap u.value)
      .except (substExpr substMap f) us'
    | .boxAction a s => .boxAction (substExpr substMap a) (substExpr substMap s)
    | .angleAction a s => .angleAction (substExpr substMap a) (substExpr substMap s)
    | .weakFairness s a => .weakFairness (substExpr substMap s) (substExpr substMap a)
    | .strongFairness s a => .strongFairness (substExpr substMap s) (substExpr substMap a)
    | .label n ps b => .label n ps (substExpr (dropNames ps) b)
    | .subexpr sels =>
      .subexpr (sels.map fun sel =>
        match sel with
        | .name id args => .name id (args.map (substExpr substMap))
        | .boundArgs args => .boundArgs (args.map (substExpr substMap))
        | other => other)
    | _ => e

/-! ### Environment Construction (`buildEnv`) -/

/-- Add standard module and its transitive dependencies to `activeStdModules`. -/
private partial def activateStdModule (name : String) (active : Std.HashSet String) : Std.HashSet String :=
  if active.contains name then active
  else
    let active := active.insert name
    (stdModuleDeps name).foldl (fun a dep => activateStdModule dep a) active

/-- Resolve a module's non-local (and optionally local) declarations into `EvalEnv`. -/
private partial def linkModule (mod : Module) (isRoot : Bool)
    (allMods : Std.HashMap String Module)
    (visited : Std.HashSet String)
    (env : EvalEnv) : EvalM (EvalEnv × Std.HashSet String) := do
  if visited.contains mod.name then
    return (env, visited)
  let mut vis := visited.insert mod.name
  let mut cur := env
  -- 1. Process EXTENDS in declaration order
  for extName in mod.extendsList do
    if isStandardModule extName then
      cur := { cur with activeStdModules := activateStdModule extName cur.activeStdModules }
    else
      match allMods.get? extName with
      | some extMod =>
        let (cur', vis') ← linkModule extMod false allMods vis cur
        cur := cur'
        vis := vis'
      | none =>
        return ← evalErr s!"Extended module '{extName}' not found." .moduleError
  -- 2. Register variables in declaration order (deduplicated)
  for vd in mod.variables do
    if !cur.varIndex.contains vd.name then
      let idx := cur.varNames.size
      cur := {
        cur with
        varNames := cur.varNames.push vd.name
        varIndex := cur.varIndex.insert vd.name idx
      }
  -- 3. Register operator definitions (respecting `LOCAL`)
  for od in mod.opDefs do
    cur := { cur with moduleOpDefs := cur.moduleOpDefs.insert (mod.name, od.name) od }
    if isRoot || !od.isLocal then
      cur := { cur with opDefs := cur.opDefs.insert od.name od }
  -- 4. Process `INSTANCE` declarations
  for inst in mod.instances do
    if !isRoot && inst.isLocal then
      continue
    if isStandardModule inst.moduleName then
      cur := { cur with activeStdModules := activateStdModule inst.moduleName cur.activeStdModules }
      match inst.name with
      | some aliasName =>
        let im : InstantiatedModule := {
          aliasName
          moduleName := inst.moduleName
          params := inst.params
          substs := inst.substitutions
          opDefs := {}
          localOpDefs := {}
          subInstances := {}
        }
        cur := { cur with instances := cur.instances.insert aliasName im }
      | none => pure ()
    else
      match allMods.get? inst.moduleName with
      | none =>
        return ← evalErr s!"Instanced module '{inst.moduleName}' not found." .moduleError
      | some targetMod =>
        -- Build substitution map for `WITH` clauses
        let mut sMap : Std.HashMap String Expr := {}
        for s in inst.substitutions do
          sMap := sMap.insert s.target s.expr
        -- Collect all public + local ops of targetMod (plus its extended non-local ops)
        let (targetEnv, _) ← linkModule targetMod true allMods {} {
          rootModuleName := targetMod.name
          maxSetSize := cur.maxSetSize
        }
        -- Activate any standard modules used by the instanced module
        let mut actStd := cur.activeStdModules
        for sm in targetEnv.activeStdModules.toList do
          actStd := actStd.insert sm
        cur := { cur with activeStdModules := actStd }
        match inst.name with
        | none =>
          -- Unnamed INSTANCE: import all non-local ops with substitutions applied
          for (_, od) in targetEnv.opDefs.toList do
            if !od.isLocal then
              let paramNames := od.params.map (·.name)
              let sMap' := paramNames.foldl (fun m n => m.erase n) sMap
              let body' := substExpr sMap' od.body
              let od' := OpDef.mk od.name od.params body' false od.isRecursive od.isFuncDef od.span
              cur := { cur with opDefs := cur.opDefs.insert od.name od' }
        | some aliasName =>
          -- Named INSTANCE `Alias(p...) == INSTANCE M WITH ...`
          let mut pubOps : Std.HashMap String OpDef := {}
          let mut locOps : Std.HashMap String OpDef := {}
          for (_, od) in targetEnv.opDefs.toList do
            if od.isLocal then
              locOps := locOps.insert od.name od
            else
              pubOps := pubOps.insert od.name od
          let mut subInsts : Std.HashMap String String := {}
          for (subName, subIm) in targetEnv.instances.toList do
            let qualKey := aliasName ++ "!" ++ subName
            cur := { cur with instances := cur.instances.insert qualKey subIm }
            subInsts := subInsts.insert subName qualKey
          let im : InstantiatedModule := {
            aliasName
            moduleName := inst.moduleName
            params := inst.params
            substs := inst.substitutions
            opDefs := pubOps
            localOpDefs := locOps
            subInstances := subInsts
          }
          cur := { cur with instances := cur.instances.insert aliasName im }
  -- 5. Collect assumptions from root and extended modules
  for assm in mod.assumptions do
    cur := { cur with assumptions := cur.assumptions.push assm }
  return (cur, vis)

/-- Build a complete `EvalEnv` from a root `Module`, pre-loaded dependency modules, and `ModelConfig`. -/
def buildEnv (root : Module)
    (loadedModules : Std.HashMap String Module := {})
    (config : ModelConfig := {})
    (maxSetSize : Nat := defaultMaxSetSize) : EvalM EvalEnv := do
  let allMods := collectSubmodules root (loadedModules.insert root.name root)
  let initEnv : EvalEnv := {
    rootModuleName := root.name
    config
    maxSetSize
  }
  let (linked, _) ← linkModule root true allMods {} initEnv
  let mut env := linked
  -- Bind constants and operator overrides from `ModelConfig`
  let mut modelNames : Array String := #[]
  for ca in config.constants do
    let val := configValueToTlaValue ca.value
    modelNames := collectModelVals val modelNames
    match ca.args with
    | some argVals =>
      let argTla := argVals.map configValueToTlaValue
      let prev := env.opArgOverrides.getD ca.name #[]
      env := { env with opArgOverrides := env.opArgOverrides.insert ca.name (prev.push (argTla, val)) }
    | none =>
      match ca.module with
      | some modName =>
        env := { env with moduleConstants := env.moduleConstants.insert (modName, ca.name) val }
      | none =>
        env := { env with constants := env.constants.insert ca.name val }
  for ov in config.overrides do
    match ov.module with
    | some modName =>
      env := { env with moduleOpOverrides := env.moduleOpOverrides.insert (modName, ov.name) ov.target }
    | none =>
      env := { env with opOverrides := env.opOverrides.insert ov.name ov.target }
  -- Detect whether any user-defined operator or override uses an infix/prefix symbol name
  -- (e.g. `-`, `+`, `++`, `-.`) so `evalBinary`/`evalUnary` can skip custom lookup in O(1) when false.
  let isSymbolOpName (s : String) : Bool :=
    match s.toList with
    | [] => false
    | c :: _ => !(c.isAlpha || c == '_')
  let mut hasCustom := false
  for (name, _) in env.opDefs.toList do
    if isSymbolOpName name then hasCustom := true
  if !hasCustom then
    for ((_, name), _) in env.moduleOpDefs.toList do
      if isSymbolOpName name then hasCustom := true
  if !hasCustom then
    for (name, _) in env.opOverrides.toList do
      if isSymbolOpName name then hasCustom := true
  if !hasCustom then
    for (name, _) in env.opArgOverrides.toList do
      if isSymbolOpName name then hasCustom := true
  -- Assign deterministic 0-based TLC ranks to model values
  let mut ranks : Std.HashMap String UInt32 := {}
  let mut nextRank : UInt32 := 0
  for mn in modelNames do
    if !ranks.contains mn then
      ranks := ranks.insert mn nextRank
      nextRank := nextRank + 1
  env := { env with modelRanks := ranks, hasCustomOpDefs := hasCustom }
  return env

/-- Load all referenced modules from disk and construct `EvalEnv`. -/
def buildEnvIO (root : Module) (searchPaths : Array System.FilePath)
    (parseMod : String → Except String Module)
    (config : ModelConfig := {})
    (maxSetSize : Nat := defaultMaxSetSize) : IO (Except TlaError EvalEnv) := do
  match ← loadModuleTreeIO root searchPaths parseMod with
  | .error e => return .error e
  | .ok loaded => return buildEnv root loaded config maxSetSize

/-! ### `SPECIFICATION` Decomposition -/

/-- Follow 0-arity operator aliases in `env` (respecting overrides) without infinite loops. -/
def lookupZeroArityOp (env : EvalEnv) (name : String) : Option OpDef :=
  let resolved := env.opOverrides.getD name name
  match env.opDefs.get? resolved with
  | some od => if od.params.isEmpty && !od.isFuncDef then some od else none
  | none => none

/-- Decompose a `SPECIFICATION` expression (e.g. `Init /\ [][Next]_vars /\ WF_vars(Step)`)
    into `Init`, `Next`, subscript, fairness clauses, and extra temporal properties. -/
partial def extractSpecComponentsFromExpr (env : EvalEnv) (expr : Expr)
    (visited : Std.HashSet String := {}) : SpecComponents := Id.run do
  let rec walk (e : Expr) (vis : Std.HashSet String) (acc : SpecComponents) : SpecComponents :=
    match e with
    | .conj items _ =>
      items.foldl (fun a item => walk item vis a) acc
    | .label _ _ body =>
      walk body vis acc
    | .unary .always inner =>
      match inner with
      | .boxAction act sub =>
        let nextExpr := match acc.nextExpr with
          | none => some act
          | some prev => some (.conj #[prev, act] false)
        { acc with nextExpr, subscriptExpr := acc.subscriptExpr <|> some sub }
      | _ =>
        { acc with temporalProps := acc.temporalProps.push e }
    | .weakFairness sub act =>
      { acc with fairness := acc.fairness.push { isStrong := false, subscript := sub, action := act } }
    | .strongFairness sub act =>
      { acc with fairness := acc.fairness.push { isStrong := true, subscript := sub, action := act } }
    | .ident name =>
      if vis.contains name then
        let initExpr := match acc.initExpr with
          | none => some e
          | some prev => some (.conj #[prev, e] false)
        { acc with initExpr }
      else
        match lookupZeroArityOp env name with
        | some od =>
          -- Only unfold if the operator body contains temporal constructs (`[]`, `WF`, `SF`, `<>`)
          -- or conjunctions containing them; otherwise keep `Init` as-is!
          if hasTemporalOp env od.body (vis.insert name) then
            walk od.body (vis.insert name) acc
          else
            let initExpr := match acc.initExpr with
              | none => some e
              | some prev => some (.conj #[prev, e] false)
            { acc with initExpr }
        | none =>
          let initExpr := match acc.initExpr with
            | none => some e
            | some prev => some (.conj #[prev, e] false)
          { acc with initExpr }
    | _ =>
      let initExpr := match acc.initExpr with
        | none => some e
        | some prev => some (.conj #[prev, e] false)
      { acc with initExpr }
  return walk expr visited {}
where
  hasTemporalOp (env : EvalEnv) (e : Expr) (vis : Std.HashSet String) : Bool :=
    match e with
    | .unary .always _ | .unary .eventually _
    | .weakFairness _ _ | .strongFairness _ _
    | .boxAction _ _ | .angleAction _ _ => true
    | .binary .leadsTo _ _ | .binary .plusArrow _ _ => true
    | .conj items _ | .disj items _ => items.any (hasTemporalOp env · vis)
    | .label _ _ b => hasTemporalOp env b vis
    | .ident name =>
      if vis.contains name then false
      else match lookupZeroArityOp env name with
        | some od => hasTemporalOp env od.body (vis.insert name)
        | none => false
    | _ => false

/-- Decompose a named `SPECIFICATION` operator from `env`. -/
def extractSpecComponents (env : EvalEnv) (specName : String) : EvalM SpecComponents := do
  match lookupZeroArityOp env specName with
  | none =>
    evalErr s!"SPECIFICATION operator '{specName}' is not defined." .configError
  | some od =>
    return extractSpecComponentsFromExpr env od.body (Std.HashSet.ofList [specName])

/-- Resolve `(InitExpr, NextExpr, SubscriptOpt, Fairness)` from `env.config`
    (supporting both `INIT`/`NEXT` and `SPECIFICATION`). -/
def resolveInitNext (env : EvalEnv) : EvalM (Expr × Expr × Option Expr × Array FairnessClause) := do
  match env.config.specification with
  | some specName =>
    let comps ← extractSpecComponents env specName
    let initE ← match comps.initExpr with
      | some e => pure e
      | none => evalErr s!"SPECIFICATION '{specName}' does not specify an Init predicate." .configError
    let nextE ← match comps.nextExpr with
      | some e => pure e
      | none => evalErr s!"SPECIFICATION '{specName}' does not specify a [][Next]_v action." .configError
    return (initE, nextE, comps.subscriptExpr, comps.fairness)
  | none =>
    let initName ← match env.config.init with
      | some n => pure n
      | none => evalErr "Configuration must specify INIT/NEXT or SPECIFICATION." .configError
    let nextName ← match env.config.next with
      | some n => pure n
      | none => evalErr "Configuration must specify NEXT or SPECIFICATION." .configError
    return (.ident initName, .ident nextName, none, #[])

/-! ### Top-Level `Next` Disjunct Action Splitter (`splitNextActions`) -/

/-- Wrap an inner action expression in enclosing existential bounds and `LET` blocks (outermost first). -/
private inductive ActionWrapper where
  | exists_ (bounds : Array Bound)
  | letIn (defs : Array LetDecl)

private def applyWrappers (wrappers : Array ActionWrapper) (core : Expr) : Expr :=
  wrappers.foldr (init := core) fun w acc =>
    match w with
    | .exists_ bs => .existsExpr bs acc
    | .letIn defs => .letIn defs acc

/-- Determine whether an expression is composed of nested named-action disjuncts/existentials
    (such as `System == InitiateProbe \/ \E i \in Nodes \ {0} : PassToken(i)`), as opposed
    to an atomic action whose own body happens to use `\/` over inline guards/assignments
    (such as `Decide(p) == (commit branch) \/ (abort branch)`). -/
private partial def hasNamedActionBranches (env : EvalEnv) (e : Expr) (vis : Std.HashSet String) : Bool :=
  match e with
  | .disj items _ => items.any (isNamedActionLeafOrBranch env · vis)
  | .existsExpr _ body => hasNamedActionBranches env body vis || isNamedActionCall env body
  | .letIn _ body => hasNamedActionBranches env body vis
  | .label _ _ body => hasNamedActionBranches env body vis
  | _ => false
where
  isNamedActionCall (env : EvalEnv) (e : Expr) : Bool :=
    match e with
    | .ident name => (lookupZeroArityOp env name).isSome
    | .apply name _ =>
      let resolved := env.opOverrides.getD name name
      env.opDefs.contains resolved
    | .subexpr _ => true
    | _ => false
  isNamedActionLeafOrBranch (env : EvalEnv) (e : Expr) (vis : Std.HashSet String) : Bool :=
    match e with
    | .disj _ _ | .existsExpr _ _ | .letIn _ _ => hasNamedActionBranches env e vis
    | .label _ _ b => isNamedActionLeafOrBranch env b vis
    | _ => isNamedActionCall env e

/-- Split a `Next` action expression into top-level disjunct actions, preserving exact TLA+
    operator names (`CoordinatorCommit`, `Prepare`, `Hunger`, `Pick`, `Produce`, `Consume`, etc.)
    for `pstack/statechart` and counterexample traces. -/
partial def splitNextActions (env : EvalEnv) (nextExpr : Expr)
    (defaultName : String := "Next") : Array ActionDisjunct := Id.run do
  let mut out : Array ActionDisjunct := #[]
  let rec go (e : Expr) (wrappers : Array ActionWrapper) (curName : String)
      (vis : Std.HashSet String) (isRoot : Bool) (acc : Array ActionDisjunct) : Array ActionDisjunct :=
    match e with
    | .disj items _ =>
      items.foldl (fun a item => go item wrappers curName vis false a) acc
    | .existsExpr bounds body =>
      -- Only descend through `\E` if the body splits into multiple disjuncts or wraps a named action call
      if hasNamedActionBranches env body vis || isDirectNamedCall env body then
        go body (wrappers.push (.exists_ bounds)) curName vis false acc
      else
        acc.push { name := curName, expr := applyWrappers wrappers e, index := acc.size }
    | .letIn defs body =>
      go body (wrappers.push (.letIn defs)) curName vis false acc
    | .label lbl _ body =>
      go body wrappers lbl vis false acc
    | .ident name =>
      let resolved := env.opOverrides.getD name name
      if !vis.contains resolved then
        match lookupZeroArityOp env resolved with
        | some od =>
          if isRoot || hasNamedActionBranches env od.body (vis.insert resolved) then
            go od.body wrappers name (vis.insert resolved) false acc
          else
            acc.push { name, expr := applyWrappers wrappers e, index := acc.size }
        | none =>
          acc.push { name, expr := applyWrappers wrappers e, index := acc.size }
      else
        acc.push { name, expr := applyWrappers wrappers e, index := acc.size }
    | .apply name _ =>
      acc.push { name, expr := applyWrappers wrappers e, index := acc.size }
    | .subexpr sels =>
      let actionLabel :=
        match sels.back? with
        | some (.name id _) => id
        | _ => curName
      acc.push { name := actionLabel, expr := applyWrappers wrappers e, index := acc.size }
    | _ =>
      acc.push { name := curName, expr := applyWrappers wrappers e, index := acc.size }
  out := go nextExpr #[] defaultName {} true #[]
  if out.isEmpty then
    return #[{ name := defaultName, expr := nextExpr, index := 0 }]
  return out
where
  isDirectNamedCall (env : EvalEnv) (e : Expr) : Bool :=
    match e with
    | .ident name => name.contains '!' || (lookupZeroArityOp env name).isSome
    | .apply name _ =>
      name.contains '!' || env.opDefs.contains (env.opOverrides.getD name name)
    | .subexpr _ => true
    | .label _ _ b => isDirectNamedCall env b
    | _ => false

end Tla.Core
