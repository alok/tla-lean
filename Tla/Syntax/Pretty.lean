/-
  Tla/Syntax/Pretty.lean
  Clean TLA+ AST and `.cfg` pretty printer.
  Pure, computable, `autoImplicit = false`.
-/
import Tla.Syntax.Ast

namespace Tla.Syntax

namespace Pretty

def spaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

def escapeString (s : String) : String :=
  Id.run do
    let mut out := "\""
    for c in s.toList do
      match c with
      | '\n' => out := out ++ "\\n"
      | '\t' => out := out ++ "\\t"
      | '\r' => out := out ++ "\\r"
      | '\\' => out := out ++ "\\\\"
      | '"'  => out := out ++ "\\\""
      | c    =>
        if c.toNat == 12 then out := out ++ "\\f"
        else out := out.push c
    return out ++ "\""

def prettyUnaryOp : UnaryOp → String
  | .not              => "~"
  | .neg              => "-"
  | .subset           => "SUBSET "
  | .union            => "UNION "
  | .domain           => "DOMAIN "
  | .enabled          => "ENABLED "
  | .unchanged        => "UNCHANGED "
  | .always           => "[]"
  | .eventually       => "<>"
  | .prime            => "'"
  | .transClosure     => "^+"
  | .reflTransClosure => "^*"
  | .seqClosure       => "^#"
  | .custom op        => op

def isPostfixUnary : UnaryOp → Bool
  | .prime | .transClosure | .reflTransClosure | .seqClosure => true
  | _ => false

def prettyBinaryOp : BinaryOp → String
  | .implies    => "=>"
  | .iff        => "<=>"
  | .leadsTo    => "~>"
  | .plusArrow  => "-+->"
  | .compose    => "\\cdot"
  | .eq         => "="
  | .neq        => "#"
  | .lt         => "<"
  | .gt         => ">"
  | .le         => "<="
  | .ge         => ">="
  | .mem        => "\\in"
  | .notMem     => "\\notin"
  | .subseteq   => "\\subseteq"
  | .subset     => "\\subset"
  | .supseteq   => "\\supseteq"
  | .supset     => "\\supset"
  | .sqsubseteq => "\\sqsubseteq"
  | .sqsupseteq => "\\sqsupseteq"
  | .sqsubset   => "\\sqsubset"
  | .sqsupset   => "\\sqsupset"
  | .cup        => "\\cup"
  | .cap        => "\\cap"
  | .setDiff    => "\\"
  | .range      => ".."
  | .add        => "+"
  | .sub        => "-"
  | .mul        => "*"
  | .div        => "\\div"
  | .fdiv       => "/"
  | .mod        => "%"
  | .pow        => "^"
  | .concat     => "\\o"
  | .mapTo      => ":>"
  | .fnMerge    => "@@"
  | .bagAdd     => "\\oplus"
  | .bagSub     => "\\ominus"
  | .custom op  => op

/-- Exact SANY `(low, high)` precedence range for binary operators. -/
def binaryPrecRange : BinaryOp → Nat × Nat
  | .implies    => (1, 1)
  | .iff | .leadsTo | .plusArrow => (2, 2)
  | .eq | .neq | .lt | .gt | .le | .ge | .mem | .notMem
  | .subseteq | .subset | .supseteq | .supset
  | .sqsubseteq | .sqsupseteq | .sqsubset | .sqsupset => (5, 5)
  | .compose    => (5, 14)
  | .fnMerge    => (6, 6)
  | .mapTo      => (7, 7)
  | .cup | .cap | .setDiff => (8, 8)
  | .range      => (9, 9)
  | .add | .bagAdd => (10, 10)
  | .mod        => (10, 11)
  | .sub | .bagSub => (11, 11)
  | .mul | .div | .fdiv | .concat => (13, 13)
  | .pow        => (14, 14)
  | .custom _   => (5, 14)

/-- Exact SANY `(low, high)` precedence range for unary operators. -/
def unaryPrecRange : UnaryOp → Nat × Nat
  | .not => (4, 4)
  | .always | .eventually | .enabled | .unchanged => (4, 15)
  | .subset | .union | .domain => (10, 13)
  | .neg => (12, 12)
  | .prime | .transClosure | .reflTransClosure | .seqClosure => (15, 15)
  | .custom _ => (4, 15)

def exprLowPrec : Expr → Nat
  | .intLit _ | .decimalLit _ | .strLit _ | .boolLit _
  | .ident _ | .opRef _ | .apply _ _ | .setEnum _ | .setFilter _ _
  | .setMap _ _ | .tuple _ | .fnConstruct _ _ | .fnSet _ _
  | .record _ | .recordSet _ | .except _ _ | .exceptAt
  | .boxAction _ _ | .angleAction _ _ | .weakFairness _ _ | .strongFairness _ _
  | .subexpr _ => 17
  | .fnApply _ _ | .fieldAccess _ _ => 16
  | .unary op _ => (unaryPrecRange op).1
  | .product _ => 10
  | .binary op _ _ => (binaryPrecRange op).1
  | .conj _ _ | .disj _ _ => 3
  | .ite _ _ _ | .caseExpr _ _ | .letIn _ _ | .lambda _ _
  | .forallExpr _ _ | .existsExpr _ _ | .unboundedQuant _ _ _ _
  | .choose _ _ _ | .label _ _ _ => 0

def prettyPattern : BoundPattern → String
  | .var name    => name
  | .tuple names => s!"<<{", ".intercalate names.toList}>>"

def prettyOpParam (p : OpParam) : String :=
  if p.arity == 0 then p.name
  else
    let underscores := ", ".intercalate (List.replicate p.arity "_")
    s!"{p.name}({underscores})"

def prettyConstDecl (d : ConstDecl) : String :=
  if d.arity == 0 then d.name
  else
    let underscores := ", ".intercalate (List.replicate d.arity "_")
    s!"{d.name}({underscores})"

def isAsciiIdentChar (c : Char) : Bool :=
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_'

def isIdentName (s : String) : Bool :=
  !s.isEmpty && (s.toList.all isAsciiIdentChar || s == "ℕ" || s == "ℤ" || s == "ℝ")

def isPostfixDefName (s : String) : Bool :=
  s == "'" || s == "^+" || s == "^*" || s == "^#"

mutual

partial def prettyExprPrec (minPrec : Nat) (e : Expr) : String :=
  let s := prettyExpr e
  if exprLowPrec e < minPrec then s!"({s})" else s

partial def prettyBound : Bound → String
  | .mk pat dom => s!"{prettyPattern pat} \\in {prettyExpr dom}"

partial def prettyBounds (bounds : Array Bound) : String :=
  ", ".intercalate (bounds.toList.map prettyBound)

partial def prettyExceptPath : ExceptPath → String
  | .field name => s!".{name}"
  | .index args => s!"[{", ".intercalate (args.toList.map prettyExpr)}]"

partial def prettyExceptUpdate : ExceptUpdate → String
  | .mk path val =>
    let pStr := String.join (path.toList.map prettyExceptPath)
    s!"!{pStr} = {prettyExpr val}"

partial def prettySelector : SubexprSelector → String
  | .name id args =>
    if args.isEmpty then id
    else s!"{id}({", ".intercalate (args.toList.map prettyExpr)})"
  | .index idx    => toString idx
  | .leftAngle    => "<<"
  | .rightAngle   => ">>"
  | .colon        => ":"
  | .atSign       => "@"
  | .boundArgs xs => s!"({", ".intercalate (xs.toList.map prettyExpr)})"

partial def prettyInstanceSubst : InstanceSubst → String
  | .mk target expr _ => s!"{target} <- {prettyExpr expr}"

partial def prettyInstanceDecl (inst : InstanceDecl) : String :=
  let loc := if inst.isLocal then "LOCAL " else ""
  let head :=
    match inst.name with
    | none => s!"{loc}INSTANCE {inst.moduleName}"
    | some n =>
      let ps :=
        if inst.params.isEmpty then ""
        else s!"({", ".intercalate (inst.params.toList.map prettyOpParam)})"
      s!"{loc}{n}{ps} == INSTANCE {inst.moduleName}"
  if inst.substitutions.isEmpty then head
  else
    let subs := ", ".intercalate (inst.substitutions.toList.map prettyInstanceSubst)
    s!"{head} WITH {subs}"

partial def prettyOpDef (d : OpDef) : String :=
  let loc := if d.isLocal then "LOCAL " else ""
  if d.isFuncDef then
    match d.body with
    | .fnConstruct bounds body =>
      s!"{loc}{d.name}[{prettyBounds bounds}] == {prettyExpr body}"
    | other =>
      s!"{loc}{d.name} == {prettyExpr other}"
  else if !isIdentName d.name && d.params.size == 2 && d.params[0]!.arity == 0 && d.params[1]!.arity == 0 then
    s!"{loc}{d.params[0]!.name} {d.name} {d.params[1]!.name} == {prettyExpr d.body}"
  else if !isIdentName d.name && d.params.size == 1 && d.params[0]!.arity == 0 then
    if isPostfixDefName d.name then
      s!"{loc}{d.params[0]!.name}{d.name} == {prettyExpr d.body}"
    else
      s!"{loc}{d.name} {d.params[0]!.name} == {prettyExpr d.body}"
  else
    let ps :=
      if d.params.isEmpty then ""
      else s!"({", ".intercalate (d.params.toList.map prettyOpParam)})"
    s!"{loc}{d.name}{ps} == {prettyExpr d.body}"

partial def prettyLetDecl : LetDecl → String
  | .opDef d => prettyOpDef d
  | .instanceDecl inst => prettyInstanceDecl inst
  | .recursive decls _ =>
    s!"RECURSIVE {", ".intercalate (decls.toList.map prettyConstDecl)}"

partial def prettyExpr : Expr → String
  | .intLit n => toString n
  | .decimalLit t => t
  | .strLit s => escapeString s
  | .boolLit b => if b then "TRUE" else "FALSE"
  | .ident name => name
  | .opRef op => op
  | .apply op args =>
    s!"{op}({", ".intercalate (args.toList.map prettyExpr)})"
  | .unary op arg =>
    let (lo, hi) := unaryPrecRange op
    if isPostfixUnary op then
      s!"{prettyExprPrec lo arg}{prettyUnaryOp op}"
    else
      s!"{prettyUnaryOp op}{prettyExprPrec (hi + 1) arg}"
  | .binary op lhs rhs =>
    let (_, hi) := binaryPrecRange op
    let lStr := prettyExprPrec (hi + 1) lhs
    let rStr := prettyExprPrec (hi + 1) rhs
    s!"{lStr} {prettyBinaryOp op} {rStr}"
  | .conj items _ =>
    if items.isEmpty then "TRUE"
    else if items.size == 1 then s!"/\\ {prettyExpr items[0]!}"
    else " /\\ ".intercalate (items.toList.map (prettyExprPrec 4))
  | .disj items _ =>
    if items.isEmpty then "FALSE"
    else if items.size == 1 then s!"\\/ {prettyExpr items[0]!}"
    else " \\/ ".intercalate (items.toList.map (prettyExprPrec 4))
  | .product factors =>
    " \\X ".intercalate (factors.toList.map (prettyExprPrec 14))
  | .ite c t e =>
    s!"IF {prettyExpr c} THEN {prettyExpr t} ELSE {prettyExpr e}"
  | .caseExpr arms other =>
    let armStrs := arms.toList.map fun (.mk c b) => s!"{prettyExpr c} -> {prettyExpr b}"
    let allStrs :=
      match other with
      | none => armStrs
      | some o => armStrs ++ [s!"OTHER -> {prettyExpr o}"]
    s!"CASE {" [] ".intercalate allStrs}"
  | .letIn defs body =>
    let defStrs := "\n  ".intercalate (defs.toList.map prettyLetDecl)
    s!"LET {defStrs}\nIN {prettyExpr body}"
  | .lambda params body =>
    s!"LAMBDA {", ".intercalate params.toList} : {prettyExpr body}"
  | .forallExpr bounds body =>
    s!"\\A {prettyBounds bounds} : {prettyExpr body}"
  | .existsExpr bounds body =>
    s!"\\E {prettyBounds bounds} : {prettyExpr body}"
  | .unboundedQuant isForall isTemporal vars body =>
    let q :=
      if isTemporal then (if isForall then "\\AA" else "\\EE")
      else (if isForall then "\\A" else "\\E")
    s!"{q} {", ".intercalate vars.toList} : {prettyExpr body}"
  | .choose pat dom? body =>
    match dom? with
    | none => s!"CHOOSE {prettyPattern pat} : {prettyExpr body}"
    | some dom => s!"CHOOSE {prettyPattern pat} \\in {prettyExpr dom} : {prettyExpr body}"
  | .setEnum elems =>
    "{" ++ ", ".intercalate (elems.toList.map prettyExpr) ++ "}"
  | .setFilter bound pred =>
    "{" ++ s!"{prettyBound bound} : {prettyExpr pred}" ++ "}"
  | .setMap body bounds =>
    "{" ++ s!"{prettyExpr body} : {prettyBounds bounds}" ++ "}"
  | .tuple elems =>
    s!"<<{", ".intercalate (elems.toList.map prettyExpr)}>>"
  | .fnConstruct bounds body =>
    s!"[{prettyBounds bounds} |-> {prettyExpr body}]"
  | .fnSet dom rng =>
    s!"[{prettyExpr dom} -> {prettyExpr rng}]"
  | .fnApply fn args =>
    s!"{prettyExprPrec 16 fn}[{", ".intercalate (args.toList.map prettyExpr)}]"
  | .record fields =>
    let fs := fields.toList.map fun (k, v) => s!"{k} |-> {prettyExpr v}"
    s!"[{", ".intercalate fs}]"
  | .recordSet fields =>
    let fs := fields.toList.map fun (k, v) => s!"{k} : {prettyExpr v}"
    s!"[{", ".intercalate fs}]"
  | .fieldAccess rec field =>
    s!"{prettyExprPrec 16 rec}.{field}"
  | .except fn updates =>
    let us := ", ".intercalate (updates.toList.map prettyExceptUpdate)
    s!"[{prettyExpr fn} EXCEPT {us}]"
  | .exceptAt => "@"
  | .boxAction act sub =>
    s!"[{prettyExpr act}]_{prettyExprPrec 17 sub}"
  | .angleAction act sub =>
    s!"<<{prettyExpr act}>>_{prettyExprPrec 17 sub}"
  | .weakFairness sub act =>
    s!"WF_{prettyExprPrec 17 sub}({prettyExpr act})"
  | .strongFairness sub act =>
    s!"SF_{prettyExprPrec 17 sub}({prettyExpr act})"
  | .label name params body =>
    let ps :=
      if params.isEmpty then ""
      else s!"({", ".intercalate params.toList})"
    s!"{name}{ps} :: {prettyExpr body}"
  | .subexpr sels =>
    "!".intercalate (sels.toList.map prettySelector)

end

def prettySymbolLevel : SymbolLevel → String
  | .constant => "CONSTANT"
  | .variable => "VARIABLE"
  | .state    => "STATE"
  | .action   => "ACTION"
  | .temporal => "TEMPORAL"

partial def prettyAssumeItem : AssumeItem → String
  | .expr e => prettyExpr e
  | .newSym d =>
    let nameStr :=
      if d.arity == 0 then d.name
      else s!"{d.name}({", ".intercalate (List.replicate d.arity "_")})"
    let domStr :=
      match d.domain with
      | none => ""
      | some dom => s!" \\in {prettyExpr dom}"
    s!"NEW {prettySymbolLevel d.level} {nameStr}{domStr}"
  | .nested lbl items concl =>
    let prefix_ := match lbl with | none => "" | some l => s!"{l} :: "
    let hs := ", ".intercalate (items.toList.map prettyAssumeItem)
    s!"{prefix_}ASSUME {hs} PROVE {prettyExpr concl}"

def prettyTheoremStmt : TheoremStmt → String
  | .expr e => prettyExpr e
  | .assumeProve ap =>
    let hs := ", ".intercalate (ap.assumptions.toList.map prettyAssumeItem)
    s!"ASSUME {hs} PROVE {prettyExpr ap.conclusion}"

def prettyProofFact : ProofFact → String
  | .expr e => prettyExpr e
  | .moduleRef name => s!"MODULE {name}"
  | .opRef op => op

def prettyAssumeDecl (a : AssumeDecl) : String :=
  let kw := if a.isAxiom then "AXIOM" else "ASSUME"
  match a.name with
  | none => s!"{kw} {prettyExpr a.expr}"
  | some n => s!"{kw} {n} == {prettyExpr a.expr}"

def prettyTheoremDecl (t : TheoremDecl) : String :=
  let head :=
    match t.name with
    | none => s!"{t.keyword} {prettyTheoremStmt t.statement}"
    | some n => s!"{t.keyword} {n} == {prettyTheoremStmt t.statement}"
  match t.proof with
  | .none => head
  | .obvious _ => s!"{head}\nOBVIOUS"
  | .omitted _ => s!"{head}\nOMITTED"
  | .byFacts isOnly facts defs _ =>
    let onlyStr := if isOnly then "ONLY " else ""
    let fStr := ", ".intercalate (facts.toList.map prettyProofFact)
    let dStr :=
      if defs.isEmpty then ""
      else
        let sep := if fStr.isEmpty then "" else " "
        s!"{sep}DEF {", ".intercalate (defs.toList.map prettyProofFact)}"
    s!"{head}\nBY {onlyStr}{fStr}{dStr}"
  | .steps _ _ _ => s!"{head}\nPROOF (* structured proof *)"

mutual

partial def prettyDecl : Decl → String
  | .constants decls _ =>
    let kw := if decls.size == 1 then "CONSTANT" else "CONSTANTS"
    s!"{kw} {", ".intercalate (decls.toList.map prettyConstDecl)}"
  | .variables decls _ =>
    let kw := if decls.size == 1 then "VARIABLE" else "VARIABLES"
    s!"{kw} {", ".intercalate (decls.toList.map (·.name))}"
  | .recursive decls _ =>
    s!"RECURSIVE {", ".intercalate (decls.toList.map prettyConstDecl)}"
  | .opDef d => prettyOpDef d
  | .instanceDecl inst => prettyInstanceDecl inst
  | .assumeDecl a => prettyAssumeDecl a
  | .theoremDecl t => prettyTheoremDecl t
  | .useOrHide isUse isOnly facts defs _ =>
    let kw := if isUse then "USE" else "HIDE"
    let onlyStr := if isOnly then " ONLY" else ""
    let fStr := ", ".intercalate (facts.toList.map prettyProofFact)
    let dStr :=
      if defs.isEmpty then ""
      else s!" DEF {", ".intercalate (defs.toList.map prettyProofFact)}"
    s!"{kw}{onlyStr} {fStr}{dStr}"
  | .submodule m => prettyModule m

partial def prettyModule (m : Module) : String :=
  Id.run do
    let mut lines : Array String := #[s!"---- MODULE {m.name} ----"]
    if !m.extendsList.isEmpty then
      lines := lines.push s!"EXTENDS {", ".intercalate m.extendsList.toList}"
    for d in m.decls do
      lines := lines.push ""
      lines := lines.push (prettyDecl d)
    lines := lines.push "===="
    return "\n".intercalate lines.toList

end

partial def prettyConfigValue : ConfigValue → String
  | .int n => toString n
  | .str s => escapeString s
  | .bool b => if b then "TRUE" else "FALSE"
  | .modelVal name => name
  | .set elems => "{" ++ ", ".intercalate (elems.toList.map prettyConfigValue) ++ "}"

def prettyModelConfig (cfg : ModelConfig) : String :=
  Id.run do
    let mut lines : Array String := #[]
    if let some s := cfg.specification then
      lines := lines.push s!"SPECIFICATION {s}"
    if let some i := cfg.init then
      lines := lines.push s!"INIT {i}"
    if let some n := cfg.next then
      lines := lines.push s!"NEXT {n}"
    for c in cfg.constants do
      let argsStr :=
        match c.args with
        | none => ""
        | some xs => s!"({", ".intercalate (xs.toList.map prettyConfigValue)})"
      let modStr :=
        match c.module with
        | none => ""
        | some m => s!"[{m}] "
      lines := lines.push s!"CONSTANT {c.name}{argsStr} = {modStr}{prettyConfigValue c.value}"
    for o in cfg.overrides do
      let modStr :=
        match o.module with
        | none => ""
        | some m => s!"[{m}] "
      lines := lines.push s!"CONSTANT {o.name} <- {modStr}{o.target}"
    for inv in cfg.invariants do
      lines := lines.push s!"INVARIANT {inv}"
    for prop in cfg.properties do
      lines := lines.push s!"PROPERTY {prop}"
    for con in cfg.constraints do
      lines := lines.push s!"CONSTRAINT {con}"
    for acon in cfg.actionConstraints do
      lines := lines.push s!"ACTION_CONSTRAINT {acon}"
    if let some sym := cfg.symmetry then
      lines := lines.push s!"SYMMETRY {sym}"
    if let some v := cfg.view then
      lines := lines.push s!"VIEW {v}"
    if let some a := cfg.alias then
      lines := lines.push s!"ALIAS {a}"
    for p in cfg.postconditions do
      lines := lines.push s!"POSTCONDITION {p}"
    if !cfg.checkDeadlock then
      lines := lines.push "CHECK_DEADLOCK FALSE"
    return "\n".intercalate lines.toList

end Pretty

def prettyExpr (e : Expr) : String := Pretty.prettyExpr e
def prettyModule (m : Module) : String := Pretty.prettyModule m
def prettyConfig (cfg : ModelConfig) : String := Pretty.prettyModelConfig cfg

end Tla.Syntax
