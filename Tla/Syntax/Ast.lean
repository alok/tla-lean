/-
  Tla/Syntax/Ast.lean
  Complete TLA+ and TLC `.cfg` Abstract Syntax Tree definitions.
  Pure, computable, `autoImplicit = false`.
-/

namespace Tla.Syntax

/-- TLA+ identifier (operator, variable, constant, module, or field name). -/
abbrev Ident := String

/-- 1-based source position with 0-based byte offset. -/
structure Pos where
  line   : Nat := 1
  column : Nat := 1
  offset : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

/-- Half-open / inclusive source span for diagnostics. -/
structure Span where
  start : Pos := {}
  stop  : Pos := {}
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

namespace Span

def dummy : Span := {}

def merge (a b : Span) : Span :=
  { start := a.start, stop := b.stop }

end Span

/-- Syntax error produced by the TLA+ lexer or parser. -/
structure ParseError where
  message : String
  span    : Span := {}
  deriving Repr, BEq, Inhabited

instance : ToString ParseError where
  toString e := s!"{e.message} at line {e.span.start.line}, column {e.span.start.column}"

/-- Unary prefix and postfix TLA+ operators. -/
inductive UnaryOp where
  | not              -- ~, \lnot, \neg, ¬
  | neg              -- -, -. (unary minus)
  | subset           -- SUBSET
  | union            -- UNION
  | domain           -- DOMAIN
  | enabled          -- ENABLED
  | unchanged        -- UNCHANGED
  | always           -- [], □
  | eventually       -- <>, ◇
  | prime            -- '
  | transClosure     -- ^+
  | reflTransClosure -- ^*
  | seqClosure       -- ^#
  | custom (op : String)
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

/-- Binary infix TLA+ operators (excluding n-ary `/\`, `\/`, and `\X`). -/
inductive BinaryOp where
  -- Logical & temporal
  | implies    -- =>, ⇒
  | iff        -- <=>, \equiv, ⇔, ≡
  | leadsTo    -- ~>, ↝
  | plusArrow  -- -+->, ⇸
  | compose    -- \cdot, ⋅
  -- Equality & order / set relations
  | eq         -- =
  | neq        -- #, /=, ≠
  | lt         -- <
  | gt         -- >
  | le         -- <=, =<, \leq, ≤
  | ge         -- >=, \geq, ≥
  | mem        -- \in, ∈
  | notMem     -- \notin, ∉
  | subseteq   -- \subseteq, ⊆
  | subset     -- \subset, ⊂
  | supseteq   -- \supseteq, ⊇
  | supset     -- \supset, ⊃
  | sqsubseteq -- \sqsubseteq, ⊑
  | sqsupseteq -- \sqsupseteq, ⊒
  | sqsubset   -- \sqsubset, ⊏
  | sqsupset   -- \sqsupset, ⊐
  -- Set & arithmetic operations
  | cup        -- \cup, \union, ∪
  | cap        -- \cap, \intersect, ∩
  | setDiff    -- \
  | range      -- .., ‥
  | add        -- +
  | sub        -- -
  | mul        -- *
  | div        -- \div, ÷
  | fdiv       -- /
  | mod        -- %
  | pow        -- ^
  -- Sequence, function & bag operations
  | concat     -- \o, \circ, ∘
  | mapTo      -- :>
  | fnMerge    -- @@
  | bagAdd     -- \oplus, (+), ⊕
  | bagSub     -- \ominus, (-), ⊖
  -- User-definable or less common SANY infix operators
  | custom (op : String)
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

/-- Binding pattern in quantifiers, set comprehensions, functions, and `CHOOSE`. -/
inductive BoundPattern where
  | var (name : Ident)
  | tuple (names : Array Ident)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Operator parameter declaration (arity 0 for value param, `> 0` for higher-order `Op(_, _)`). -/
structure OpParam where
  name  : Ident
  arity : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Constant or `RECURSIVE` symbol declaration with optional higher-order arity. -/
structure ConstDecl where
  name  : Ident
  arity : Nat := 0
  span  : Span := {}
  deriving Repr, BEq, DecidableEq, Inhabited

/-- State variable declaration. -/
structure VarDecl where
  name : Ident
  span : Span := {}
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Level annotation on `NEW` declarations in `ASSUME ... PROVE`. -/
inductive SymbolLevel where
  | constant
  | variable
  | state
  | action
  | temporal
  deriving Repr, BEq, DecidableEq, Inhabited

mutual

/-- A bounded variable pattern `x \in S` or `<<x, y>> \in S`. -/
inductive Bound where
  | mk (pattern : BoundPattern) (domain : Expr)

/-- A single step along an `EXCEPT` path: `.field` or `[e1, e2]`. -/
inductive ExceptPath where
  | field (name : Ident)
  | index (args : Array Expr)

/-- One update clause `![p1].p2 = val` inside `[f EXCEPT ...]`. -/
inductive ExceptUpdate where
  | mk (path : Array ExceptPath) (value : Expr)

/-- One arm `cond -> body` inside `CASE`. -/
inductive CaseArm where
  | mk (cond : Expr) (body : Expr)

/-- Selector component in a subexpression reference like `M(a)!Op(b)!1!<<`. -/
inductive SubexprSelector where
  | name (ident : Ident) (args : Array Expr)
  | index (idx : Nat)
  | leftAngle   -- <<
  | rightAngle  -- >>
  | colon       -- :
  | atSign      -- @
  | boundArgs (args : Array Expr)

/-- Substitution entry `target <- expr` in `INSTANCE M WITH ...`. -/
inductive InstanceSubst where
  | mk (target : Ident) (expr : Expr) (span : Span)

/-- `INSTANCE` declaration (named or unnamed, module-level or inside `LET`). -/
inductive InstanceDecl where
  | mk (name : Option Ident)
       (params : Array OpParam)
       (moduleName : Ident)
       (substitutions : Array InstanceSubst)
       (isLocal : Bool)
       (span : Span)

/-- Operator or function definition (`Op(x, y) == body` or `f[x \in S] == body`). -/
inductive OpDef where
  | mk (name : Ident)
       (params : Array OpParam)
       (body : Expr)
       (isLocal : Bool)
       (isRecursive : Bool)
       (isFuncDef : Bool)
       (span : Span)

/-- Local declaration inside `LET ... IN`. -/
inductive LetDecl where
  | opDef (def_ : OpDef)
  | instanceDecl (inst : InstanceDecl)
  | recursive (decls : Array ConstDecl) (span : Span)

/-- Core TLA+ expression AST. -/
inductive Expr where
  | intLit (val : Int)
  | decimalLit (text : String)
  | strLit (val : String)
  | boolLit (val : Bool)
  | ident (name : Ident)
  | opRef (op : String)
  | apply (op : Ident) (args : Array Expr)
  | unary (op : UnaryOp) (arg : Expr)
  | binary (op : BinaryOp) (lhs : Expr) (rhs : Expr)
  | conj (items : Array Expr) (bulleted : Bool)
  | disj (items : Array Expr) (bulleted : Bool)
  | product (factors : Array Expr)
  | ite (cond : Expr) (thenBr : Expr) (elseBr : Expr)
  | caseExpr (arms : Array CaseArm) (other : Option Expr)
  | letIn (defs : Array LetDecl) (body : Expr)
  | lambda (params : Array Ident) (body : Expr)
  | forallExpr (bounds : Array Bound) (body : Expr)
  | existsExpr (bounds : Array Bound) (body : Expr)
  | unboundedQuant (isForall : Bool) (isTemporal : Bool) (vars : Array Ident) (body : Expr)
  | choose (pattern : BoundPattern) (domain : Option Expr) (body : Expr)
  | setEnum (elems : Array Expr)
  | setFilter (bound : Bound) (pred : Expr)
  | setMap (body : Expr) (bounds : Array Bound)
  | tuple (elems : Array Expr)
  | fnConstruct (bounds : Array Bound) (body : Expr)
  | fnSet (domain : Expr) (range : Expr)
  | fnApply (fn : Expr) (args : Array Expr)
  | record (fields : Array (Ident × Expr))
  | recordSet (fields : Array (Ident × Expr))
  | fieldAccess (rec : Expr) (field : Ident)
  | except (fn : Expr) (updates : Array ExceptUpdate)
  | exceptAt
  | boxAction (action : Expr) (subscript : Expr)
  | angleAction (action : Expr) (subscript : Expr)
  | weakFairness (subscript : Expr) (action : Expr)
  | strongFairness (subscript : Expr) (action : Expr)
  | label (name : Ident) (params : Array Ident) (body : Expr)
  | subexpr (selectors : Array SubexprSelector)

end

deriving instance Repr, BEq for
  Bound, ExceptPath, ExceptUpdate, CaseArm, SubexprSelector,
  InstanceSubst, InstanceDecl, OpDef, LetDecl, Expr

instance : Inhabited Expr := ⟨.intLit 0⟩
instance : Inhabited Bound := ⟨.mk (.var "") default⟩
instance : Inhabited ExceptPath := ⟨.field ""⟩
instance : Inhabited ExceptUpdate := ⟨.mk #[] default⟩
instance : Inhabited CaseArm := ⟨.mk default default⟩
instance : Inhabited SubexprSelector := ⟨.colon⟩
instance : Inhabited InstanceSubst := ⟨.mk "" default {}⟩
instance : Inhabited InstanceDecl := ⟨.mk none #[] "" #[] false {}⟩
instance : Inhabited OpDef := ⟨.mk "" #[] default false false false {}⟩
instance : Inhabited LetDecl := ⟨.opDef default⟩

-- Convenient field-style accessors for the single-constructor mutual types.
namespace Bound
def pattern : Bound → BoundPattern | .mk p _ => p
def domain : Bound → Expr | .mk _ d => d
end Bound

namespace ExceptUpdate
def path : ExceptUpdate → Array ExceptPath | .mk p _ => p
def value : ExceptUpdate → Expr | .mk _ v => v
end ExceptUpdate

namespace CaseArm
def cond : CaseArm → Expr | .mk c _ => c
def body : CaseArm → Expr | .mk _ b => b
end CaseArm

namespace InstanceSubst
def target : InstanceSubst → Ident | .mk t _ _ => t
def expr : InstanceSubst → Expr | .mk _ e _ => e
def span : InstanceSubst → Span | .mk _ _ s => s
end InstanceSubst

namespace InstanceDecl
def name : InstanceDecl → Option Ident | .mk n _ _ _ _ _ => n
def params : InstanceDecl → Array OpParam | .mk _ p _ _ _ _ => p
def moduleName : InstanceDecl → Ident | .mk _ _ m _ _ _ => m
def substitutions : InstanceDecl → Array InstanceSubst | .mk _ _ _ s _ _ => s
def isLocal : InstanceDecl → Bool | .mk _ _ _ _ l _ => l
def span : InstanceDecl → Span | .mk _ _ _ _ _ sp => sp
end InstanceDecl

namespace OpDef
def name : OpDef → Ident | .mk n _ _ _ _ _ _ => n
def params : OpDef → Array OpParam | .mk _ p _ _ _ _ _ => p
def body : OpDef → Expr | .mk _ _ b _ _ _ _ => b
def isLocal : OpDef → Bool | .mk _ _ _ l _ _ _ => l
def isRecursive : OpDef → Bool | .mk _ _ _ _ r _ _ => r
def isFuncDef : OpDef → Bool | .mk _ _ _ _ _ f _ => f
def span : OpDef → Span | .mk _ _ _ _ _ _ sp => sp
end OpDef

/-- `ASSUME` / `ASSUMPTION` / `AXIOM` declaration. -/
structure AssumeDecl where
  name    : Option Ident := none
  expr    : Expr
  isAxiom : Bool := false
  span    : Span := {}
  deriving Repr, BEq, Inhabited

/-- `NEW` symbol hypothesis inside `ASSUME ... PROVE`. -/
structure NewSymbolDecl where
  name   : Ident
  arity  : Nat := 0
  level  : SymbolLevel := .constant
  domain : Option Expr := none
  span   : Span := {}
  deriving Repr, BEq, Inhabited

/-- Hypothesis item in `ASSUME h1, h2 PROVE conclusion`. -/
inductive AssumeItem where
  | expr (e : Expr)
  | newSym (decl : NewSymbolDecl)
  | nested (label : Option Ident) (assumptions : Array AssumeItem) (conclusion : Expr)
  deriving Repr, BEq, Inhabited

/-- Sequent statement `ASSUME ... PROVE ...`. -/
structure AssumeProve where
  assumptions : Array AssumeItem := #[]
  conclusion  : Expr
  span        : Span := {}
  deriving Repr, BEq, Inhabited

/-- Statement of a `THEOREM` / `LEMMA` / `PROPOSITION` / `COROLLARY` or proof step. -/
inductive TheoremStmt where
  | expr (e : Expr)
  | assumeProve (ap : AssumeProve)
  deriving Repr, BEq, Inhabited

/-- Fact citation in `BY` / `USE` / `HIDE`. -/
inductive ProofFact where
  | expr (e : Expr)
  | moduleRef (name : Ident)
  | opRef (op : String)
  deriving Repr, BEq, Inhabited

/-- Body of a single structured proof step. -/
inductive ProofStepBody where
  | qed
  | assert (isSuffices : Bool) (stmt : TheoremStmt)
  | haveStep (expr : Expr)
  | takeStep (names : Array Ident) (bounds : Array Bound)
  | witnessStep (exprs : Array Expr)
  | pickStep (names : Array Ident) (bounds : Array Bound) (body : Expr)
  | caseStep (expr : Expr)
  | defineStep (defs : Array LetDecl)
  | useOrHide (isUse : Bool) (isOnly : Bool) (facts : Array ProofFact) (defs : Array ProofFact)
  | instanceStep (inst : InstanceDecl)
  deriving Repr, BEq, Inhabited

mutual

/-- Single step in a hierarchical TLAPS proof. -/
inductive ProofStep where
  | mk (level : Nat)
       (label : Option Ident)
       (rawToken : String)
       (body : ProofStepBody)
       (proof : ProofSkeleton)
       (span : Span)

/-- Proof skeleton attached to a theorem or proof step. -/
inductive ProofSkeleton where
  | none
  | obvious (span : Span)
  | omitted (span : Span)
  | byFacts (isOnly : Bool) (facts : Array ProofFact) (defs : Array ProofFact) (span : Span)
  | steps (level : Nat) (items : Array ProofStep) (span : Span)

end

deriving instance Repr, BEq for ProofStep, ProofSkeleton

instance : Inhabited ProofSkeleton := ⟨.none⟩
instance : Inhabited ProofStep := ⟨.mk 0 none "" .qed .none {}⟩

namespace ProofStep
def level : ProofStep → Nat | .mk l _ _ _ _ _ => l
def label : ProofStep → Option Ident | .mk _ lbl _ _ _ _ => lbl
def rawToken : ProofStep → String | .mk _ _ tok _ _ _ => tok
def body : ProofStep → ProofStepBody | .mk _ _ _ b _ _ => b
def proof : ProofStep → ProofSkeleton | .mk _ _ _ _ p _ => p
def span : ProofStep → Span | .mk _ _ _ _ _ sp => sp
end ProofStep

/-- `THEOREM` / `LEMMA` / `PROPOSITION` / `COROLLARY` declaration. -/
structure TheoremDecl where
  name      : Option Ident := none
  keyword   : String := "THEOREM"
  statement : TheoremStmt
  proof     : ProofSkeleton := .none
  span      : Span := {}
  deriving Repr, BEq, Inhabited

mutual

/-- Top-level declaration unit inside a TLA+ module. -/
inductive Decl where
  | constants (decls : Array ConstDecl) (span : Span)
  | variables (decls : Array VarDecl) (span : Span)
  | recursive (decls : Array ConstDecl) (span : Span)
  | opDef (def_ : OpDef)
  | instanceDecl (inst : InstanceDecl)
  | assumeDecl (assm : AssumeDecl)
  | theoremDecl (thm : TheoremDecl)
  | useOrHide (isUse : Bool) (isOnly : Bool) (facts : Array ProofFact) (defs : Array ProofFact) (span : Span)
  | submodule (mod : Module)

/-- A parsed TLA+ module (`---- MODULE Name ---- ... ====`). -/
inductive Module where
  | mk (name : Ident)
       (extendsList : Array Ident)
       (constants : Array ConstDecl)
       (variables : Array VarDecl)
       (opDefs : Array OpDef)
       (instances : Array InstanceDecl)
       (assumptions : Array AssumeDecl)
       (theorems : Array TheoremDecl)
       (submodules : Array Module)
       (decls : Array Decl)
       (embeddedConfig : Option String)
       (span : Span)

end

deriving instance Repr, BEq, Inhabited for Decl, Module

namespace Module
def name : Module → Ident | .mk n _ _ _ _ _ _ _ _ _ _ _ => n
def extendsList : Module → Array Ident | .mk _ e _ _ _ _ _ _ _ _ _ _ => e
def constants : Module → Array ConstDecl | .mk _ _ c _ _ _ _ _ _ _ _ _ => c
def variables : Module → Array VarDecl | .mk _ _ _ v _ _ _ _ _ _ _ _ => v
def opDefs : Module → Array OpDef | .mk _ _ _ _ o _ _ _ _ _ _ _ => o
def instances : Module → Array InstanceDecl | .mk _ _ _ _ _ i _ _ _ _ _ _ => i
def assumptions : Module → Array AssumeDecl | .mk _ _ _ _ _ _ a _ _ _ _ _ => a
def theorems : Module → Array TheoremDecl | .mk _ _ _ _ _ _ _ t _ _ _ _ => t
def submodules : Module → Array Module | .mk _ _ _ _ _ _ _ _ s _ _ _ => s
def decls : Module → Array Decl | .mk _ _ _ _ _ _ _ _ _ d _ _ => d
def embeddedConfig : Module → Option String | .mk _ _ _ _ _ _ _ _ _ _ cfg _ => cfg
def span : Module → Span | .mk _ _ _ _ _ _ _ _ _ _ _ sp => sp
end Module

-- ============================================================================
-- TLC Model Configuration (`.cfg`) AST
-- ============================================================================

/-- Constant value literal in a TLC `.cfg` file. -/
inductive ConfigValue where
  | int (val : Int)
  | str (val : String)
  | bool (val : Bool)
  | modelVal (name : Ident)
  | set (elems : Array ConfigValue)
  deriving Repr, BEq, Inhabited

/-- Constant assignment (`C = val`, `C = [Mod] val`, or `Op(a, b) = val`). -/
structure ConstantAssign where
  name   : Ident
  value  : ConfigValue
  args   : Option (Array ConfigValue) := none
  module : Option Ident := none
  deriving Repr, BEq, Inhabited

/-- Operator/constant substitution (`Op <- Target` or `Op <- [Mod] Target`). -/
structure OpOverride where
  name   : Ident
  target : Ident
  module : Option Ident := none
  deriving Repr, BEq, Inhabited

/-- Parsed TLC `.cfg` model configuration. -/
structure ModelConfig where
  init              : Option Ident := none
  next              : Option Ident := none
  specification     : Option Ident := none
  invariants        : Array Ident := #[]
  properties        : Array Ident := #[]
  constraints       : Array Ident := #[]
  actionConstraints : Array Ident := #[]
  constants         : Array ConstantAssign := #[]
  overrides         : Array OpOverride := #[]
  rawConstants      : Array String := #[]
  checkDeadlock     : Bool := true
  symmetry          : Option Ident := none
  view              : Option Ident := none
  alias             : Option Ident := none
  postconditions    : Array Ident := #[]
  possible          : Array Ident := #[]
  periodic          : Option Ident := none
  rlReward          : Option Ident := none
  deriving Repr, BEq, Inhabited

/-- Error produced when parsing a TLC `.cfg` configuration file. -/
structure ConfigError where
  message : String
  line    : Nat := 1
  column  : Nat := 1
  deriving Repr, BEq, Inhabited

instance : ToString ConfigError where
  toString e := e.message

-- ============================================================================
-- Expression Helper Utilities
-- ============================================================================

namespace Expr

/-- Flatten top-level conjunctions into an array of conjuncts. -/
partial def flattenConj (e : Expr) : Array Expr :=
  match e with
  | .conj items _ =>
    items.foldl (fun acc item => acc ++ item.flattenConj) #[]
  | other => #[other]

/-- Flatten top-level disjunctions into an array of disjuncts. -/
partial def flattenDisj (e : Expr) : Array Expr :=
  match e with
  | .disj items _ =>
    items.foldl (fun acc item => acc ++ item.flattenDisj) #[]
  | other => #[other]

end Expr

end Tla.Syntax
