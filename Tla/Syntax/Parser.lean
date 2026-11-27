/-
  Tla/Syntax/Parser.lean
  Layout-sensitive recursive-descent + Pratt TLA+ parser matching SANY
  precedences (levels 1–16), bulleted `/\` & `\/` junction lists by visual column,
  all prefix/infix/postfix/circled ops, `LET`/`IN`, `INSTANCE`/`WITH`, `LOCAL`,
  `RECURSIVE`, `LAMBDA`, `CASE`/`OTHER`, `EXCEPT`/`@`, quantifiers & `CHOOSE`
  (multi-bound + tuple destructuring), set comprehensions, functions/records/tuples,
  temporal/action/fairness operators, `ASSUME`/`THEOREM`/`PROOF`, nested submodules,
  and embedded `---- CONFIG` extraction.
  Pure, computable, `autoImplicit = false`.
-/
import Tla.Syntax.Lexer

namespace Tla.Syntax

namespace Parser

structure Prec where
  low  : Nat
  high : Nat
  deriving Repr, BEq, Inhabited

structure InfixInfo where
  low   : Nat
  high  : Nat
  assoc : Bool
  deriving Repr, BEq, Inhabited

/-- Exact SANY infix operator precedence table (levels 1–14). -/
def lookupInfix (op : String) : Option InfixInfo :=
  match op with
  | "=>" => some { low := 1, high := 1, assoc := false }
  | "<=>" | "~>" | "-+->" => some { low := 2, high := 2, assoc := false }
  | "/\\" | "\\/" => some { low := 3, high := 3, assoc := true }
  -- Level 5: non-associative relations
  | "=" | "#" | "<" | ">" | "<=" | ">="
  | "\\in" | "\\notin" | "\\subseteq" | "\\subset" | "\\supseteq" | "\\supset"
  | "\\sqsubseteq" | "\\sqsupseteq" | "\\sqsubset" | "\\sqsupset"
  | "\\prec" | "\\preceq" | "\\succ" | "\\succeq"
  | "\\sim" | "\\simeq" | "\\approx" | "\\cong" | "\\asymp" | "\\doteq" | "\\propto"
  | "\\ll" | "\\gg" | "|-" | "-|" | "|=" | "=|" | ":=" | "::=" =>
    some { low := 5, high := 5, assoc := false }
  | "\\cdot" => some { low := 5, high := 14, assoc := true }
  | "@@" => some { low := 6, high := 6, assoc := true }
  | ":>" | "<:" => some { low := 7, high := 7, assoc := false }
  | "\\cup" | "\\cap" => some { low := 8, high := 8, assoc := true }
  | "\\" => some { low := 8, high := 8, assoc := false }
  | ".." | "..." => some { low := 9, high := 9, assoc := false }
  | "##" | "$" | "$$" | "??" | "\\sqcap" | "\\sqcup" | "\\uplus" =>
    some { low := 9, high := 13, assoc := true }
  | "!!" => some { low := 9, high := 13, assoc := false }
  | "\\wr" => some { low := 9, high := 14, assoc := false }
  | "+" | "++" | "\\oplus" => some { low := 10, high := 10, assoc := true }
  | "%" => some { low := 10, high := 11, assoc := false }
  | "%%" | "|" | "||" => some { low := 10, high := 11, assoc := true }
  | "\\X" => some { low := 10, high := 13, assoc := false }
  | "-" | "--" | "\\ominus" => some { low := 11, high := 11, assoc := true }
  | "*" | "**" | "\\o" | "\\odot" | "\\otimes" | "&" | "&&"
  | "\\star" | "\\bullet" | "\\bigcirc" =>
    some { low := 13, high := 13, assoc := true }
  | "/" | "//" | "\\div" | "\\oslash" =>
    some { low := 13, high := 13, assoc := false }
  | "^" | "^^" => some { low := 14, high := 14, assoc := false }
  | _ => none

def isPostfixOp (op : String) : Bool :=
  op == "^+" || op == "^*" || op == "^#"

def isDefinablePostfixOp (op : String) : Bool :=
  op == "'" || isPostfixOp op

def isDefinablePrefixOp (op : String) : Bool :=
  match op with
  | "-." | "~" | "[]" | "<>" | "ENABLED" | "UNCHANGED" | "SUBSET" | "UNION" | "DOMAIN" => true
  | _ => false

def isPrefixOpRef (op : String) : Bool :=
  op == "-" || op == "~" || op == "-."

def isOperatorArg (op : String) : Bool :=
  match op with
  | "SUBSET" | "UNION" | "DOMAIN" | "ENABLED" | "UNCHANGED" | "[]" | "<>"
  | "'" | "^+" | "^*" | "^#" => true
  | _ => false

def isExprPrefix (op : String) : Bool :=
  match op with
  | "-" | "~" | "/\\" | "\\/" | "SUBSET" | "UNION" | "DOMAIN"
  | "ENABLED" | "UNCHANGED" | "[]" | "<>" => true
  | _ => false

def isUnitKeyword (kw : String) : Bool :=
  match kw with
  | "ASSUME" | "ASSUMPTION" | "AXIOM"
  | "CONSTANT" | "CONSTANTS" | "COROLLARY"
  | "INSTANCE" | "LEMMA" | "LOCAL" | "PROPOSITION"
  | "RECURSIVE" | "THEOREM" | "VARIABLE" | "VARIABLES" => true
  | _ => false

def isTheoremKeyword (kw : String) : Bool :=
  kw == "THEOREM" || kw == "LEMMA" || kw == "COROLLARY" || kw == "PROPOSITION"

def isProofStartKeyword (kw : String) : Bool :=
  kw == "BY" || kw == "PROOF" || kw == "OBVIOUS" || kw == "OMITTED"

def isFactKeyword (kw : String) : Bool :=
  match kw with
  | "CASE" | "CHOOSE" | "DOMAIN" | "ENABLED" | "IF" | "LAMBDA" | "LET"
  | "MODULE" | "SF_" | "SUBSET" | "UNCHANGED" | "UNION" | "WF_" => true
  | _ => false

def lookupSymbolLevel (kw : String) : Option SymbolLevel :=
  match kw with
  | "CONSTANT" | "CONSTANTS" => some .constant
  | "VARIABLE" | "VARIABLES" => some .variable
  | "STATE"                  => some .state
  | "ACTION" | "ACTIONS"     => some .action
  | "TEMPORAL" | "TEMPORALS" => some .temporal
  | _                        => none

def isNewSymbolStart (kw : String) : Bool :=
  kw == "NEW" || (lookupSymbolLevel kw).isSome

def isOpeningBracket (op : String) : Bool :=
  op == "(" || op == "[" || op == "{" || op == "<<"

def isClosingBracket (op : String) : Bool :=
  op == ")" || op == "]" || op == "}" || op == ">>" || op == "]_" || op == ">>_"

def isSelectorSymbol (op : String) : Bool :=
  op == "<<" || op == ">>" || op == ":" || op == "@" || op == "("

def isOperatorName (op : String) : Bool :=
  (lookupInfix op).isSome || isPostfixOp op || op == "-."

def toBinaryOp (op : String) : BinaryOp :=
  match op with
  | "=>"          => .implies
  | "<=>"         => .iff
  | "~>"          => .leadsTo
  | "-+->"        => .plusArrow
  | "\\cdot"      => .compose
  | "="           => .eq
  | "#"           => .neq
  | "<"           => .lt
  | ">"           => .gt
  | "<="          => .le
  | ">="          => .ge
  | "\\in"        => .mem
  | "\\notin"     => .notMem
  | "\\subseteq"  => .subseteq
  | "\\subset"    => .subset
  | "\\supseteq"  => .supseteq
  | "\\supset"    => .supset
  | "\\sqsubseteq"=> .sqsubseteq
  | "\\sqsupseteq"=> .sqsupseteq
  | "\\sqsubset"  => .sqsubset
  | "\\sqsupset"  => .sqsupset
  | "\\cup"       => .cup
  | "\\cap"       => .cap
  | "\\"          => .setDiff
  | ".."          => .range
  | "+"           => .add
  | "-"           => .sub
  | "*"           => .mul
  | "\\div"       => .div
  | "/"           => .fdiv
  | "%"           => .mod
  | "^"           => .pow
  | "\\o"         => .concat
  | ":>"          => .mapTo
  | "@@"          => .fnMerge
  | "\\oplus"     => .bagAdd
  | "\\ominus"    => .bagSub
  | other         => .custom other

def toUnaryOp (op : String) : UnaryOp :=
  match op with
  | "~"         => .not
  | "-" | "-."  => .neg
  | "SUBSET"    => .subset
  | "UNION"     => .union
  | "DOMAIN"    => .domain
  | "ENABLED"   => .enabled
  | "UNCHANGED" => .unchanged
  | "[]"        => .always
  | "<>"        => .eventually
  | "'"         => .prime
  | "^+"        => .transClosure
  | "^*"        => .reflTransClosure
  | "^#"        => .seqClosure
  | other       => .custom other

structure ParserState where
  tokens          : Array Token
  cursor          : Nat := 0
  offsideCols     : Array Nat := #[]
  recursiveScopes : Array (Array Ident) := #[#[]]
  proofLevels     : Array Int := #[]
  lastOp          : Option Prec := none
  precedingOp     : Option Prec := none

abbrev ParseM := StateT ParserState (Except ParseError)

@[inline] def eofToken (st : ParserState) : Token :=
  if h : 0 < st.tokens.size then st.tokens[st.tokens.size - 1]
  else { kind := .eof, text := "" }

@[inline] def peekRaw (offset : Nat := 0) : ParseM Token := do
  let st ← get
  let idx := st.cursor + offset
  if h : idx < st.tokens.size then return st.tokens[idx]
  else return eofToken st

@[inline] def peek (offset : Nat := 0) : ParseM Token := do
  let st ← get
  let idx := st.cursor + offset
  let tok := if h : idx < st.tokens.size then st.tokens[idx] else eofToken st
  if st.offsideCols.isEmpty || tok.kind == .eof then
    return tok
  else
    let offCol := st.offsideCols.back!
    if offCol > 0 && tok.column <= offCol then
      return { tok with kind := .eof, text := "" }
    else
      return tok

def describeTok (t : Token) : String :=
  if t.kind == .eof then "end of input" else s!"\"{t.text}\""

def failAt {α : Type} (msg : String) (tok : Token) : ParseM α :=
  throw { message := msg, span := tok.span }

def failHere {α : Type} (msg : String) : ParseM α := do
  let tok ← peekRaw 0
  throw { message := msg, span := tok.span }

@[inline] def isAt (text : String) (offset : Nat := 0) : ParseM Bool := do
  let tok ← peek offset
  return tok.isAt text

/-- SANY's `[]ASSUME` or `[]PROVE` juxtaposed token check. -/
def isBoxAt (kw : String) (offset : Nat := 0) : ParseM Bool := do
  let box ← peek offset
  let next ← peek (offset + 1)
  return box.kind == .op && box.text == "[]" &&
         next.kind == .keyword && next.text == kw &&
         next.line == box.line && next.column == box.endColumn + 1

def isAssumeAt (offset : Nat := 0) : ParseM Bool := do
  if (← isAt "ASSUME" offset) then return true
  isBoxAt "ASSUME" offset

def advance : ParseM Token := do
  let tok ← peek 0
  if tok.kind == .eof then
    failAt "Unexpected end of expression" (← peekRaw 0)
  modify fun st => { st with cursor := st.cursor + 1 }
  return tok

def accept (text : String) : ParseM Bool := do
  if ← isAt text then
    modify fun st => { st with cursor := st.cursor + 1 }
    return true
  return false

def expect (text : String) : ParseM Token := do
  if !(← isAt text) then
    let tok ← peek 0
    failAt s!"Expected \"{text}\" but found {describeTok tok}" (← peekRaw 0)
  advance

def expectIdent : ParseM Ident := do
  let tok ← peek 0
  if tok.kind != .ident then
    failAt s!"Expected an identifier but found {describeTok tok}" (← peekRaw 0)
  modify fun st => { st with cursor := st.cursor + 1 }
  return tok.text

def isFieldNameTok (tok : Token) : Bool :=
  tok.kind == .ident || tok.kind == .keyword || (tok.kind == .op && tok.text == "_")

def expectModuleName : ParseM Ident := do
  let tok ← peek 0
  if tok.kind == .ident || isFieldNameTok tok then
    modify fun st => { st with cursor := st.cursor + 1 }
    return tok.text
  failAt s!"Expected a module name but found {describeTok tok}" (← peekRaw 0)

def expectSubstTarget : ParseM Ident := do
  let tok ← peek 0
  let isOp := tok.kind != .str && tok.kind != .eof &&
    (isDefinablePrefixOp tok.text || (lookupInfix tok.text).isSome || isDefinablePostfixOp tok.text)
  if isOp then
    modify fun st => { st with cursor := st.cursor + 1 }
    return tok.text
  expectIdent

@[inline] def getCursor : ParseM Nat := do
  return (← get).cursor

def spanFrom (startCursor : Nat) : ParseM Span := do
  let st ← get
  let sTok := if h : startCursor < st.tokens.size then st.tokens[startCursor] else eofToken st
  let eIdx := if st.cursor > 0 then st.cursor - 1 else startCursor
  let eTok := if h : eIdx < st.tokens.size then st.tokens[eIdx] else sTok
  return Span.merge sTok.span eTok.span

def pushOffside (col : Nat) : ParseM Unit :=
  modify fun st => { st with offsideCols := st.offsideCols.push col }

def popOffside : ParseM Unit :=
  modify fun st => { st with offsideCols := st.offsideCols.pop }

def pushRecursiveScope : ParseM Unit :=
  modify fun st => { st with recursiveScopes := st.recursiveScopes.push #[] }

def popRecursiveScope : ParseM Unit :=
  modify fun st => { st with recursiveScopes := st.recursiveScopes.pop }

def addRecursiveName (name : Ident) : ParseM Unit :=
  modify fun st =>
    if st.recursiveScopes.isEmpty then
      { st with recursiveScopes := #[#[name]] }
    else
      let last := st.recursiveScopes.back!.push name
      { st with recursiveScopes := st.recursiveScopes.pop.push last }

def isRecursiveName (name : Ident) : ParseM Bool := do
  let st ← get
  if st.recursiveScopes.isEmpty then return false
  return st.recursiveScopes.back!.contains name

def parseSeparated {α : Type} (p : ParseM α) (sep : String := ",") : ParseM (Array α) := do
  let first ← p
  let mut acc : Array α := #[first]
  while ← accept sep do
    acc := acc.push (← p)
  return acc

-- Proof step helpers
def getStepLevel (step : Token) : Int :=
  let bs := step.text.toUTF8
  let b1 := Lexer.getByte bs 1
  if b1 == 42 then -1      -- <*>
  else if b1 == 43 then -2 -- <+>
  else
    Id.run do
      let mut i := 1
      let mut acc : Nat := 0
      while i < bs.size && Lexer.isDigit (Lexer.getByte bs i) do
        acc := acc * 10 + (Lexer.getByte bs i - 48).toNat
        i := i + 1
      return Int.ofNat acc

def getStepLabel (step : Token) : String :=
  let bs := step.text.toUTF8
  let n := bs.size
  Id.run do
    let mut gt := 0
    while gt < n && Lexer.getByte bs gt != 62 do
      gt := gt + 1
    let start := gt + 1
    let mut stop := n
    while stop > start && Lexer.getByte bs (stop - 1) == 46 do
      stop := stop - 1
    return Lexer.sliceStr bs start stop

def isUnnamedStepLabel (lbl : String) : Bool :=
  lbl.isEmpty || lbl == "*" || lbl == "-"

def isStepReference (step : Token) : Bool :=
  !step.text.endsWith "." && !isUnnamedStepLabel (getStepLabel step)

def getCurrentProofLevel : ParseM Int := do
  let st ← get
  if st.proofLevels.isEmpty then return -1
  return st.proofLevels.back!

def getStepName (step : Token) : ParseM (Option Ident) := do
  let lbl := getStepLabel step
  if isUnnamedStepLabel lbl then return none
  let lvl := getStepLevel step
  if lvl >= 0 then return some s!"<{lvl}>{lbl}"
  let st ← get
  let cur := if st.proofLevels.isEmpty then -1 else st.proofLevels.back!
  let resolved :=
    if cur < 0 && st.proofLevels.size >= 2 then
      st.proofLevels[st.proofLevels.size - 2]!
    else cur
  return some s!"<{resolved}>{lbl}"

def isProofStartTok (tok : Token) : ParseM Bool := do
  if tok.kind == .keyword then return isProofStartKeyword tok.text
  if tok.kind != .step then return false
  let st ← get
  let bs := tok.text.toUTF8
  let b1 := Lexer.getByte bs 1
  if b1 == 42 then return st.proofLevels.isEmpty
  if b1 == 43 || st.proofLevels.isEmpty then return true
  let cur := st.proofLevels.back!
  return cur >= 0 && getStepLevel tok > cur

def checkAndUpdateStepLevel (step : Token) : ParseM Bool := do
  let lvl := getStepLevel step
  let st ← get
  if st.proofLevels.isEmpty then return false
  let topIdx := st.proofLevels.size - 1
  let cur := st.proofLevels[topIdx]!
  let outer : Int := if topIdx >= 1 then st.proofLevels[topIdx - 1]! else -1
  let isFirst := cur < 0
  let updated :=
    if isFirst then
      let newLvl := if lvl < 0 then outer + 1 else lvl
      st.proofLevels.set! topIdx newLvl
    else st.proofLevels
  if isFirst then
    set { st with proofLevels := updated }
  if lvl == -1 then return true
  if lvl == -2 then return isFirst
  if isFirst then return lvl > outer
  else return updated[topIdx]! == lvl

-- Lookahead helpers
def isBoundAhead (start : Nat := 0) : ParseM Bool := do
  if ← isAt "<<" start then
    let mut off := start + 1
    while true do
      let t ← peek off
      if t.kind == .ident || t.isAt "," then
        off := off + 1
      else
        break
    return (← isAt ">>" off) && (← isAt "\\in" (off + 1))
  else
    let mut off := start
    while (← peek off).kind == .ident do
      if ← isAt "\\in" (off + 1) then return true
      if !(← isAt "," (off + 1)) then return false
      off := off + 2
    return false

def isLabelAhead : ParseM Bool := do
  if ← isAt "::" then return true
  if !(← isAt "(") then return false
  let mut off := 1
  while (← peek off).kind == .ident && (← isAt "," (off + 1)) do
    off := off + 2
  return (← peek off).kind == .ident && (← isAt ")" (off + 1)) && (← isAt "::" (off + 2))

def isNameListAhead (terminator : String) : ParseM Bool := do
  let mut off := 0
  while (← peek off).kind == .ident && (← isAt "," (off + 1)) do
    off := off + 2
  return (← peek off).kind == .ident && (← isAt terminator (off + 1))

def isSelectorAhead : ParseM Bool := do
  if !(← isAt "!") then return false
  let next ← peek 1
  return next.kind == .ident ||
         next.kind == .number ||
         isSelectorSymbol next.text ||
         (next.kind == .op && ((lookupInfix next.text).isSome || isDefinablePostfixOp next.text)) ||
         ((next.kind == .op || next.kind == .keyword) && isDefinablePrefixOp next.text)

def getClosingOffset (start : Nat) : ParseM Nat := do
  let mut depth : Nat := 0
  let mut off := start
  while true do
    let tok ← peek off
    if tok.kind == .eof then return off
    if tok.kind == .op && isOpeningBracket tok.text then
      depth := depth + 1
    else if tok.kind == .op && isClosingBracket tok.text then
      if depth > 0 then depth := depth - 1
    off := off + 1
    if depth == 0 then break
  return off

def isDefinitionStart : ParseM Bool := do
  let tok ← peek 0
  let next ← peek 1
  if tok.kind != .ident then
    return tok.kind != .str && tok.kind != .eof &&
           isDefinablePrefixOp tok.text &&
           next.kind == .ident && (← isAt "==" 2)
  if (← isAt "(" 1) || (← isAt "[" 1) then
    let closeOff ← getClosingOffset 1
    return ← isAt "==" closeOff
  if next.kind == .op && isDefinablePostfixOp next.text then
    return ← isAt "==" 2
  if next.kind == .op && (lookupInfix next.text).isSome then
    return (← peek 2).kind == .ident && (← isAt "==" 3)
  return ← isAt "==" 1

def isDefinitionAhead (opTok : Token) : ParseM Bool := do
  let tok ← peek 1
  let next ← peek 2
  if tok.kind == .ident && next.isAt "==" then return true
  if tok.line == opTok.line then return false
  if tok.isAt "-." then return true
  if tok.kind == .ident then
    if next.isAt "(" || next.isAt "[" then return true
    if next.kind == .op then
      let eqOff := if isDefinablePostfixOp next.text then 3 else 4
      return ← isAt "==" eqOff
  return false

def isStandaloneOp (opTok : Token) : ParseM Bool := do
  let next ← peek 1
  if next.kind == .eof || next.kind == .moduleEnd || next.kind == .separator then
    return true
  if next.isAt "," || next.isAt ")" then return true
  if next.kind == .keyword && isUnitKeyword next.text then return true
  isDefinitionAhead opTok

def parsePattern : ParseM BoundPattern := do
  if ← accept "<<" then
    let names ← if ← isAt ">>" then pure #[] else parseSeparated expectIdent
    let _ ← expect ">>"
    return .tuple names
  else
    return .var (← expectIdent)

def parseConstDecl : ParseM ConstDecl := do
  let start ← getCursor
  let tok ← peek 0
  -- Operator declaration: `_ + _`, `_ ^+`, `-. _`
  if tok.isAt "_" then
    let next ← peek 1
    if next.kind == .op && ((lookupInfix next.text).isSome || isDefinablePostfixOp next.text) then
      let _ ← advance
      let opTok ← advance
      let isInf := (lookupInfix opTok.text).isSome
      if isInf then let _ ← expect "_"
      return { name := opTok.text, arity := if isInf then 2 else 1, span := ← spanFrom start }
  if tok.kind != .str && tok.kind != .eof && isDefinablePrefixOp tok.text && (← isAt "_" 1) then
    let opTok ← advance
    let _ ← advance
    let name := if opTok.text == "-" then "-." else opTok.text
    return { name := name, arity := 1, span := ← spanFrom start }
  let name ← expectIdent
  if ← accept "(" then
    let placeholders ← parseSeparated (expect "_")
    let _ ← expect ")"
    return { name := name, arity := placeholders.size, span := ← spanFrom start }
  return { name := name, arity := 0, span := ← spanFrom start }

def parseConstDecls : ParseM (Array ConstDecl) :=
  parseSeparated parseConstDecl

def parseOpParams : ParseM (Array OpParam) := do
  if !(← accept "(") then return #[]
  let decls ← parseConstDecls
  let _ ← expect ")"
  return decls.map fun d => { name := d.name, arity := d.arity }

def declareRecursive : ParseM (Array ConstDecl) := do
  let decls ← parseConstDecls
  for d in decls do
    addRecursiveName d.name
  return decls

def isOperatorExpr : Expr → Bool
  | .unary .prime _ => true
  | .unary (.transClosure) _ => true
  | .unary (.reflTransClosure) _ => true
  | .unary (.seqClosure) _ => true
  | .product _ => true
  | .conj _ false => true
  | .disj _ false => true
  | .binary _ _ _ => true
  | _ => false

def mkInfixExpr (opTok : Token) (lhs rhs : Expr) (isChained : Bool) : Expr :=
  if opTok.text == "/\\" then
    match lhs with
    | .conj items false =>
      if isChained then .conj (items.push rhs) false
      else .conj #[lhs, rhs] false
    | _ => .conj #[lhs, rhs] false
  else if opTok.text == "\\/" then
    match lhs with
    | .disj items false =>
      if isChained then .disj (items.push rhs) false
      else .disj #[lhs, rhs] false
    | _ => .disj #[lhs, rhs] false
  else if opTok.text == "\\X" then
    match lhs with
    | .product factors =>
      if isChained then .product (factors.push rhs)
      else .product #[lhs, rhs]
    | _ => .product #[lhs, rhs]
  else
    .binary (toBinaryOp opTok.text) lhs rhs

mutual

partial def parseBounds : ParseM (Array Bound) := do
  let parseOne : ParseM (Array Bound) := do
    let pats ← parseSeparated parsePattern
    let _ ← expect "\\in"
    let dom ← parseExpr 0
    return pats.map fun p => .mk p dom
  let mut acc ← parseOne
  while ← accept "," do
    acc := acc ++ (← parseOne)
  return acc

partial def parseArgument : ParseM Expr := do
  let tok ← peek 0
  if tok.kind == .op && ((lookupInfix tok.text).isSome || isPrefixOpRef tok.text) &&
     (← isStandaloneOp tok) then
    if tok.text == "\\X" && tok.spelling != "×" then
      failAt "\\X may not be used as an infix operator" tok
    let _ ← advance
    return .opRef tok.text
  if tok.kind != .str && tok.kind != .eof && isOperatorArg tok.text && (← isStandaloneOp tok) then
    let _ ← advance
    return .opRef tok.text
  if ← accept "LAMBDA" then
    let params ← parseSeparated expectIdent
    let _ ← expect ":"
    let body ← parseExpr 0
    return .lambda params body
  parseExpr 0

partial def parseArguments : ParseM (Array Expr) := do
  let _ ← expect "("
  let args ← parseSeparated parseArgument
  let _ ← expect ")"
  return args

partial def parseSubscript (isFairness : Bool) : ParseM (Expr × Array Expr) := do
  let tok ← peek 0
  if tok.kind == .ident then
    let mut names : Array Ident := #[]
    let mut elemArgs : Array (Array Expr) := #[]
    let firstName ← expectIdent
    names := names.push firstName
    let firstArgs ← if ← isAt "(" then parseArguments else pure #[]
    elemArgs := elemArgs.push firstArgs
    while (← isAt "!") && (← peek 1).kind == .ident do
      let _ ← advance
      let seg ← expectIdent
      names := names.push seg
      let segArgs ← if ← isAt "(" then parseArguments else pure #[]
      elemArgs := elemArgs.push segArgs
    let lastArgs := elemArgs.back!
    let isHooked := isFairness && !lastArgs.isEmpty && (← isAt "(")
    let appliedArgs :=
      if isHooked then elemArgs
      else elemArgs.pop.push #[]
    let fullName := "!".intercalate names.toList
    let hasAnyArgs := appliedArgs.any fun xs => !xs.isEmpty
    let hasMidArgs := appliedArgs.pop.any fun xs => !xs.isEmpty
    let subExpr : Expr :=
      if !hasAnyArgs then
        .ident fullName
      else if !hasMidArgs then
        .apply fullName appliedArgs.back!
      else
        let sels := Id.run do
          let mut out : Array SubexprSelector := #[]
          for k in [0:names.size] do
            out := out.push (.name names[k]! appliedArgs[k]!)
          return out
        .subexpr sels
    return (subExpr, if isHooked then #[] else lastArgs)
  if (← isAt "<<") || (← isAt "(") || (← isAt "{") || (← isAt "[") then
    let sub ← parsePrimary none
    return (sub, #[])
  failAt s!"Expected a subscript but found {describeTok tok}" (← peekRaw 0)

partial def parseJunctionList : ParseM Expr := do
  let bullet ← advance
  pushOffside bullet.column
  let first ← parseExpr 0
  let mut items : Array Expr := #[first]
  while true do
    let raw ← peekRaw 0
    if raw.isBullet && raw.text == bullet.text && raw.column == bullet.column then
      modify fun st => { st with cursor := st.cursor + 1 }
      items := items.push (← parseExpr 0)
    else
      break
  popOffside
  if bullet.text == "/\\" then
    return .conj items true
  else
    return .disj items true

partial def parseBracket : ParseM Expr := do
  let firstTok ← peek 0
  let isId := firstTok.kind == .ident
  let isRec := (← isAt "|->" 1) && (isId || isFieldNameTok firstTok)
  if isRec || (isId && (← isAt ":" 1)) then
    let sep := if isRec then "|->" else ":"
    let parseField (allowKw : Bool) : ParseM (Ident × Expr) := do
      let fname ←
        if allowKw then
          let t ← peek 0
          if isFieldNameTok t then
            modify fun st => { st with cursor := st.cursor + 1 }
            pure t.text
          else expectIdent
        else expectIdent
      let _ ← expect sep
      let val ← parseExpr 0
      return (fname, val)
    let firstField ← parseField true
    let mut fields : Array (Ident × Expr) := #[firstField]
    while ← accept "," do
      fields := fields.push (← parseField false)
    let _ ← expect "]"
    return if isRec then .record fields else .recordSet fields

  if ← isBoundAhead 0 then
    let saved ← get
    match (do
      let bounds ← parseBounds
      if ← accept "|->" then
        let body ← parseExpr 0
        let _ ← expect "]"
        return some (Expr.fnConstruct bounds body)
      else
        return none : ParseM (Option Expr)).run saved with
    | .ok (some e, st') =>
      set st'
      return e
    | _ =>
      set saved

  let expr ← parseExpr 0
  if ← accept "->" then
    let rng ← parseExpr 0
    let _ ← expect "]"
    return .fnSet expr rng

  if ← accept "EXCEPT" then
    let parseUpdate : ParseM ExceptUpdate := do
      let _ ← expect "!"
      let mut path : Array ExceptPath := #[]
      while (← isAt ".") || (← isAt "[") do
        if ← accept "." then
          let fTok ← peek 0
          if !isFieldNameTok fTok then
            failAt s!"Expected a field name but found {describeTok fTok}" (← peekRaw 0)
          if fTok.isAt "@" then
            failAt "@ used in !.@" fTok
          let _ ← advance
          path := path.push (.field fTok.text)
        else
          let _ ← expect "["
          let idxs ← parseSeparated (parseExpr 0)
          let _ ← expect "]"
          path := path.push (.index idxs)
      let _ ← expect "="
      let val ← parseExpr 0
      return .mk path val
    let updates ← parseSeparated parseUpdate
    let _ ← expect "]"
    return .except expr updates

  let _ ← expect "]_"
  let (sub, _) ← parseSubscript false
  return .boxAction expr sub

partial def parseBrace : ParseM Expr := do
  if ← accept "}" then
    return .setEnum #[]
  if (← isBoundAhead 0) && ((← isAt "\\in" 1) || (← isAt "<<" 0)) then
    let saved ← get
    match (do
      let pat ← parsePattern
      let _ ← expect "\\in"
      let dom ← parseExpr 0
      if ← accept ":" then
        let pred ← parseExpr 0
        let _ ← expect "}"
        return some (Expr.setFilter (.mk pat dom) pred)
      else
        return none : ParseM (Option Expr)).run saved with
    | .ok (some e, st') =>
      set st'
      return e
    | _ =>
      set saved

  let first ← parseExpr 0
  if ← accept ":" then
    let bounds ← parseBounds
    let _ ← expect "}"
    return .setMap first bounds
  let mut elems : Array Expr := #[first]
  while ← accept "," do
    elems := elems.push (← parseExpr 0)
  let _ ← expect "}"
  return .setEnum elems

partial def parseTuple (startTok : Token) : ParseM Expr := do
  let elems ←
    if (← isAt ">>") || (← isAt ">>_") then pure #[]
    else parseSeparated (parseExpr 0)
  if ← accept ">>_" then
    if elems.size != 1 then
      failAt "Expected a single action inside <<A>>_v" startTok
    let (sub, _) ← parseSubscript false
    return .angleAction elems[0]! sub
  let _ ← expect ">>"
  return .tuple elems

partial def parseQuantifier (startTok : Token) : ParseM Expr := do
  let isForall := startTok.text == "\\A" || startTok.text == "\\AA"
  let isTemporal := startTok.text == "\\AA" || startTok.text == "\\EE"
  if !isTemporal && (← isBoundAhead 0) then
    let bounds ← parseBounds
    let _ ← expect ":"
    let body ← parseExpr 0
    return if isForall then .forallExpr bounds body else .existsExpr bounds body
  let names ← parseSeparated expectIdent
  let _ ← expect ":"
  let body ← parseExpr 0
  return .unboundedQuant isForall isTemporal names body

partial def parseCase : ParseM Expr := do
  let mut arms : Array CaseArm := #[]
  while true do
    if ← accept "OTHER" then
      let _ ← expect "->"
      let other ← parseExpr 0
      return .caseExpr arms (some other)
    let cond ← parseExpr 0
    let _ ← expect "->"
    let body ← parseExpr 0
    arms := arms.push (.mk cond body)
    if (← isBoxAt "PROVE") || !(← accept "[]") then
      break
  return .caseExpr arms none

partial def parseSelector : ParseM SubexprSelector := do
  let tok ← advance
  if tok.kind == .number then
    return .index (parseNumeralValue tok.text)
  match tok.text with
  | "<<" => return .leftAngle
  | ">>" => return .rightAngle
  | ":"  => return .colon
  | "@"  => return .atSign
  | "("  =>
    modify fun st => { st with cursor := st.cursor - 1 }
    let args ← parseArguments
    return .boundArgs args
  | _ =>
    let args ← if ← isAt "(" then parseArguments else pure #[]
    return .name tok.text args

partial def parseSelections (firstName : Ident) (firstArgs : Array Expr) : ParseM Expr := do
  let mut sels : Array SubexprSelector := #[.name firstName firstArgs]
  while ← isSelectorAhead do
    let _ ← advance
    sels := sels.push (← parseSelector)
  -- Fast path: pure `M!N!Op(args)` without intermediate args or numeric/symbol selectors
  let allNames := sels.all fun s => match s with | .name _ _ => true | _ => false
  if allNames then
    let mut names : Array Ident := #[]
    let mut midHasArgs := false
    let mut lastArgs : Array Expr := #[]
    for k in [0:sels.size] do
      match sels[k]! with
      | .name id args =>
        names := names.push id
        if k + 1 < sels.size then
          if !args.isEmpty then midHasArgs := true
        else
          lastArgs := args
      | _ => pure ()
    if !midHasArgs then
      let qualName := "!".intercalate names.toList
      if lastArgs.isEmpty then return .ident qualName
      else return .apply qualName lastArgs
  return .subexpr sels

partial def parsePrimary (preceding : Option Prec) : ParseM Expr := do
  let tok ← advance
  if tok.kind == .number then
    -- SANY decimal: NUMBER . NUMBER
    if (← isAt ".") && (← peek 1).kind == .number then
      let _ ← advance
      let frac ← advance
      if tok.text.startsWith "\\" || frac.text.startsWith "\\" then
        failAt s!"Expected decimal digits" tok
      return .decimalLit s!"{tok.text}.{frac.text}"
    return .intLit (Int.ofNat (parseNumeralValue tok.text))
  if tok.kind == .decimal then
    return .decimalLit tok.text
  if tok.kind == .str then
    return .strLit tok.text

  let isStepRef := tok.kind == .step && isStepReference tok
  if tok.kind == .ident || isStepRef then
    let name ←
      if isStepRef then
        pure ((← getStepName tok).getD tok.text)
      else
        pure tok.text
    if ← isLabelAhead then
      let params ←
        if ← accept "(" then
          let ps ← parseSeparated expectIdent
          let _ ← expect ")"
          pure ps
        else pure #[]
      let _ ← expect "::"
      let body ← parseExpr 0
      let st ← get
      if let (some prec, some lastO) := (preceding, st.lastOp) then
        if isOperatorExpr body && prec.high >= lastO.low then
          failAt "Removing the label would change expression parsing" tok
      return .label name params body
    let hasArgs ← isAt "("
    if name == "@" && !hasArgs && !(← isSelectorAhead) then
      return .exceptAt
    if !hasArgs && !(← isSelectorAhead) then
      if name == "TRUE" then return .boolLit true
      if name == "FALSE" then return .boolLit false
      return .ident name
    let args ← if hasArgs then parseArguments else pure #[]
    if !(← isSelectorAhead) then
      return .apply name args
    return ← parseSelections name args

  -- Operator used as prefix/nonfix identifier, e.g. `+(1, 2)` or `M!+`
  let isOpNamed := tok.kind == .op && (isOperatorName tok.text || tok.text == "'")
  if isOpNamed && (← isAt "(") then
    let args ← parseArguments
    if ← isSelectorAhead then
      return ← parseSelections tok.text args
    if tok.text == "\\X" && args.size == 2 then
      return .product args
    if tok.text == "'" && args.size == 1 then
      return .unary .prime args[0]!
    return .apply tok.text args
  if isOpNamed then
    if ← isSelectorAhead then
      return ← parseSelections tok.text #[]
    return .ident tok.text

  match tok.text with
  | "(" =>
    let e ← parseExpr 0
    let _ ← expect ")"
    return e
  | "[" => parseBracket
  | "{" => parseBrace
  | "<<" => parseTuple tok
  | "@" => return .exceptAt
  | "\\A" | "\\E" | "\\AA" | "\\EE" => parseQuantifier tok
  | "IF" =>
    let cond ← parseExpr 0
    let _ ← expect "THEN"
    let thenBr ← parseExpr 0
    let _ ← expect "ELSE"
    let elseBr ← parseExpr 0
    return .ite cond thenBr elseBr
  | "CASE" => parseCase
  | "LET" =>
    let mut letDecls : Array LetDecl := #[]
    pushRecursiveScope
    while true do
      if ← accept "RECURSIVE" then
        let rStart ← getCursor
        let decls ← declareRecursive
        letDecls := letDecls.push (.recursive decls (← spanFrom rStart))
      else
        let isLoc ← accept "LOCAL"
        let item ← parseLetItem isLoc
        letDecls := letDecls.push item
      if ← accept "IN" then break
    popRecursiveScope
    let body ← parseExpr 0
    return .letIn letDecls body
  | "CHOOSE" =>
    let pat ← parsePattern
    let dom? ← if ← accept "\\in" then pure (some (← parseExpr 0)) else pure none
    let _ ← expect ":"
    let body ← parseExpr 0
    return .choose pat dom? body
  | "WF_" | "SF_" =>
    let (sub, lastArgs) ← parseSubscript true
    let action ←
      if !(← isAt "(") && lastArgs.size == 1 then
        pure lastArgs[0]!
      else
        let _ ← expect "("
        let a ← parseExpr 0
        let _ ← expect ")"
        pure a
    return if tok.text == "WF_" then .weakFairness sub action else .strongFairness sub action
  | _ =>
    failAt s!"Unexpected {describeTok tok}" tok

partial def parsePrefixOperand (opTok : Token) (low high : Nat) : ParseM Expr := do
  modify fun st => { st with lastOp := some { low := low, high := high }, precedingOp := some { low := low, high := high } }
  let operand ← parseExpr (high + 1)
  let next ← peek 0
  if next.kind == .op then
    let nextHigh? : Option Nat :=
      if isDefinablePostfixOp next.text then some 15
      else (lookupInfix next.text).map (·.high)
    if let some nh := nextHigh? then
      if nh >= low then
        failAt s!"Precedence conflict between {opTok.text} and {next.text}" next
  return operand

partial def parsePrefix : ParseM Expr := do
  let prec := (← get).precedingOp
  modify fun st => { st with precedingOp := none }
  let tok ← peek 0
  if tok.isBullet then
    return ← parseJunctionList
  if tok.kind == .op || tok.kind == .keyword then
    match tok.text with
    | "~" =>
      let _ ← advance
      return .unary .not (← parsePrefixOperand tok 4 4)
    | "-" =>
      let _ ← advance
      return .unary .neg (← parsePrefixOperand tok 12 12)
    | "[]" | "<>" | "ENABLED" | "UNCHANGED" =>
      let _ ← advance
      return .unary (toUnaryOp tok.text) (← parsePrefixOperand tok 4 15)
    | "SUBSET" | "UNION" | "DOMAIN" =>
      let _ ← advance
      return .unary (toUnaryOp tok.text) (← parsePrefixOperand tok 10 13)
    | _ => pure ()
  parsePrimary prec

partial def parseExpr (minPrec : Nat := 0) : ParseM Expr := do
  let mut left ← parsePrefix
  let mut prevInfix : Option (InfixInfo × String) := none
  while true do
    let tok ← peek 0
    if tok.kind != .op then break
    -- Postfix operators (prec 15)
    if isDefinablePostfixOp tok.text && minPrec <= 15 then
      let _ ← advance
      modify fun st => { st with lastOp := some { low := 15, high := 15 } }
      left := .unary (toUnaryOp tok.text) left
      continue
    -- Function application `f[a, b]` (prec 16)
    if tok.text == "[" then
      let _ ← advance
      let args ← parseSeparated (parseExpr 0)
      let _ ← expect "]"
      modify fun st => { st with lastOp := some { low := 16, high := 16 } }
      left := .fnApply left args
      continue
    -- Record field access `r.field` (prec 16)
    if tok.text == "." && isFieldNameTok (← peek 1) then
      let _ ← advance
      let fieldTok ← advance
      left := .fieldAccess left fieldTok.text
      continue
    -- Infix operators
    match lookupInfix tok.text with
    | none => break
    | some inf =>
      if inf.low < minPrec then break
      if let some (prevInf, prevText) := prevInfix then
        let overlapping := !(prevInf.low > inf.high || prevInf.high < inf.low)
        let isChain := prevText == tok.text && inf.assoc
        if overlapping && !isChain && !(prevText == "\\X" && tok.text == "\\X") then
          failAt s!"Precedence conflict between {prevText} and {tok.text}" tok
      let _ ← advance
      if inf.low > 12 && (← isAt "-") then
        failAt s!"Precedence conflict between {tok.text} and -" (← peekRaw 0)
      modify fun st => { st with lastOp := some { low := inf.low, high := inf.high }, precedingOp := some { low := inf.low, high := inf.high } }
      let right ← parseExpr (inf.high + 1)
      let isChained :=
        match prevInfix with
        | some (_, prevText) => prevText == tok.text
        | none => false
      left := mkInfixExpr tok left right isChained
      prevInfix := some (inf, tok.text)
  return left

partial def parseInstance (name : Option Ident) (params : Array OpParam) (isLocal : Bool) (startCursor : Nat) :
    ParseM InstanceDecl := do
  let _ ← expect "INSTANCE"
  let modName ← expectModuleName
  let substs ←
    if ← accept "WITH" then
      parseSeparated do
        let sStart ← getCursor
        let target ← expectSubstTarget
        let _ ← expect "<-"
        let expr ← parseArgument
        return InstanceSubst.mk target expr (← spanFrom sStart)
    else pure #[]
  return InstanceDecl.mk name params modName substs isLocal (← spanFrom startCursor)

partial def parseLetItem (isLocal : Bool) : ParseM LetDecl := do
  let startCursor ← getCursor
  if isAt' (← peek 0) "INSTANCE" then
    return .instanceDecl (← parseInstance none #[] isLocal startCursor)
  let tok ← peek 0
  -- Infix operator definition: `a op b == body`
  if tok.kind == .ident && (← peek 1).kind == .op && (lookupInfix (← peek 1).text).isSome &&
     (← peek 2).kind == .ident && (← isAt "==" 3) then
    let lhs ← expectIdent
    let opTok ← advance
    let rhs ← expectIdent
    let _ ← expect "=="
    let body ← parseExpr 0
    let isRec ← isRecursiveName opTok.text
    return .opDef (.mk opTok.text #[{ name := lhs }, { name := rhs }] body isLocal isRec false (← spanFrom startCursor))
  -- Prefix operator definition: `op a == body`
  let isPrefixDef := tok.kind != .str && tok.kind != .eof && isDefinablePrefixOp tok.text
  let isPostfixDef := tok.kind == .ident && isDefinablePostfixOp (← peek 1).text && (← isAt "==" 2)
  if isPrefixDef || isPostfixDef then
    let opName ← if isPrefixDef then pure tok.text else pure (← peek 1).text
    if isPrefixDef then let _ ← advance
    let param ← expectIdent
    if isPostfixDef then let _ ← advance
    let _ ← expect "=="
    let body ← parseExpr 0
    let isRec ← isRecursiveName opName
    return .opDef (.mk opName #[{ name := param }] body isLocal isRec false (← spanFrom startCursor))
  -- Standard operator / function / named INSTANCE definition
  let name ← expectIdent
  if ← accept "[" then
    let bounds ← parseBounds
    let _ ← expect "]"
    let _ ← expect "=="
    let body ← parseExpr 0
    let isRec ← isRecursiveName name
    return .opDef (.mk name #[] (.fnConstruct bounds body) isLocal isRec true (← spanFrom startCursor))
  let params ← parseOpParams
  let _ ← expect "=="
  if ← isAt "INSTANCE" then
    return .instanceDecl (← parseInstance (some name) params isLocal startCursor)
  let body ← parseExpr 0
  let isRec ← isRecursiveName name
  return .opDef (.mk name params body isLocal isRec false (← spanFrom startCursor))
where
  isAt' (t : Token) (s : String) : Bool := t.isAt s

-- ============================================================================
-- ASSUME / PROVE & Structured Proof Parsing
-- ============================================================================

partial def parseNewSymbol : ParseM NewSymbolDecl := do
  let startCursor ← getCursor
  let isNew ← accept "NEW"
  let tok ← peek 0
  let lvl? := if tok.kind == .keyword then lookupSymbolLevel tok.text else none
  if !isNew && lvl?.isNone then
    failAt s!"Expected a declaration but found {describeTok tok}" (← peekRaw 0)
  if lvl?.isSome then let _ ← advance
  let lvl := lvl?.getD .constant
  if lvl == .variable then
    let name ← expectIdent
    return { name := name, arity := 0, level := lvl, domain := none, span := ← spanFrom startCursor }
  let decl ← parseConstDecl
  let dom? ←
    if lvl == .constant && (← accept "\\in") then
      if decl.arity > 0 then failHere "declared symbol with arguments before \\in"
      pure (some (← parseExpr 0))
    else pure none
  return { name := decl.name, arity := decl.arity, level := lvl, domain := dom?, span := ← spanFrom startCursor }

partial def parseAssumeItem : ParseM AssumeItem := do
  if (← peek 0).kind == .ident && (← isAt "::" 1) && (← isAssumeAt 2) then
    let lbl ← expectIdent
    let _ ← expect "::"
    let ap ← parseAssumeProve
    return .nested (some lbl) ap.assumptions ap.conclusion
  if ← isAssumeAt 0 then
    let ap ← parseAssumeProve
    return .nested none ap.assumptions ap.conclusion
  let tok ← peek 0
  if tok.kind == .keyword && isNewSymbolStart tok.text then
    return .newSym (← parseNewSymbol)
  return .expr (← parseExpr 0)

partial def parseAssumeProve : ParseM AssumeProve := do
  let startCursor ← getCursor
  if ← isBoxAt "ASSUME" then let _ ← advance
  let _ ← expect "ASSUME"
  let assumptions ← parseSeparated parseAssumeItem
  if ← isBoxAt "PROVE" then let _ ← advance
  let _ ← expect "PROVE"
  let concl ← parseExpr 0
  return { assumptions := assumptions, conclusion := concl, span := ← spanFrom startCursor }

partial def isFactAhead : ParseM Bool := do
  let tok ← peek 0
  if tok.kind == .step then return isStepReference tok
  if tok.kind == .keyword then return isFactKeyword tok.text
  if tok.kind == .eof || tok.kind == .moduleEnd || tok.kind == .separator then return false
  return !(← isDefinitionStart)

partial def parseFact : ParseM ProofFact := do
  let tok ← peek 0
  if tok.kind == .op && !isExprPrefix tok.text && isOperatorName tok.text then
    let _ ← advance
    return .opRef tok.text
  if ← accept "MODULE" then
    return .moduleRef (← expectIdent)
  return .expr (← parseExpr 0)

partial def parseFactsAndDefs : ParseM (Array ProofFact × Array ProofFact) := do
  let facts ← if ← isFactAhead then parseSeparated parseFact else pure #[]
  let hasDef := (← accept "DEF") || (← accept "DEFS")
  let defs ← if hasDef then parseSeparated parseFact else pure #[]
  return (facts, defs)

partial def parseUseOrHide : ParseM (Bool × Bool × Array ProofFact × Array ProofFact × Span) := do
  let startCursor ← getCursor
  let kw ← advance
  let isUse := kw.text == "USE"
  let isOnly := isUse && (← accept "ONLY")
  let (facts, defs) ← parseFactsAndDefs
  return (isUse, isOnly, facts, defs, ← spanFrom startCursor)

partial def parseStepBody : ParseM ProofStepBody := do
  if (← isAt "USE") || (← isAt "HIDE") then
    let (isUse, isOnly, facts, defs, _) ← parseUseOrHide
    return .useOrHide isUse isOnly facts defs
  if ← isAt "INSTANCE" then
    let s ← getCursor
    return .instanceStep (← parseInstance none #[] false s)
  if (← isAt "DEFINE") || (← isDefinitionStart) then
    let _ ← accept "DEFINE"
    pushRecursiveScope
    let first ← parseLetItem false
    let mut defs : Array LetDecl := #[first]
    while ← isDefinitionStart do
      defs := defs.push (← parseLetItem false)
    popRecursiveScope
    return .defineStep defs
  if ← accept "HAVE" then
    return .haveStep (← parseExpr 0)
  if ← accept "TAKE" then
    if ← isBoundAhead 0 then
      return .takeStep #[] (← parseBounds)
    else
      return .takeStep (← parseSeparated expectIdent) #[]
  if ← accept "WITNESS" then
    return .witnessStep (← parseSeparated (parseExpr 0))
  if ← accept "PICK" then
    let (names, bounds) ←
      if ← isNameListAhead ":" then
        pure (← parseSeparated expectIdent, #[])
      else
        pure (#[], ← parseBounds)
    let _ ← expect ":"
    let body ← parseExpr 0
    return .pickStep names bounds body
  if ← accept "CASE" then
    return .caseStep (← parseExpr 0)
  let isSuff ← accept "SUFFICES"
  let stmt ←
    if ← isAssumeAt 0 then pure (TheoremStmt.assumeProve (← parseAssumeProve))
    else pure (TheoremStmt.expr (← parseExpr 0))
  return .assert isSuff stmt

partial def parseProofStep : ParseM ProofStep := do
  let startCursor ← getCursor
  let stepTok ← peek 0
  if stepTok.kind != .step then
    failAt s!"Expected a step number but found {describeTok stepTok}" (← peekRaw 0)
  let ok ← checkAndUpdateStepLevel stepTok
  if !ok then
    failAt "Proof step's number has bad level" stepTok
  let _ ← advance
  let lvl := (← getCurrentProofLevel).toNat
  let lbl ← getStepName stepTok
  let body ←
    if ← accept "QED" then pure ProofStepBody.qed
    else parseStepBody
  let isProvable :=
    match body with
    | .qed | .pickStep _ _ _ | .caseStep _ | .assert _ _ => true
    | _ => false
  let hasProof ← isProofStartTok (← peek 0)
  let subProof ←
    if hasProof && isProvable then parseProof
    else pure ProofSkeleton.none
  return .mk lvl lbl stepTok.text body subProof (← spanFrom startCursor)

partial def parseProof : ParseM ProofSkeleton := do
  let startCursor ← getCursor
  modify fun st => { st with proofLevels := st.proofLevels.push (-1) }
  let _ ← accept "PROOF"
  let res ←
    if ← accept "BY" then
      let isOnly ← accept "ONLY"
      let (facts, defs) ← parseFactsAndDefs
      pure (ProofSkeleton.byFacts isOnly facts defs (← spanFrom startCursor))
    else if ← accept "OBVIOUS" then
      pure (ProofSkeleton.obvious (← spanFrom startCursor))
    else if ← accept "OMITTED" then
      pure (ProofSkeleton.omitted (← spanFrom startCursor))
    else
      let first ← parseProofStep
      let mut items : Array ProofStep := #[first]
      while true do
        match items.back!.body with
        | .qed => break
        | _ => items := items.push (← parseProofStep)
      let lvl := (← getCurrentProofLevel).toNat
      pure (ProofSkeleton.steps lvl items (← spanFrom startCursor))
  modify fun st => { st with proofLevels := st.proofLevels.pop }
  return res

-- ============================================================================
-- Module-level Declarations & Module Body
-- ============================================================================

partial def parseFactName : ParseM (Option Ident) := do
  if (← peek 0).kind == .ident && (← isAt "==" 1) then
    let name ← expectIdent
    let _ ← advance
    return some name
  return none

partial def parseModuleBody (embeddedCfg : Option String) : ParseM Module := do
  let startCursor ← getCursor
  let _ ← expect "----"
  let _ ← expect "MODULE"
  let modName ← expectModuleName
  let _ ← expect "----"

  let mut extendsList : Array Ident := #[]
  let mut constants : Array ConstDecl := #[]
  let mut variables : Array VarDecl := #[]
  let mut opDefs : Array OpDef := #[]
  let mut instances : Array InstanceDecl := #[]
  let mut assumptions : Array AssumeDecl := #[]
  let mut theorems : Array TheoremDecl := #[]
  let mut submodules : Array Module := #[]
  let mut decls : Array Decl := #[]

  pushRecursiveScope
  if ← accept "EXTENDS" then
    extendsList ← parseSeparated expectModuleName

  while true do
    let unitStart ← getCursor
    let tok ← peek 0
    if tok.kind == .moduleEnd then
      let _ ← advance
      popRecursiveScope
      return Module.mk modName extendsList constants variables opDefs instances
                       assumptions theorems submodules decls embeddedCfg (← spanFrom startCursor)
    if tok.kind == .eof then
      failAt "Expected \"====\" to close module" (← peekRaw 0)
    if tok.kind == .separator then
      if ← isAt "MODULE" 1 then
        let sub ← parseModuleBody none
        submodules := submodules.push sub
        decls := decls.push (.submodule sub)
      else
        let _ ← advance
      continue

    if tok.kind == .keyword then
      match tok.text with
      | "CONSTANT" | "CONSTANTS" =>
        let _ ← advance
        let cs ← parseConstDecls
        constants := constants ++ cs
        decls := decls.push (.constants cs (← spanFrom unitStart))
        continue
      | "VARIABLE" | "VARIABLES" =>
        let _ ← advance
        let vs ← parseSeparated do
          let vStart ← getCursor
          let vName ← expectIdent
          return { name := vName, span := ← spanFrom vStart : VarDecl }
        variables := variables ++ vs
        decls := decls.push (.variables vs (← spanFrom unitStart))
        continue
      | "RECURSIVE" =>
        let _ ← advance
        let rs ← declareRecursive
        decls := decls.push (.recursive rs (← spanFrom unitStart))
        continue
      | "ASSUME" | "ASSUMPTION" | "AXIOM" =>
        let kw ← advance
        let name? ← parseFactName
        let expr ← parseExpr 0
        let assm : AssumeDecl := {
          name := name?
          expr := expr
          isAxiom := kw.text == "AXIOM"
          span := ← spanFrom unitStart
        }
        assumptions := assumptions.push assm
        decls := decls.push (.assumeDecl assm)
        if let some n := name? then
          if !opDefs.any (·.name == n) then
            opDefs := opDefs.push (.mk n #[] expr false false false assm.span)
        continue
      | "USE" | "HIDE" =>
        if (← isAt "USE") && (← isAt "ONLY" 1) then
          failAt "USE ONLY is not allowed at module level" tok
        let (isUse, isOnly, facts, defs, sp) ← parseUseOrHide
        decls := decls.push (.useOrHide isUse isOnly facts defs sp)
        continue
      | "INSTANCE" =>
        let inst ← parseInstance none #[] false unitStart
        instances := instances.push inst
        decls := decls.push (.instanceDecl inst)
        continue
      | "LOCAL" =>
        let _ ← advance
        if ← isAt "INSTANCE" then
          let inst ← parseInstance none #[] true unitStart
          instances := instances.push inst
          decls := decls.push (.instanceDecl inst)
        else
          match ← parseLetItem true with
          | .opDef d =>
            opDefs := opDefs.push d
            decls := decls.push (.opDef d)
          | .instanceDecl inst =>
            instances := instances.push inst
            decls := decls.push (.instanceDecl inst)
          | .recursive rs sp =>
            decls := decls.push (.recursive rs sp)
        continue
      | kw =>
        if isTheoremKeyword kw then
          let _ ← advance
          let name? ← parseFactName
          let stmt ←
            if ← isAssumeAt 0 then pure (TheoremStmt.assumeProve (← parseAssumeProve))
            else pure (TheoremStmt.expr (← parseExpr 0))
          let prf ←
            if ← isProofStartTok (← peek 0) then parseProof
            else pure ProofSkeleton.none
          let thm : TheoremDecl := {
            name := name?
            keyword := kw
            statement := stmt
            proof := prf
            span := ← spanFrom unitStart
          }
          theorems := theorems.push thm
          decls := decls.push (.theoremDecl thm)
          if let (some n, .expr e) := (name?, stmt) then
            if !opDefs.any (·.name == n) then
              opDefs := opDefs.push (.mk n #[] e false false false thm.span)
          continue

    -- Default: operator / function / named INSTANCE definition
    match ← parseLetItem false with
    | .opDef d =>
      opDefs := opDefs.push d
      decls := decls.push (.opDef d)
    | .instanceDecl inst =>
      instances := instances.push inst
      decls := decls.push (.instanceDecl inst)
    | .recursive rs sp =>
      decls := decls.push (.recursive rs sp)

  return Module.mk modName extendsList constants variables opDefs instances
                   assumptions theorems submodules decls embeddedCfg (← spanFrom startCursor)

end

end Parser

@[inline] def readAtAsIdent (t : Token) : Token :=
  if t.kind == .op && t.text == "@" then { t with kind := .ident } else t

/-- Parse a complete TLA+ module source file into a `Module` AST. -/
def parseModule (source : String) : Except ParseError Module := do
  let (rawTokens, embeddedCfg) ← Lexer.tokenizeModule source
  let tokens := rawTokens.map readAtAsIdent
  let (mod, _) ← (Parser.parseModuleBody embeddedCfg).run { tokens := tokens }
  return mod

/-- Parse a standalone TLA+ expression (useful for CLI `-inv <expr>` and tests). -/
def parseExpr (source : String) : Except ParseError Expr := do
  let rawTokens ← Lexer.tokenizeExpr source
  let tokens := rawTokens.map readAtAsIdent
  let (expr, st) ← (Parser.parseExpr 0).run { tokens := tokens }
  let trailing :=
    if h : st.cursor < tokens.size then tokens[st.cursor]
    else { kind := .eof, text := "" }
  if trailing.kind != .eof then
    throw { message := s!"Unexpected trailing token \"{trailing.text}\"", span := trailing.span }
  return expr

end Tla.Syntax
