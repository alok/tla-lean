/-
  Tla/Syntax/Config.lean
  Full TLC `.cfg` model configuration parser.
  Supports INIT, NEXT, SPECIFICATION, INVARIANT(S), PROPERTY/PROPERTIES,
  CONSTRAINT(S), ACTION_CONSTRAINT(S), CONSTANT(S) (`C = val`, `C = [Mod] val`,
  `Op(a,b) = val`, `Op <- Target`, `Op <- [Mod] Target`, qualified names `M!C`,
  nested sets, model values, strings, ints incl. negative, bools),
  SYMMETRY, VIEW, ALIAS, CHECK_DEADLOCK, POSTCONDITION(S), _POSSIBLE,
  _PERIODIC, _RL_REWARD, and TLC 1.7.4 TYPE / TYPE_CONSTRAINT.
  Pure, computable, `autoImplicit = false`.
-/
import Tla.Syntax.Lexer

namespace Tla.Syntax

namespace Config

inductive CfgTokKind where
  | word
  | number
  | basedNumber
  | str
  | eof
  deriving Repr, BEq, DecidableEq, Inhabited

structure CfgToken where
  kind   : CfgTokKind
  text   : String
  line   : Nat := 1
  column : Nat := 1
  deriving Repr, BEq, Inhabited

def isConfigKeyword (s : String) (tlc174 : Bool) : Bool :=
  match s with
  | "CONSTANT" | "CONSTANTS"
  | "INIT" | "NEXT" | "SPECIFICATION"
  | "INVARIANT" | "INVARIANTS"
  | "PROPERTY" | "PROPERTIES"
  | "CONSTRAINT" | "CONSTRAINTS"
  | "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS"
  | "SYMMETRY" | "VIEW" | "CHECK_DEADLOCK" => true
  | "ALIAS" | "POSTCONDITION" | "POSTCONDITIONS"
  | "_POSSIBLE" | "_PERIODIC" | "_RL_REWARD" => !tlc174
  | "TYPE" | "TYPE_CONSTRAINT" => tlc174
  | _ => false

def mkCfgErr (line col : Nat) (problem : String) : ConfigError :=
  { message := s!"TLC found an error in the configuration file at line {line}\n{problem}"
    line := line
    column := col }

def mkDupErr (line col : Nat) (kw : String) : ConfigError :=
  mkCfgErr line col s!"The keyword {kw} appeared twice."

/-- ByteArray-backed tokenizer for TLC `.cfg` files (matching SANY lexer behavior). -/
def tokenizeConfig (source : String) : Except ConfigError (Array CfgToken) := do
  -- Append newline so a trailing `\*` comment ends cleanly, matching TLC.
  let bs := (source ++ "\n").toUTF8
  let n := bs.size
  let mut i : Nat := 0
  let mut line : Nat := 1
  let mut col0 : Nat := 0
  let mut tokens : Array CfgToken := #[]

  while i < n do
    let b := Lexer.getByte bs i

    -- Whitespace (incl. \v = 11, \f = 12)
    if b == 32 || b == 9 || b == 10 || b == 13 || b == 11 || b == 12 then
      if b == 10 then
        line := line + 1
        col0 := 0
      else if b == 13 then
        if Lexer.getByte bs (i + 1) != 10 then
          line := line + 1
          col0 := 0
      else
        col0 := Lexer.advanceCol0 col0 b
      i := i + 1
      continue

    -- Line comment `\* ...`
    if b == 92 && Lexer.getByte bs (i + 1) == 42 then
      i := i + 2
      col0 := col0 + 2
      while i < n do
        let c := Lexer.getByte bs i
        if c == 10 || c == 13 then break
        col0 := Lexer.advanceCol0 col0 c
        i := i + 1
      continue

    -- Nested block comment `(* ... *)`
    if b == 40 && Lexer.getByte bs (i + 1) == 42 then
      let startL := line
      let startC := col0 + 1
      let mut depth : Nat := 1
      i := i + 2
      col0 := col0 + 2
      while depth > 0 do
        if i >= n then
          throw { message := s!"TLC found an error in the configuration file:\nUnterminated comment at line {startL}"
                  line := startL, column := startC }
        let c0 := Lexer.getByte bs i
        let c1 := Lexer.getByte bs (i + 1)
        if c0 == 40 && c1 == 42 then
          depth := depth + 1; i := i + 2; col0 := col0 + 2
        else if c0 == 42 && c1 == 41 then
          depth := depth - 1; i := i + 2; col0 := col0 + 2
        else if c0 == 10 then
          line := line + 1; col0 := 0; i := i + 1
        else if c0 == 13 then
          if c1 != 10 then line := line + 1; col0 := 0
          i := i + 1
        else
          col0 := Lexer.advanceCol0 col0 c0; i := i + 1
      continue

    -- String literal `"..."`
    if b == 34 then
      let startL := line
      let startC := col0 + 1
      let startOff := i
      i := i + 1
      col0 := col0 + 1
      let mut closed := false
      while i < n do
        let c := Lexer.getByte bs i
        if c == 34 then
          i := i + 1
          col0 := col0 + 1
          closed := true
          break
        if c == 10 || c == 13 then
          throw { message := s!"TLC found an error in the configuration file:\nUnterminated string at line {startL}"
                  line := startL, column := startC }
        if c == 92 && i + 1 < n then
          -- Advance past escaped char; parser rejects backslashes in cfg strings like TLC
          i := i + 2
          col0 := col0 + 2
        else
          col0 := Lexer.advanceCol0 col0 c
          i := i + 1
      if !closed then
        throw { message := s!"TLC found an error in the configuration file:\nUnterminated string at line {startL}"
                line := startL, column := startC }
      let raw := Lexer.sliceStr bs startOff i
      tokens := tokens.push { kind := .str, text := raw, line := startL, column := startC }
      continue

    -- Based number `\b...`, `\o...`, `\h...`
    let basedLen := Lexer.matchBasedNumber bs i
    if basedLen > 0 then
      let tokC := col0 + 1
      let text := Lexer.sliceStr bs i (i + basedLen)
      i := i + basedLen
      col0 := col0 + basedLen
      tokens := tokens.push { kind := .basedNumber, text := text, line := line, column := tokC }
      continue

    -- Identifiers / numbers
    if Lexer.isIdentChar b then
      let tokC := col0 + 1
      let mut wordEnd := i
      let mut hasLetter := false
      let mut digitsEnd := i
      let mut allDigits := true
      while wordEnd < n && Lexer.isIdentChar (Lexer.getByte bs wordEnd) do
        let c := Lexer.getByte bs wordEnd
        if Lexer.isAsciiLetter c then
          hasLetter := true
          allDigits := false
        else if !Lexer.isDigit c then
          allDigits := false
        else if allDigits then
          digitsEnd := wordEnd + 1
        wordEnd := wordEnd + 1
      if digitsEnd == wordEnd then
        let text := Lexer.sliceStr bs i wordEnd
        col0 := col0 + (wordEnd - i)
        i := wordEnd
        tokens := tokens.push { kind := .number, text := text, line := line, column := tokC }
        continue
      if !hasLetter then
        if b == 95 then
          i := i + 1; col0 := col0 + 1
          tokens := tokens.push { kind := .word, text := "_", line := line, column := tokC }
        else
          let text := Lexer.sliceStr bs i digitsEnd
          col0 := col0 + (digitsEnd - i)
          i := digitsEnd
          tokens := tokens.push { kind := .number, text := text, line := line, column := tokC }
        continue
      let text := Lexer.sliceStr bs i wordEnd
      col0 := col0 + (wordEnd - i)
      i := wordEnd
      tokens := tokens.push { kind := .word, text := text, line := line, column := tokC }
      continue

    -- Backslash operators
    if b == 92 && Lexer.isAsciiLetter (Lexer.getByte bs (i + 1)) then
      let tokC := col0 + 1
      let mut wEnd := i + 1
      while wEnd < n && Lexer.isAsciiLetter (Lexer.getByte bs wEnd) do
        wEnd := wEnd + 1
      let mut matchLen : Nat := 0
      let mut k := wEnd - (i + 1)
      while k > 0 do
        let cand := Lexer.sliceStr bs (i + 1) (i + 1 + k)
        match lookupBackslashOp cand with
        | some _ =>
          matchLen := k + 1
          break
        | none => k := k - 1
      let len := if matchLen == 0 then 1 else matchLen
      let raw := Lexer.sliceStr bs i (i + len)
      i := i + len
      col0 := col0 + len
      tokens := tokens.push { kind := .word, text := raw, line := line, column := tokC }
      continue

    -- Symbol operators / punctuation
    match Lexer.matchSymbolOp bs i with
    | some (raw, len) =>
      let tokC := col0 + 1
      i := i + len
      col0 := col0 + len
      tokens := tokens.push { kind := .word, text := raw, line := line, column := tokC }
      continue
    | none =>
      let (cp, byteLen) := Lexer.decodeUtf8 bs i
      let ch := Lexer.sliceStr bs i (i + byteLen)
      if cp.toNat >= 128 then
        let tokC := col0 + 1
        i := i + byteLen
        col0 := col0 + 1
        tokens := tokens.push { kind := .word, text := ch, line := line, column := tokC }
      else
        throw { message := s!"TLC found an error in the configuration file:\nUnexpected character \"{ch}\" at line {line}"
                line := line, column := col0 + 1 }

  tokens := tokens.push { kind := .eof, text := "", line := line, column := col0 + 1 }
  return tokens

structure CfgParserState where
  tokens : Array CfgToken
  idx    : Nat := 0
  tlc174 : Bool := false

abbrev CfgM := StateT CfgParserState (Except ConfigError)

def peekCfg : CfgM CfgToken := do
  let st ← get
  if h : st.idx < st.tokens.size then
    return st.tokens[st.idx]
  else
    return st.tokens.back!

def advanceCfg : CfgM CfgToken := do
  let st ← get
  let tok :=
    if h : st.idx < st.tokens.size then st.tokens[st.idx]
    else st.tokens.back!
  if st.idx < st.tokens.size then
    set { st with idx := st.idx + 1 }
  return tok

def parseNaturalInt (s : String) : Int :=
  Int.ofNat (parseNumeralValue s)

def parseLeafValue (tok : CfgToken) : CfgM ConfigValue := do
  match tok.kind with
  | .basedNumber =>
    throw { message := s!"For input string: \"{tok.text}\"", line := tok.line, column := tok.column }
  | .number =>
    return .int (parseNaturalInt tok.text)
  | .str =>
    if tok.text.contains '\\' then
      throw { message := s!"TLC found an error in the configuration file:\nescape sequences are not supported in strings at line {tok.line}"
              line := tok.line, column := tok.column }
    -- Strip surrounding quotes
    let inner := ((tok.text.drop 1).dropEnd 1).toString
    return .str inner
  | .word =>
    if tok.text == "-" then
      let next ← advanceCfg
      if next.kind == .number then
        return .int (-(parseNaturalInt next.text))
      else
        throw (mkCfgErr next.line next.column "It was expecting a number after -, but did not find it.")
    else if tok.text == "TRUE" then
      return .bool true
    else if tok.text == "FALSE" then
      return .bool false
    else
      return .modelVal tok.text
  | .eof =>
    throw (mkCfgErr tok.line tok.column "It was expecting a value, but did not find it.")

partial def parseConfigValue (first : CfgToken) : CfgM ConfigValue := do
  if first.kind == .word && first.text == "{" then
    let elem ← advanceCfg
    if elem.kind == .word && elem.text == "}" then
      return .set #[]
    let mut elems : Array ConfigValue := #[]
    let mut cur := elem
    while true do
      let v ← parseConfigValue cur
      elems := elems.push v
      let sep ← advanceCfg
      if sep.kind == .word && sep.text == "," then
        cur ← advanceCfg
      else if sep.kind == .word && sep.text == "}" then
        return .set elems
      else
        throw (mkCfgErr sep.line sep.column "It was expecting }, but did not find it.")
    return .set elems
  else
    parseLeafValue first

def parseModuleScope (op : String) : CfgM Ident := do
  let name ← advanceCfg
  if name.kind == .eof then
    throw (mkCfgErr name.line name.column s!"Expected an identifier after {op}[.")
  let close ← advanceCfg
  if close.kind != .word || close.text != "]" then
    throw (mkCfgErr close.line close.column "It was expecting ], but did not find it.")
  return name.text

def parseConstantEntry (first : CfgToken) (kwLine kwCol : Nat) (cfg : ModelConfig) :
    CfgM ModelConfig := do
  let startIdx := (← get).idx - 1
  let mut name := first.text
  let mut tok ← advanceCfg
  while tok.kind == .word && tok.text == "!" do
    let part ← advanceCfg
    if part.kind == .eof then
      throw (mkCfgErr part.line part.column "Expected an identifier after !.")
    name := name ++ "!" ++ part.text
    tok ← advanceCfg

  let mut cfg := cfg
  if tok.kind == .word && tok.text == "<-" then
    let mut rhs ← advanceCfg
    if rhs.kind == .word && rhs.text == "[" then
      let modName ← parseModuleScope "<-"
      let target ← advanceCfg
      if target.kind == .eof then
        throw (mkCfgErr target.line target.column "Expected an identifier after <-[mod].")
      cfg := { cfg with overrides := cfg.overrides.push { name := name, target := target.text, module := some modName } }
    else
      if rhs.kind == .eof then
        throw (mkCfgErr rhs.line rhs.column "Expected an identifier after <-.")
      cfg := { cfg with overrides := cfg.overrides.push { name := name, target := rhs.text, module := none } }
  else
    let mut args? : Option (Array ConfigValue) := none
    if tok.kind == .word && tok.text == "(" then
      let mut argVals : Array ConfigValue := #[]
      while true do
        let argTok ← advanceCfg
        let v ← parseConfigValue argTok
        argVals := argVals.push v
        tok ← advanceCfg
        if tok.kind != .word || tok.text != "," then
          break
      if tok.kind != .word || tok.text != ")" then
        throw (mkCfgErr kwLine kwCol "")
      args? := some argVals
      tok ← advanceCfg
    if tok.kind != .word || tok.text != "=" then
      throw (mkCfgErr tok.line tok.column "It was expecting = or <-, but did not find it.")
    let valFirst ← advanceCfg
    let (mod?, actualFirst) ←
      if valFirst.kind == .word && valFirst.text == "[" then
        let m ← parseModuleScope "="
        let f ← advanceCfg
        pure (some m, f)
      else
        pure (none, valFirst)
    let val ← parseConfigValue actualFirst
    cfg := { cfg with constants := cfg.constants.push { name := name, value := val, args := args?, module := mod? } }

  let endIdx := (← get).idx
  let toks := (← get).tokens
  let mut parts : Array String := #[]
  for k in [startIdx:endIdx] do
    if h : k < toks.size then
      parts := parts.push toks[k].text
  cfg := { cfg with rawConstants := cfg.rawConstants.push (" ".intercalate parts.toList) }
  return cfg

def parseConfigImpl : CfgM ModelConfig := do
  let tlc174 := (← get).tlc174
  let mut cfg : ModelConfig := {}
  let mut deadlockSet := false
  let mut seenType := false
  let mut seenTypeConstraint := false
  let mut kwTok ← advanceCfg

  let readArg (kw : String) (kwLine kwCol : Nat) : CfgM CfgToken := do
    let arg ← advanceCfg
    if arg.kind == .eof then
      throw (mkCfgErr kwLine kwCol s!"The keyword {kw} was not followed by an identifier.")
    return arg

  let readNameList (existing : Array Ident) : CfgM (Array Ident × CfgToken) := do
    let mut acc := existing
    while true do
      let t ← advanceCfg
      if t.kind == .eof || (t.kind == .word && isConfigKeyword t.text tlc174) then
        return (acc, t)
      acc := acc.push t.text
    return (acc, { kind := .eof, text := "" })

  while kwTok.kind != .eof do
    let kw := kwTok.text
    let line := kwTok.line
    let col := kwTok.column
    if kwTok.kind != .word || !isConfigKeyword kw tlc174 then
      throw (mkCfgErr line col "It was expecting a keyword, but did not find it.")

    match kw with
    | "INIT" =>
      let arg ← readArg kw line col
      if cfg.init.isSome then throw (mkDupErr line col kw)
      cfg := { cfg with init := some arg.text }
      kwTok ← advanceCfg
    | "NEXT" =>
      let arg ← readArg kw line col
      if cfg.next.isSome then throw (mkDupErr line col kw)
      cfg := { cfg with next := some arg.text }
      kwTok ← advanceCfg
    | "SPECIFICATION" =>
      let arg ← readArg kw line col
      if cfg.specification.isSome then throw (mkDupErr line col kw)
      cfg := { cfg with specification := some arg.text }
      kwTok ← advanceCfg
    | "VIEW" =>
      let arg ← readArg kw line col
      if cfg.view.isSome then throw (mkDupErr line col kw)
      cfg := { cfg with view := some arg.text }
      kwTok ← advanceCfg
    | "SYMMETRY" =>
      let arg ← readArg kw line col
      if cfg.symmetry.isSome then throw (mkDupErr line col kw)
      cfg := { cfg with symmetry := some arg.text }
      kwTok ← advanceCfg
    | "ALIAS" =>
      let arg ← readArg kw line col
      if cfg.alias.isSome then throw (mkDupErr line col kw)
      cfg := { cfg with alias := some arg.text }
      kwTok ← advanceCfg
    | "_PERIODIC" =>
      let arg ← readArg kw line col
      if cfg.periodic.isSome then throw (mkDupErr line col kw)
      cfg := { cfg with periodic := some arg.text }
      kwTok ← advanceCfg
    | "_RL_REWARD" =>
      let arg ← readArg kw line col
      if cfg.rlReward.isSome then throw (mkDupErr line col kw)
      cfg := { cfg with rlReward := some arg.text }
      kwTok ← advanceCfg
    | "INVARIANT" | "INVARIANTS" =>
      let (xs, nextTok) ← readNameList cfg.invariants
      cfg := { cfg with invariants := xs }
      kwTok := nextTok
    | "PROPERTY" | "PROPERTIES" =>
      let (xs, nextTok) ← readNameList cfg.properties
      cfg := { cfg with properties := xs }
      kwTok := nextTok
    | "CONSTRAINT" | "CONSTRAINTS" =>
      let (xs, nextTok) ← readNameList cfg.constraints
      cfg := { cfg with constraints := xs }
      kwTok := nextTok
    | "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" =>
      let (xs, nextTok) ← readNameList cfg.actionConstraints
      cfg := { cfg with actionConstraints := xs }
      kwTok := nextTok
    | "POSTCONDITION" | "POSTCONDITIONS" =>
      let (xs, nextTok) ← readNameList cfg.postconditions
      cfg := { cfg with postconditions := xs }
      kwTok := nextTok
    | "_POSSIBLE" =>
      let (xs, nextTok) ← readNameList cfg.possible
      cfg := { cfg with possible := xs }
      kwTok := nextTok
    | "CONSTANT" | "CONSTANTS" =>
      let mut nextKw : CfgToken := { kind := .eof, text := "" }
      while true do
        let first ← advanceCfg
        if first.kind == .eof || (first.kind == .word && isConfigKeyword first.text tlc174) then
          nextKw := first
          break
        cfg ← parseConstantEntry first line col cfg
      kwTok := nextKw
    | "CHECK_DEADLOCK" =>
      let arg ← readArg kw line col
      if arg.kind != .word || (arg.text != "TRUE" && arg.text != "FALSE") then
        throw (mkCfgErr arg.line arg.column "It was expecting TRUE or FALSE, but did not find it.")
      if deadlockSet then throw (mkDupErr line col kw)
      deadlockSet := true
      cfg := { cfg with checkDeadlock := arg.text == "TRUE" }
      kwTok ← advanceCfg
    | "TYPE" =>
      let _ ← readArg kw line col
      if seenType then throw (mkDupErr line col kw)
      seenType := true
      kwTok ← advanceCfg
    | "TYPE_CONSTRAINT" =>
      let _ ← readArg kw line col
      if seenTypeConstraint then throw (mkDupErr line col kw)
      seenTypeConstraint := true
      kwTok ← advanceCfg
    | _ =>
      throw (mkCfgErr line col "It was expecting a keyword, but did not find it.")

  return cfg

end Config

/-- Parse a TLC `.cfg` model configuration string into `ModelConfig`. -/
def parseConfig (source : String) (tlc174 : Bool := false) : Except ConfigError ModelConfig := do
  let tokens ← Config.tokenizeConfig source
  let (cfg, _) ← Config.parseConfigImpl.run { tokens := tokens, idx := 0, tlc174 := tlc174 }
  return cfg

end Tla.Syntax
