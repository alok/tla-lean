/-
  Tla/Syntax/Lexer.lean
  Fast `ByteArray`-backed TLA+ lexer supporting ASCII + Unicode operators,
  nested `(* ... *)` comments, `\*` comments, `\b`/`\o`/`\h` numerals,
  string escapes, proof step tokens, `---- MODULE` / `====` framing,
  embedded `---- CONFIG` extraction, and tab-width-8 column tracking.
  Pure, computable, `autoImplicit = false`.
-/
import Tla.Syntax.Token

namespace Tla.Syntax

namespace Lexer

@[inline] def getByte (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

@[inline] def isDigit (b : UInt8) : Bool :=
  b >= 48 && b <= 57

@[inline] def isAsciiLetter (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122)

@[inline] def isIdentChar (b : UInt8) : Bool :=
  isAsciiLetter b || isDigit b || b == 95

@[inline] def isBinDigit (b : UInt8) : Bool :=
  b == 48 || b == 49

@[inline] def isOctDigit (b : UInt8) : Bool :=
  b >= 48 && b <= 55

@[inline] def isHexDigit (b : UInt8) : Bool :=
  isDigit b || (b >= 65 && b <= 70) || (b >= 97 && b <= 102)

@[inline] def sliceStr (bs : ByteArray) (start stop : Nat) : String :=
  String.fromUTF8! (bs.extract start stop)

@[inline] def startsWithAscii (bs : ByteArray) (i : Nat) (s : String) : Bool :=
  let pat := s.toUTF8
  let m := pat.size
  if i + m > bs.size then false
  else
    Id.run do
      for k in [0:m] do
        if getByte bs (i + k) != getByte pat k then
          return false
      return true

/-- Advance visual 0-based column width by one byte (tab width 8, UTF-8 continuation bytes width 0). -/
@[inline] def advanceCol0 (col0 : Nat) (b : UInt8) : Nat :=
  if b == 9 then col0 + (8 - (col0 % 8))
  else if (b &&& 0xC0) == 0x80 then col0
  else col0 + 1

/-- Decode one UTF-8 codepoint at byte offset `i`, returning `(codepoint, byteLen)`. -/
@[inline] def decodeUtf8 (bs : ByteArray) (i : Nat) : UInt32 × Nat :=
  let b0 := getByte bs i
  if b0 < 0x80 then
    (b0.toUInt32, 1)
  else if (b0 &&& 0xE0) == 0xC0 then
    let b1 := getByte bs (i + 1)
    let cp := (((b0 &&& 0x1F).toUInt32 <<< 6) ||| (b1 &&& 0x3F).toUInt32)
    (cp, 2)
  else if (b0 &&& 0xF0) == 0xE0 then
    let b1 := getByte bs (i + 1)
    let b2 := getByte bs (i + 2)
    let cp := (((b0 &&& 0x0F).toUInt32 <<< 12) |||
               ((b1 &&& 0x3F).toUInt32 <<< 6) |||
               (b2 &&& 0x3F).toUInt32)
    (cp, 3)
  else if (b0 &&& 0xF8) == 0xF0 then
    let b1 := getByte bs (i + 1)
    let b2 := getByte bs (i + 2)
    let b3 := getByte bs (i + 3)
    let cp := (((b0 &&& 0x07).toUInt32 <<< 18) |||
               ((b1 &&& 0x3F).toUInt32 <<< 12) |||
               ((b2 &&& 0x3F).toUInt32 <<< 6) |||
               (b3 &&& 0x3F).toUInt32)
    (cp, 4)
  else
    (b0.toUInt32, 1)

/-- Match an ASCII symbol operator starting at byte offset `i` (longest match). -/
def matchSymbolOp (bs : ByteArray) (i : Nat) : Option (String × Nat) :=
  let b0 := getByte bs i
  let b1 := getByte bs (i + 1)
  let b2 := getByte bs (i + 2)
  let b3 := getByte bs (i + 3)
  match b0.toNat with
  | 45 => -- '-'
    if b1 == 43 && b2 == 45 && b3 == 62 then some ("-+->", 4)
    else if b1 == 62 then some ("->", 2)
    else if b1 == 124 then some ("-|", 2)
    else if b1 == 45 then some ("--", 2)
    else if b1 == 46 then some ("-.", 2)
    else some ("-", 1)
  | 40 => -- '('
    if b1 == 92 && b2 == 88 && b3 == 41 then some ("(\\X)", 4)
    else if b1 == 43 && b2 == 41 then some ("(+)", 3)
    else if b1 == 45 && b2 == 41 then some ("(-)", 3)
    else if b1 == 46 && b2 == 41 then some ("(.)", 3)
    else if b1 == 47 && b2 == 41 then some ("(/)", 3)
    else some ("(", 1)
  | 60 => -- '<'
    if b1 == 61 && b2 == 62 then some ("<=>", 3)
    else if b1 == 60 then some ("<<", 2)
    else if b1 == 61 then some ("<=", 2)
    else if b1 == 62 then some ("<>", 2)
    else if b1 == 45 then some ("<-", 2)
    else if b1 == 58 then some ("<:", 2)
    else some ("<", 1)
  | 124 => -- '|'
    if b1 == 45 && b2 == 62 then some ("|->", 3)
    else if b1 == 45 then some ("|-", 2)
    else if b1 == 61 then some ("|=", 2)
    else if b1 == 124 then some ("||", 2)
    else some ("|", 1)
  | 46 => -- '.'
    if b1 == 46 && b2 == 46 then some ("...", 3)
    else if b1 == 46 then some ("..", 2)
    else some (".", 1)
  | 58 => -- ':'
    if b1 == 58 && b2 == 61 then some ("::=", 3)
    else if b1 == 58 then some ("::", 2)
    else if b1 == 61 then some (":=", 2)
    else if b1 == 62 then some (":>", 2)
    else some (":", 1)
  | 62 => -- '>'
    if b1 == 62 && b2 == 95 then some (">>_" , 3)
    else if b1 == 62 then some (">>", 2)
    else if b1 == 61 then some (">=", 2)
    else some (">", 1)
  | 61 => -- '='
    if b1 == 61 then some ("==", 2)
    else if b1 == 62 then some ("=>", 2)
    else if b1 == 60 then some ("=<", 2)
    else if b1 == 124 then some ("=|", 2)
    else some ("=", 1)
  | 47 => -- '/'
    if b1 == 92 then some ("/\\", 2)
    else if b1 == 61 then some ("/=", 2)
    else if b1 == 47 then some ("//", 2)
    else some ("/", 1)
  | 92 => -- '\'
    if b1 == 47 then some ("\\/", 2)
    else some ("\\", 1)
  | 91 => -- '['
    if b1 == 93 then some ("[]", 2)
    else some ("[", 1)
  | 93 => -- ']'
    if b1 == 95 then some ("]_", 2)
    else some ("]", 1)
  | 126 => -- '~'
    if b1 == 62 then some ("~>", 2)
    else some ("~", 1)
  | 64 => -- '@'
    if b1 == 64 then some ("@@", 2)
    else some ("@", 1)
  | 43 => -- '+'
    if b1 == 43 then some ("++", 2)
    else some ("+", 1)
  | 42 => -- '*'
    if b1 == 42 then some ("**", 2)
    else some ("*", 1)
  | 94 => -- '^'
    if b1 == 94 then some ("^^", 2)
    else if b1 == 43 then some ("^+", 2)
    else if b1 == 42 then some ("^*", 2)
    else if b1 == 35 then some ("^#", 2)
    else some ("^", 1)
  | 37 => -- '%'
    if b1 == 37 then some ("%%", 2)
    else some ("%", 1)
  | 35 => -- '#'
    if b1 == 35 then some ("##", 2)
    else some ("#", 1)
  | 38 => -- '&'
    if b1 == 38 then some ("&&", 2)
    else some ("&", 1)
  | 36 => -- '$'
    if b1 == 36 then some ("$$", 2)
    else some ("$", 1)
  | 63 => -- '?'
    if b1 == 63 then some ("??", 2)
    else some ("?", 1)
  | 33 => -- '!'
    if b1 == 33 then some ("!!", 2)
    else some ("!", 1)
  | 41 => some (")", 1)
  | 123 => some ("{", 1)
  | 125 => some ("}", 1)
  | 44 => some (",", 1)
  | 39 => some ("'", 1)
  | _ => none

/-- Match a based number literal (`\b0101`, `\o77`, `\hFF`, case-insensitive base). -/
def matchBasedNumber (bs : ByteArray) (i : Nat) : Nat :=
  if getByte bs i != 92 then 0
  else
    let b1 := getByte bs (i + 1)
    let pred? : Option (UInt8 → Bool) :=
      if b1 == 98 || b1 == 66 then some isBinDigit
      else if b1 == 111 || b1 == 79 then some isOctDigit
      else if b1 == 104 || b1 == 72 then some isHexDigit
      else none
    match pred? with
    | none => 0
    | some pred =>
      Id.run do
        let mut j := i + 2
        while j < bs.size && pred (getByte bs j) do
          j := j + 1
        return if j > i + 2 then j - i else 0

/-- Match a structured proof step token (`<1>a.`, `<2>1`, `<*>`, `<+>.`, `<1>-`). -/
def matchStepToken (bs : ByteArray) (i : Nat) : Nat :=
  if getByte bs i != 60 then 0
  else
    let b1 := getByte bs (i + 1)
    let isImplicit := b1 == 43 || b1 == 42 -- '+' or '*'
    let levelEnd :=
      if isImplicit then i + 2
      else
        Id.run do
          let mut j := i + 1
          while j < bs.size && isDigit (getByte bs j) do
            j := j + 1
          return j
    if levelEnd == i + 1 || getByte bs levelEnd != 62 then 0 -- must have '>'
    else
      Id.run do
        let mut j := levelEnd + 1
        while j < bs.size && isIdentChar (getByte bs j) do
          j := j + 1
        if j == levelEnd + 1 then
          let next := getByte bs j
          if next == 42 || next == 45 then -- '*' or '-'
            j := j + 1
        while j < bs.size && getByte bs j == 46 do -- '.'
          j := j + 1
        return j - i

/-- Find the byte offset, 1-based line, and 0-based visual column of the first `----... MODULE` header. -/
def findModuleHeader (bs : ByteArray) : Option (Nat × Nat × Nat) :=
  Id.run do
    let n := bs.size
    let mut i : Nat := 0
    let mut line : Nat := 1
    let mut col0 : Nat := 0
    while i < n do
      let b := getByte bs i
      if b == 45 then -- '-'
        let start := i
        let startCol := col0
        let mut dashes := 0
        while i < n && getByte bs i == 45 do
          dashes := dashes + 1
          i := i + 1
          col0 := col0 + 1
        if dashes >= 4 then
          let mut k := i
          while k < n && (getByte bs k == 32 || getByte bs k == 9) do
            k := k + 1
          if startsWithAscii bs k "MODULE" then
            return some (start, line, startCol)
      else if b == 10 then
        line := line + 1
        col0 := 0
        i := i + 1
      else if b == 13 then
        if getByte bs (i + 1) == 10 then
          i := i + 1
        else
          line := line + 1
          col0 := 0
          i := i + 1
      else
        col0 := advanceCol0 col0 b
        i := i + 1
    return none

/-- Compute end-of-file `(line, column)` for error reporting when header is missing. -/
def endOfFilePos (bs : ByteArray) : Pos :=
  Id.run do
    let n := bs.size
    let mut i : Nat := 0
    let mut line : Nat := 1
    let mut col0 : Nat := 0
    while i < n do
      let b := getByte bs i
      if b == 10 then
        line := line + 1
        col0 := 0
      else if b == 13 then
        if getByte bs (i + 1) != 10 then
          line := line + 1
          col0 := 0
      else
        col0 := advanceCol0 col0 b
      i := i + 1
    return { line := line, column := col0 + 1, offset := n }

/-- Extract an embedded `---- CONFIG ... ---- ... ====` monolith section if present. -/
def extractEmbeddedConfig (source : String) : Option String :=
  let lines := source.splitOn "\n"
  let isConfigStart (rawLine : String) : Bool :=
    let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
    let bs := line.toUTF8
    let n := bs.size
    Id.run do
      let mut i := 0
      while i < n && getByte bs i == 45 do
        i := i + 1
      if i < 4 then return false
      while i < n && (getByte bs i == 32 || getByte bs i == 9 || getByte bs i == 11 || getByte bs i == 12) do
        i := i + 1
      if !startsWithAscii bs i "CONFIG" then return false
      let afterKw := i + 6
      if afterKw >= n then return false
      let sp := getByte bs afterKw
      if sp != 32 && sp != 9 && sp != 11 && sp != 12 then return false
      return true
  let isConfigEnd (rawLine : String) : Bool :=
    let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
    let bs := line.toUTF8
    bs.size >= 4 && getByte bs 0 == 61 && getByte bs 1 == 61 && getByte bs 2 == 61 && getByte bs 3 == 61
  Id.run do
    let mut capturing := false
    let mut acc : Array String := #[]
    for rawLine in lines do
      if !capturing then
        if isConfigStart rawLine then
          capturing := true
      else
        if isConfigEnd rawLine then
          return some ("\n".intercalate acc.toList)
        let clean := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
        acc := acc.push clean
    if capturing then
      return some ("\n".intercalate acc.toList)
    return none

/-- Core byte-array tokenization loop starting at `(startIdx, startLine, startCol0)`. -/
def tokenizeFrom (bs : ByteArray) (startIdx startLine startCol0 : Nat) (stopAtOuterModuleEnd : Bool) :
    Except ParseError (Array Token) := do
  let n := bs.size
  let mut i := startIdx
  let mut line := startLine
  let mut col0 := startCol0
  let mut moduleDepth : Nat := 0
  let mut tokens : Array Token := #[]

  let mkErr (msg : String) (l c0 off : Nat) : ParseError :=
    let p : Pos := { line := l, column := c0 + 1, offset := off }
    { message := msg, span := { start := p, stop := p } }

  while i < n do
    let b := getByte bs i

    -- Whitespace
    if b == 32 || b == 9 || b == 10 || b == 13 then
      if b == 10 then
        line := line + 1
        col0 := 0
      else if b == 13 then
        if getByte bs (i + 1) != 10 then
          line := line + 1
          col0 := 0
      else
        col0 := advanceCol0 col0 b
      i := i + 1
      continue

    -- Line comment: \* ...
    if b == 92 && getByte bs (i + 1) == 42 then
      i := i + 2
      col0 := col0 + 2
      while i < n do
        let c := getByte bs i
        if c == 10 || c == 13 then break
        col0 := advanceCol0 col0 c
        i := i + 1
      continue

    -- Nested block comment: (* ... *)
    if b == 40 && getByte bs (i + 1) == 42 then
      let startL := line
      let startC0 := col0
      let startOff := i
      let mut depth : Nat := 1
      i := i + 2
      col0 := col0 + 2
      while depth > 0 do
        if i >= n then
          throw (mkErr "Unterminated comment" startL startC0 startOff)
        let c0 := getByte bs i
        let c1 := getByte bs (i + 1)
        if c0 == 40 && c1 == 42 then
          depth := depth + 1
          i := i + 2
          col0 := col0 + 2
        else if c0 == 42 && c1 == 41 then
          depth := depth - 1
          i := i + 2
          col0 := col0 + 2
        else if c0 == 10 then
          line := line + 1
          col0 := 0
          i := i + 1
        else if c0 == 13 then
          if c1 != 10 then
            line := line + 1
            col0 := 0
          i := i + 1
        else
          col0 := advanceCol0 col0 c0
          i := i + 1
      continue

    -- Separator `----` (and optional `MODULE` header)
    if b == 45 && getByte bs (i + 1) == 45 && getByte bs (i + 2) == 45 && getByte bs (i + 3) == 45 then
      let tokCol := col0 + 1
      let tokOff := i
      let mut len : Nat := 0
      while i < n && getByte bs i == 45 do
        i := i + 1
        len := len + 1
        col0 := col0 + 1
      tokens := tokens.push {
        kind := .separator
        text := "----"
        line := line
        column := tokCol
        endColumn := tokCol + len - 1
        offset := tokOff
        endOffset := i
      }
      -- Check if followed by spaces/tabs and `MODULE`
      let mut k := i
      let mut kCol0 := col0
      while k < n && (getByte bs k == 32 || getByte bs k == 9) do
        kCol0 := advanceCol0 kCol0 (getByte bs k)
        k := k + 1
      if startsWithAscii bs k "MODULE" then
        moduleDepth := moduleDepth + 1
        i := k + 6
        col0 := kCol0 + 6
        tokens := tokens.push {
          kind := .keyword
          text := "MODULE"
          line := line
          column := kCol0 + 1
          endColumn := kCol0 + 6
          offset := k
          endOffset := i
        }
      continue

    -- ModuleEnd `====`
    if b == 61 && getByte bs (i + 1) == 61 && getByte bs (i + 2) == 61 && getByte bs (i + 3) == 61 then
      let tokCol := col0 + 1
      let tokOff := i
      let mut len : Nat := 0
      while i < n && getByte bs i == 61 do
        i := i + 1
        len := len + 1
        col0 := col0 + 1
      tokens := tokens.push {
        kind := .moduleEnd
        text := "===="
        line := line
        column := tokCol
        endColumn := tokCol + len - 1
        offset := tokOff
        endOffset := i
      }
      if moduleDepth > 0 then
        moduleDepth := moduleDepth - 1
      if stopAtOuterModuleEnd && moduleDepth == 0 then
        break
      continue

    -- String literal "..."
    if b == 34 then
      let tokLine := line
      let tokCol := col0 + 1
      let tokOff := i
      i := i + 1
      col0 := col0 + 1
      let mut buf : ByteArray := ByteArray.empty
      let mut closed := false
      while i < n do
        let c := getByte bs i
        if c == 34 then
          i := i + 1
          col0 := col0 + 1
          closed := true
          break
        if c == 10 || c == 13 then
          throw (mkErr "Unterminated string" line col0 i)
        if c == 92 then
          if i + 1 >= n then
            throw (mkErr "Invalid escape in string" line col0 i)
          let esc := getByte bs (i + 1)
          let rep : Option UInt8 :=
            match esc.toNat with
            | 110 => some 10 -- \n
            | 116 => some 9  -- \t
            | 114 => some 13 -- \r
            | 102 => some 12 -- \f
            | 92  => some 92 -- \\
            | 34  => some 34 -- \"
            | _   => none
          match rep with
          | none => throw (mkErr "Invalid escape in string" line col0 i)
          | some r =>
            buf := buf.push r
            i := i + 2
            col0 := col0 + 2
        else
          buf := buf.push c
          col0 := advanceCol0 col0 c
          i := i + 1
      if !closed then
        throw (mkErr "Unterminated string" line col0 i)
      tokens := tokens.push {
        kind := .str
        text := String.fromUTF8! buf
        line := tokLine
        column := tokCol
        endColumn := col0
        offset := tokOff
        endOffset := i
      }
      continue

    -- Based number literals: \b, \o, \h
    let basedLen := matchBasedNumber bs i
    if basedLen > 0 then
      let tokCol := col0 + 1
      let tokOff := i
      let text := sliceStr bs i (i + basedLen)
      i := i + basedLen
      col0 := col0 + basedLen
      tokens := tokens.push {
        kind := .number
        text := text
        line := line
        column := tokCol
        endColumn := col0
        offset := tokOff
        endOffset := i
      }
      continue

    -- Identifiers, numbers, keywords, WF_/SF_, `_`
    if isIdentChar b then
      let tokCol := col0 + 1
      let tokOff := i
      let mut wordEnd := i
      let mut hasLetter := false
      let mut digitsEnd := i
      let mut allDigitsSoFar := true
      while wordEnd < n && isIdentChar (getByte bs wordEnd) do
        let c := getByte bs wordEnd
        if isAsciiLetter c then
          hasLetter := true
          allDigitsSoFar := false
        else if !isDigit c then
          allDigitsSoFar := false
        else if allDigitsSoFar then
          digitsEnd := wordEnd + 1
        wordEnd := wordEnd + 1
      if digitsEnd == wordEnd then
        -- Pure integer numeral
        let len := wordEnd - i
        let text := sliceStr bs i wordEnd
        i := wordEnd
        col0 := col0 + len
        tokens := tokens.push {
          kind := .number
          text := text
          line := line
          column := tokCol
          endColumn := col0
          offset := tokOff
          endOffset := i
        }
        continue
      if !hasLetter then
        -- Either starts with `_` (emit single `_` operator) or digits followed by `_`
        if b == 95 then
          i := i + 1
          col0 := col0 + 1
          tokens := tokens.push {
            kind := .op
            text := "_"
            line := line
            column := tokCol
            endColumn := col0
            offset := tokOff
            endOffset := i
          }
        else
          let len := digitsEnd - i
          let text := sliceStr bs i digitsEnd
          i := digitsEnd
          col0 := col0 + len
          tokens := tokens.push {
            kind := .number
            text := text
            line := line
            column := tokCol
            endColumn := col0
            offset := tokOff
            endOffset := i
          }
        continue
      -- Check WF_ / SF_ prefix (always 3 bytes!)
      if wordEnd - i >= 3 && (b == 87 || b == 83) && getByte bs (i + 1) == 70 && getByte bs (i + 2) == 95 then
        let kw := if b == 87 then "WF_" else "SF_"
        i := i + 3
        col0 := col0 + 3
        tokens := tokens.push {
          kind := .keyword
          text := kw
          line := line
          column := tokCol
          endColumn := col0
          offset := tokOff
          endOffset := i
        }
        continue
      let len := wordEnd - i
      let word := sliceStr bs i wordEnd
      i := wordEnd
      col0 := col0 + len
      tokens := tokens.push {
        kind := if isKeyword word then .keyword else .ident
        text := word
        line := line
        column := tokCol
        endColumn := col0
        offset := tokOff
        endOffset := i
      }
      continue

    -- Proof step tokens: `<1>a.`, `<*>`, `<+>.`
    if b == 60 then
      let stepLen := matchStepToken bs i
      if stepLen > 0 then
        let tokCol := col0 + 1
        let tokOff := i
        let text := sliceStr bs i (i + stepLen)
        i := i + stepLen
        col0 := col0 + stepLen
        tokens := tokens.push {
          kind := .step
          text := text
          line := line
          column := tokCol
          endColumn := col0
          offset := tokOff
          endOffset := i
        }
        continue

    -- Backslash operators: `\in`, `\cup`, `\A`, `\E`, ...
    if b == 92 && isAsciiLetter (getByte bs (i + 1)) then
      let tokCol := col0 + 1
      let tokOff := i
      let mut wEnd := i + 1
      while wEnd < n && isAsciiLetter (getByte bs wEnd) do
        wEnd := wEnd + 1
      let fullWord := sliceStr bs (i + 1) wEnd
      let mut matchLen : Nat := 0
      let mut canon : String := "\\"
      let mut k := wEnd - (i + 1)
      while k > 0 do
        let candidate := if k == wEnd - (i + 1) then fullWord else sliceStr bs (i + 1) (i + 1 + k)
        match lookupBackslashOp candidate with
        | some opText =>
          matchLen := k + 1
          canon := opText
          break
        | none =>
          k := k - 1
      if matchLen == 0 then
        -- Fallback to single `\` (set difference)
        i := i + 1
        col0 := col0 + 1
        tokens := tokens.push {
          kind := .op
          text := "\\"
          line := line
          column := tokCol
          endColumn := col0
          offset := tokOff
          endOffset := i
        }
      else
        let raw := sliceStr bs i (i + matchLen)
        let spelling := if raw == canon then "" else raw
        i := i + matchLen
        col0 := col0 + matchLen
        tokens := tokens.push {
          kind := .op
          text := canon
          spelling := spelling
          line := line
          column := tokCol
          endColumn := col0
          offset := tokOff
          endOffset := i
        }
      continue

    -- Unicode identifiers & operators (non-ASCII UTF-8)
    if b >= 0x80 then
      let tokCol := col0 + 1
      let tokOff := i
      let (cp, byteLen) := decodeUtf8 bs i
      if isUnicodeIdent cp then
        let identStr := sliceStr bs i (i + byteLen)
        i := i + byteLen
        col0 := col0 + 1
        tokens := tokens.push {
          kind := .ident
          text := identStr
          line := line
          column := tokCol
          endColumn := col0
          offset := tokOff
          endOffset := i
        }
        continue
      -- Special 2-char Unicode operator `⟩_` -> `>>_`
      if cp == 0x27E9 && getByte bs (i + byteLen) == 95 then
        let raw := sliceStr bs i (i + byteLen + 1)
        i := i + byteLen + 1
        col0 := col0 + 2
        tokens := tokens.push {
          kind := .op
          text := ">>_"
          spelling := raw
          line := line
          column := tokCol
          endColumn := col0
          offset := tokOff
          endOffset := i
        }
        continue
      match lookupUnicodeOp cp with
      | some canon =>
        let raw := sliceStr bs i (i + byteLen)
        i := i + byteLen
        col0 := col0 + 1
        tokens := tokens.push {
          kind := .op
          text := canon
          spelling := raw
          line := line
          column := tokCol
          endColumn := col0
          offset := tokOff
          endOffset := i
        }
        continue
      | none =>
        let ch := sliceStr bs i (i + byteLen)
        throw (mkErr s!"Unexpected character \"{ch}\"" line col0 i)

    -- ASCII symbol operators
    match matchSymbolOp bs i with
    | some (raw, len) =>
      let tokCol := col0 + 1
      let tokOff := i
      let canon := canonicalSymbol raw
      let spelling := if raw == canon then "" else raw
      i := i + len
      col0 := col0 + len
      tokens := tokens.push {
        kind := .op
        text := canon
        spelling := spelling
        line := line
        column := tokCol
        endColumn := col0
        offset := tokOff
        endOffset := i
      }
      continue
    | none =>
      let ch := sliceStr bs i (i + 1)
      throw (mkErr s!"Unexpected character \"{ch}\"" line col0 i)

  tokens := tokens.push {
    kind := .eof
    text := ""
    line := line
    column := col0 + 1
    endColumn := col0 + 1
    offset := i
    endOffset := i
  }
  return tokens

/-- Tokenize a complete TLA+ module source file (skipping commentary before `---- MODULE`). -/
def tokenizeModule (source : String) : Except ParseError (Array Token × Option String) := do
  let bs := source.toUTF8
  match findModuleHeader bs with
  | none =>
    let eof := endOfFilePos bs
    throw {
      message := "Expected a module header such as ---- MODULE Name ----"
      span := { start := eof, stop := eof }
    }
  | some (startIdx, startLine, startCol0) =>
    let toks ← tokenizeFrom bs startIdx startLine startCol0 true
    let embeddedCfg := extractEmbeddedConfig source
    return (toks, embeddedCfg)

/-- Tokenize a standalone TLA+ expression or snippet (no `---- MODULE` required). -/
def tokenizeExpr (source : String) : Except ParseError (Array Token) :=
  tokenizeFrom source.toUTF8 0 1 0 false

end Lexer

end Tla.Syntax
