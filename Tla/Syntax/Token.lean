/-
  Tla/Syntax/Token.lean
  Token definitions, keyword/operator tables, and numeral parsing for TLA+.
  Pure, computable, `autoImplicit = false`.
-/
import Tla.Syntax.Ast

namespace Tla.Syntax

/-- Token category emitted by the TLA+ lexer. -/
inductive TokenKind where
  | ident
  | number
  | decimal
  | str
  | op
  | keyword
  | step
  | separator
  | moduleEnd
  | eof
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A single TLA+ lexical token with 1-based visual column tracking (tab width 8). -/
structure Token where
  kind      : TokenKind
  text      : String
  spelling  : String := ""
  line      : Nat := 1
  column    : Nat := 1
  endColumn : Nat := 1
  offset    : Nat := 0
  endOffset : Nat := 0
  deriving Repr, BEq, Inhabited

namespace Token

@[inline] def span (t : Token) : Span :=
  { start := { line := t.line, column := t.column, offset := t.offset }
    stop  := { line := t.line, column := t.endColumn, offset := t.endOffset } }

@[inline] def isAt (t : Token) (s : String) : Bool :=
  t.kind != .str && t.kind != .eof && t.text == s

/-- True if token can begin a layout-sensitive bulleted `/\` or `\/` list. -/
@[inline] def isBullet (t : Token) : Bool :=
  t.kind == .op &&
  (t.text == "/\\" || t.text == "\\/") &&
  t.spelling != "\\land" &&
  t.spelling != "\\lor"

/-- Effective spelling (original source form if aliased, else canonical text). -/
@[inline] def effectiveSpelling (t : Token) : String :=
  if t.spelling.isEmpty then t.text else t.spelling

end Token

/-- Reserved TLA+ keywords (exact SANY keyword set). -/
def isKeyword (s : String) : Bool :=
  match s with
  | "ACTION" | "ACTIONS" | "ASSUME" | "ASSUMPTION" | "AXIOM"
  | "BY" | "CASE" | "CHOOSE" | "CONSTANT" | "CONSTANTS" | "COROLLARY"
  | "DEF" | "DEFINE" | "DEFS" | "DOMAIN"
  | "ELSE" | "ENABLED" | "EXCEPT" | "EXTENDS"
  | "HAVE" | "HIDE" | "IF" | "IN" | "INSTANCE"
  | "LAMBDA" | "LEMMA" | "LET" | "LOCAL"
  | "MODULE" | "NEW" | "OBVIOUS" | "OMITTED" | "ONLY" | "OTHER"
  | "PICK" | "PROOF" | "PROPOSITION" | "PROVE" | "QED"
  | "RECURSIVE" | "STATE" | "SUBSET" | "SUFFICES"
  | "TAKE" | "TEMPORAL" | "TEMPORALS" | "THEN" | "THEOREM"
  | "UNCHANGED" | "UNION" | "USE"
  | "VARIABLE" | "VARIABLES" | "WITH" | "WITNESS" => true
  | _ => false

/-- Backslash operator table: maps name after `\` to canonical operator text. -/
def lookupBackslashOp (word : String) : Option String :=
  match word with
  | "in"         => some "\\in"
  | "notin"      => some "\\notin"
  | "subseteq"   => some "\\subseteq"
  | "subset"     => some "\\subset"
  | "supseteq"   => some "\\supseteq"
  | "supset"     => some "\\supset"
  | "cup"        => some "\\cup"
  | "union"      => some "\\cup"
  | "cap"        => some "\\cap"
  | "intersect"  => some "\\cap"
  | "X"          => some "\\X"
  | "times"      => some "\\X"
  | "o"          => some "\\o"
  | "circ"       => some "\\o"
  | "div"        => some "\\div"
  | "land"       => some "/\\"
  | "lor"        => some "\\/"
  | "lnot"       => some "~"
  | "neg"        => some "~"
  | "equiv"      => some "<=>"
  | "leq"        => some "<="
  | "geq"        => some ">="
  | "A"          => some "\\A"
  | "forall"     => some "\\A"
  | "E"          => some "\\E"
  | "exists"     => some "\\E"
  | "AA"         => some "\\AA"
  | "EE"         => some "\\EE"
  | "cdot"       => some "\\cdot"
  | "sqsubseteq" => some "\\sqsubseteq"
  | "sqsupseteq" => some "\\sqsupseteq"
  | "sqsubset"   => some "\\sqsubset"
  | "sqsupset"   => some "\\sqsupset"
  | "sqcap"      => some "\\sqcap"
  | "sqcup"      => some "\\sqcup"
  | "oplus"      => some "\\oplus"
  | "ominus"     => some "\\ominus"
  | "otimes"     => some "\\otimes"
  | "oslash"     => some "\\oslash"
  | "odot"       => some "\\odot"
  | "uplus"      => some "\\uplus"
  | "prec"       => some "\\prec"
  | "preceq"     => some "\\preceq"
  | "succ"       => some "\\succ"
  | "succeq"     => some "\\succeq"
  | "sim"        => some "\\sim"
  | "simeq"      => some "\\simeq"
  | "approx"     => some "\\approx"
  | "cong"       => some "\\cong"
  | "asymp"      => some "\\asymp"
  | "doteq"      => some "\\doteq"
  | "propto"     => some "\\propto"
  | "wr"         => some "\\wr"
  | "star"       => some "\\star"
  | "bullet"     => some "\\bullet"
  | "bigcirc"    => some "\\bigcirc"
  | "ll"         => some "\\ll"
  | "gg"         => some "\\gg"
  | _            => none

/-- Canonicalize ASCII operator aliases. -/
@[inline] def canonicalSymbol (sym : String) : String :=
  match sym with
  | "/="    => "#"
  | "=<"    => "<="
  | "(+)"   => "\\oplus"
  | "(-)"   => "\\ominus"
  | "(.)"   => "\\odot"
  | "(/)"   => "\\oslash"
  | "(\\X)" => "\\otimes"
  | other   => other

/-- Unicode operator to canonical TLA+ ASCII operator mapping (single codepoint). -/
def lookupUnicodeOp (cp : UInt32) : Option String :=
  match cp.toNat with
  | 0x2203 => some "\\E"           -- ∃
  | 0x2200 => some "\\A"           -- ∀
  | 0x2237 => some "::"            -- ∷
  | 0x225C => some "=="            -- ≜
  | 0x27E8 => some "<<"            -- ⟨
  | 0x27E9 => some ">>"            -- ⟩ (⟩_ handled in lexer)
  | 0x2192 => some "->"            -- →
  | 0x2190 => some "<-"            -- ←
  | 0x21A6 => some "|->"           -- ↦
  | 0x207A => some "^+"            -- ⁺
  | 0x00AC => some "~"             -- ¬
  | 0x25A1 => some "[]"            -- □
  | 0x25C7 => some "<>"            -- ◇
  | 0x2227 => some "/\\"           -- ∧
  | 0x2228 => some "\\/"           -- ∨
  | 0x2208 => some "\\in"          -- ∈
  | 0x2248 => some "\\approx"      -- ≈
  | 0x2254 => some ":="            -- ≔
  | 0x224D => some "\\asymp"       -- ≍
  | 0x25EF => some "\\bigcirc"     -- ◯
  | 0x2A74 => some "::="           -- ⩴
  | 0x25CF => some "\\bullet"      -- ●
  | 0x2229 => some "\\cap"         -- ∩
  | 0x22C5 => some "\\cdot"        -- ⋅
  | 0x2218 => some "\\o"           -- ∘
  | 0x2245 => some "\\cong"        -- ≅
  | 0x222A => some "\\cup"         -- ∪
  | 0x00F7 => some "\\div"         -- ÷
  | 0x2250 => some "\\doteq"       -- ≐
  | 0x2025 => some ".."            -- ‥
  | 0x2026 => some "..."           -- …
  | 0x2261 => some "<=>"           -- ≡
  | 0x203C => some "!!"            -- ‼
  | 0x2265 => some ">="            -- ≥
  | 0x226B => some "\\gg"          -- ≫
  | 0x21D4 => some "<=>"           -- ⇔
  | 0x21D2 => some "=>"            -- ⇒
  | 0x2AE4 => some "=|"            -- ⫤
  | 0x219D => some "~>"            -- ↝
  | 0x2264 => some "<="            -- ≤
  | 0x226A => some "\\ll"          -- ≪
  | 0x22A3 => some "-|"            -- ⊣
  | 0x2260 => some "#"             -- ≠
  | 0x2209 => some "\\notin"       -- ∉
  | 0x2299 => some "\\odot"        -- ⊙
  | 0x2296 => some "\\ominus"      -- ⊖
  | 0x2295 => some "\\oplus"       -- ⊕
  | 0x2298 => some "\\oslash"      -- ⊘
  | 0x2297 => some "\\otimes"      -- ⊗
  | 0x21F8 => some "-+->"          -- ⇸
  | 0x227A => some "\\prec"        -- ≺
  | 0x227C | 0x2AAF => some "\\preceq"      -- ≼ / ⪯
  | 0x221D => some "\\propto"      -- ∝
  | 0x2047 => some "??"            -- ⁇
  | 0x22A8 => some "|="            -- ⊨
  | 0x22A2 => some "|-"            -- ⊢
  | 0x223C => some "\\sim"         -- ∼
  | 0x2243 => some "\\simeq"       -- ≃
  | 0x2293 => some "\\sqcap"       -- ⊓
  | 0x2294 => some "\\sqcup"       -- ⊔
  | 0x228F => some "\\sqsubset"    -- ⊏
  | 0x2291 => some "\\sqsubseteq"  -- ⊑
  | 0x2290 => some "\\sqsupset"    -- ⊐
  | 0x2292 => some "\\sqsupseteq"  -- ⊒
  | 0x22C6 => some "\\star"        -- ⋆
  | 0x2282 => some "\\subset"      -- ⊂
  | 0x2286 => some "\\subseteq"    -- ⊆
  | 0x227B => some "\\succ"        -- ≻
  | 0x227D | 0x2AB0 => some "\\succeq"      -- ≽ / ⪰
  | 0x2283 => some "\\supset"      -- ⊃
  | 0x2287 => some "\\supseteq"    -- ⊇
  | 0x00D7 => some "\\X"           -- ×
  | 0x228E => some "\\uplus"       -- ⊎
  | 0x2016 => some "||"            -- ‖
  | 0x2240 => some "\\wr"          -- ≀
  | _      => none

/-- Unicode identifier codepoints (`ℕ`, `ℤ`, `ℝ`). -/
@[inline] def isUnicodeIdent (cp : UInt32) : Bool :=
  cp == 0x2115 || cp == 0x2124 || cp == 0x211D

/-- Parse a TLA+ numeral literal (decimal, `\b`/`\B` binary, `\o`/`\O` octal, `\h`/`\H` hex). -/
def parseNumeralValue (text : String) : Nat :=
  let bytes := text.toUTF8
  let n := bytes.size
  if n >= 3 && bytes[0]! == 92 then -- '\'
    let baseByte := bytes[1]!
    let base : Nat :=
      if baseByte == 98 || baseByte == 66 then 2       -- b / B
      else if baseByte == 111 || baseByte == 79 then 8 -- o / O
      else if baseByte == 104 || baseByte == 72 then 16 -- h / H
      else 10
    Id.run do
      let mut acc : Nat := 0
      for i in [2:n] do
        let b := bytes[i]!
        let d : Nat :=
          if b >= 48 && b <= 57 then (b - 48).toNat
          else if b >= 97 && b <= 102 then (b - 87).toNat
          else if b >= 65 && b <= 70 then (b - 55).toNat
          else 0
        acc := acc * base + d
      return acc
  else
    Id.run do
      let mut acc : Nat := 0
      for i in [0:n] do
        let b := bytes[i]!
        if b >= 48 && b <= 57 then
          acc := acc * 10 + (b - 48).toNat
      return acc

end Tla.Syntax
