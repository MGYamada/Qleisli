import QleisliKernel.Semantics.SourceSyntax

/-! Bounded lexical data for original finite-type declarations. Comments cannot
provide declarations; words are ASCII and original source bytes remain separate.
This is not a complete source-language checker or source-preservation theorem.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes

private structure Scan where
  byte : Nat := 0
  wordStart : Nat := 0
  line : Bool := false
  block : Nat := 0
  skip : Bool := false
  word : List Char := []
  numeric : Bool := false
  tokens : List LocatedToken := []

private def flush (s : Scan) : Scan :=
  if s.word.isEmpty then s
  else {s with word := [],tokens :=
    ⟨String.ofList s.word.reverse,⟨s.wordStart,s.byte⟩⟩ :: s.tokens}

def asciiLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => s != "_" && asciiLetter c && rest.all (fun c => asciiLetter c || c.isDigit) &&
    !["use","meaning","static","Op","requires","Apply","Adjoint","Controlled",
      "permutation_by","phase_by","checked_op","bind_op","inverse_op","then_op",
      "tensor_op","controlled_op","repeat_op","conjugate_op","pub","enum","struct",
      "classical","basis","isometry","iso","unitary","observe","fn","let","if","match",
      "else","do","pure","with_computed","apply_contract","adjoint","repeat_static",
      "qif","qmatch","qfor","true","false","not","xor","and","Unit","Bit","CBit","Q"].contains s

-- Unicode 17.0.0 Default_Ignorable_Code_Point and General_Category=Cf
-- (see NOTICE), plus non-ASCII white space. Apply before skipping comments.
private def forbidden (n : Nat) : Bool :=
  if n < 0xa0 then (n < 32 && n != 9 && n != 10 && n != 13) || 127 ≤ n
  else
    let between := fun a b : Nat => a ≤ n && n ≤ b
    [0xa0,0xad,0x34f,0x61c,0x6dd,0x70f,0x8e2,0x1680,0x3000,0x3164,0xfeff,
      0xffa0,0x110bd,0x110cd].contains n ||
    between 0x600 0x605 || between 0x890 0x891 || between 0x115f 0x1160 ||
    between 0x17b4 0x17b5 || between 0x180b 0x180f || between 0x2000 0x200f ||
    between 0x2028 0x202f || between 0x205f 0x206f || between 0xfe00 0xfe0f ||
    between 0xfff0 0xfffb || between 0x13430 0x1343f || between 0x1bca0 0x1bca3 ||
    between 0x1d173 0x1d17a || between 0xe0000 0xe0fff

private def characterAt (s : Scan) (pair : Char × Option Char) : Except String Scan := do
  let (c,next) := pair
  let code := c.toNat
  if c == '\r' && next != some '\n' then throw "bare carriage return in source"
  if forbidden code then throw "forbidden source character"
  if s.skip then return {s with skip := false}
  if s.line then return {s with line := c != '\n'}
  if s.block > 0 then
    if c == '/' && next == some '*' then return {s with block := s.block+1,skip := true}
    if c == '*' && next == some '/' then return {s with block := s.block-1,skip := true}
    return s
  if c == '/' && next == some '/' then return {flush s with line := true,skip := true}
  if c == '/' && next == some '*' then return {flush s with block := 1,skip := true}
  if asciiLetter c || c.isDigit then
    let s := if !s.word.isEmpty && s.numeric && asciiLetter c then flush s else s
    return {s with
      word := c :: s.word
      wordStart := if s.word.isEmpty then s.byte else s.wordStart
      numeric := if s.word.isEmpty then c.isDigit else s.numeric}
  let s := flush s
  if [' ','\t','\r','\n'].contains c then return s
  -- Preserve the two original arrow spans in declaration projections.
  -- Validate adjacency before any header reader can erase these locations.
  if c == '>' then
    if let some previous := s.tokens.head? then
      if previous.text == "-" then
        if previous.span.endByte != s.byte then throw "split function arrow"
        return {s with tokens := ⟨">",⟨s.byte,s.byte+1⟩⟩ :: s.tokens}
  -- Predicates must distinguish a single comparator from two marks, in
  -- particular a type's closing angle followed by a separate assignment.
  if let some d := next then
    if (c == ':' && d == ':') || (d == '=' && ['=','!','<','>'].contains c) then
      return {s with tokens := ⟨String.ofList [c,d],⟨s.byte,s.byte+2⟩⟩ :: s.tokens,skip := true}
  if "[]{}(),;:<>+-*=^|!.#".toList.contains c then
    return {s with tokens := ⟨String.singleton c,⟨s.byte,s.byte+1⟩⟩ :: s.tokens}
  throw "unsupported source character"

/-- Count every original scalar, including the second character of a joined
mark/comment opener and multibyte characters inside discarded comments. -/
private def character (s : Scan) (pair : Char × Option Char) : Except String Scan := do
  let result ← characterAt s pair
  return {result with byte := s.byte + (String.singleton pair.1).utf8ByteSize}

def lexLocated (source : String) : Except String (List LocatedToken) := do
  if source.utf8ByteSize > 1048576 then throw "source metadata capacity"
  let chars := source.toList
  let next := chars.drop 1 |>.map some
  let state ← (chars.zip (next ++ [none])).foldlM character {}
  if state.block != 0 then throw "unterminated source comment"
  return (flush state).tokens.reverse

/-- Existing consumers erase locations from this single lexical computation. -/
def lex (source : String) : Except String (List String) :=
  (lexLocated source).map (List.map LocatedToken.text)

/-- Erasure is definitional, not a comparison with a second production lexer. -/
theorem lexLocated_erases (source : String) :
    (lexLocated source).map (List.map LocatedToken.text) = lex source := rfl

end QleisliKernel.SourceTypes
