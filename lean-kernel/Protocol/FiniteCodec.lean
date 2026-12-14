import QleisliKernel.WorkLimit
import QleisliKernel.Finite
import QleisliKernel.RInfScalar
import Lean.Data.Json.Parser

/-! Unproved transport adapter for the existing experimental profiles.
Inputs remain untrusted until checked by the independently specified pure kernel.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.Protocol.FiniteCodec
open Lean QleisliKernel.Semantics.Exact QleisliKernel.Semantics.Finite
open QleisliKernel.Finite (WorkM guard lift readOption exactWork arithmetic)

inductive Frame where
  | object (keys : List String) (key : Bool) | array
  deriving Repr
inductive Mode where
  | outside | quote | escape | keyQuote | keyEscape | bare
  deriving BEq, Repr
/-- Only object keys and bare tokens are retained while scanning; value strings
are validated by the final `Json.parse`, so no input-sized literal is built. -/
structure Scan where
  mode : Mode := .outside
  literal : List Char := []
  width : Nat := 0
  stack : List Frame := []
  depth : Nat := 0
  count : Nat := 0
  values : Nat := 0
  depthLimit : Nat := 64
  deriving Repr

/-- Every accepted QIRF/request object has fixed short field names. -/
def maxKeyChars : Nat := 4096

/-- Each fully populated sparse entry uses eight more JSON values. Allow
that overhead for one maximum-size matrix inside the bounded document. -/
private def maxJsonValues : Nat := 1000000 + 8 * Exact.maxDimension^2

private def bare (literal : List Char) : Except String Unit := do
  let text := String.ofList literal.reverse
  if text == "true" || text == "false" || text == "null" then return
  if text.isEmpty || !text.toList.all Char.isDigit || text.length > 20 then
    throw "expected bounded unsigned integer"
  if text.length > 1 && text.startsWith "0" then throw "noncanonical integer"
  let some number := text.toNat? | throw "invalid integer"
  if number > 18446744073709551615 then throw "integer exceeds u64"

private def keyToken (scan : Scan) : Except String Scan := do
  let value ← Json.parse (String.ofList scan.literal.reverse)
  let text ← value.getStr?
  match scan.stack with
  | .object keys true :: rest =>
    if keys.contains text then throw "duplicate JSON field"
    if keys.length ≥ 64 then throw "too many object fields"
    return {scan with mode := .outside,literal := [],width := 0,stack := .object (text::keys) false :: rest}
  | _ => throw "unexpected JSON key state"

private def keyChar (scan : Scan) (char : Char) : Except String Scan :=
  if scan.width ≥ maxKeyChars then throw "JSON key exceeds limit"
  else pure {scan with literal := char :: scan.literal,width := scan.width+1}

private def punctuation (scan : Scan) (char : Char) : Except String Scan := do
  if char == '{' || char == '[' then
    if scan.depth ≥ scan.depthLimit then throw "JSON depth exceeds limit"
    let frame := if char == '{' then Frame.object [] true else .array
    if scan.values ≥ maxJsonValues then throw "too many JSON values"
    return {scan with stack := frame :: scan.stack,depth := scan.depth+1,values := scan.values+1}
  if char == '}' || char == ']' then
    let _ :: rest := scan.stack | throw "unmatched JSON close"
    return {scan with stack := rest,depth := scan.depth-1}
  if char == ',' then
    match scan.stack with
    | .object keys _ :: rest => return {scan with stack := .object keys true :: rest}
    | _ => return scan
  return scan

private def outside (scan : Scan) (char : Char) : Except String Scan := do
  if char == ' ' || char == '\n' || char == '\r' || char == '\t' then return scan
  if char == '{' || char == '}' || char == '[' || char == ']' || char == ',' || char == ':' then
    punctuation scan char
  else
    let key := match scan.stack with | .object _ true :: _ => true | _ => false
    if !key && (scan.values ≥ maxJsonValues || scan.depth > scan.depthLimit) then
      throw "JSON value/depth limit"
    let scan := {scan with values := scan.values + if key then 0 else 1}
    if char == '"' then
      return if key then {scan with mode := .keyQuote,literal := ['"'],width := 1}
        else {scan with mode := .quote}
    else return {scan with mode := .bare,literal := [char],width := 1}

private def scanChar (scan : Scan) (char : Char) : Except String Scan := do
  if scan.count ≥ 16777216 then throw "JSON exceeds 16 MiB"
  let scan := {scan with count := scan.count+1}
  match scan.mode with
  | .outside => outside scan char
  | .escape => return {scan with mode := .quote}
  | .quote =>
    if char == '\\' then return {scan with mode := .escape}
    if char == '"' then return {scan with mode := .outside} else return scan
  | .keyEscape => keyChar {scan with mode := .keyQuote} char
  | .keyQuote =>
    if char == '\\' then keyChar {scan with mode := .keyEscape} char
    else if char == '"' then do keyToken (← keyChar scan char)
    else keyChar scan char
  | .bare =>
    if char == ',' || char == ':' || char == '}' || char == ']' ||
        char == ' ' || char == '\n' || char == '\r' || char == '\t' then
      bare scan.literal
      outside {scan with mode := .outside,literal := [],width := 0} char
    else if scan.width ≥ 20 then throw "expected bounded unsigned integer"
    else return {scan with literal := char :: scan.literal,width := scan.width+1}

/-- Duplicate fields are rejected before Lean.Json's map insertion can erase them.
Numeric spelling, byte/depth bounds and full JSON framing are checked afresh.
The scan folds over the string directly instead of materializing `List Char`. -/
def parseWithDepth (text : String) (depthLimit : Nat) : Except String Json := do
  if text.utf8ByteSize > 16777216 then throw "JSON exceeds 16 MiB"
  let scan ← text.foldl (fun state char => state >>= (scanChar · char)) (pure {depthLimit})
  if scan.mode == .bare then bare scan.literal
  else if scan.mode != .outside then throw "unterminated JSON string"
  if !scan.stack.isEmpty then throw "unclosed JSON container"
  Json.parse text

def parse (text : String) : Except String Json := parseWithDepth text 64

private def fields (value : Json) (names : List String) : Except String Unit := do
  let object ← value.getObj?
  let actual := object.toList.map (·.1)
  if actual.length != names.length || !actual.all names.contains then throw "unexpected/missing JSON fields"

private def array (value : Json) : Except String (List Json) := return (← value.getArr?).toList
private def field (value : Json) (name : String) : Except String Json := value.getObjVal? name
private def nat (value : Json) : Except String Nat := value.getNat?

private def adapter {α : Type} (result : Except String α) : WorkM α :=
  lift (result.mapError fun _ => .invalid)

/-- Entry numerators are needed at most 255 bits for the exact basis change of
two signed i128 dyadics whose denominators differ by at most 126 bits. -/
private def readNumerator (text : String) : WorkM Int := do
  guard (text.utf8ByteSize ≤ 78) .limit
  let digits := if text.startsWith "-" then (text.drop 1).toString else text
  guard (!digits.isEmpty && digits.toList.all Char.isDigit && !digits.startsWith "0")
  let value ← lift (readOption text.toInt?)
  guard (value.natAbs < 2^255) .limit
  return value

private def readTerm (value : Json) :
    WorkM (Nat × RInfScalar.Term) := do
  let values ← adapter value.getArr?
  guard (values.size == 4)
  let [phaseNumerator, phaseExponent, coefficient, denominator] := values.toList | throw .invalid
  let num ← adapter phaseNumerator.getStr?
  let exp ← adapter phaseExponent.getNat?
  let phase : RInfScalar.Phase ← match num, exp with
    | "0", 0 => pure ⟨0,0⟩
    | "1", 3 => pure ⟨1,3⟩
    | "1", 2 => pure ⟨1,2⟩
    | "3", 3 => pure ⟨3,3⟩
    | _, _ => throw .invalid
  let numerator ← readNumerator (← adapter coefficient.getStr?)
  let exponent ← adapter denominator.getNat?
  guard (exponent ≤ Exact.maxExponent) .limit
  guard (exponent == 0 || numerator % 2 != 0)
  return (RInfScalar.legacyPhases.toList.idxOf phase, ⟨phase,⟨numerator,exponent⟩⟩)

private def readScalar (value : Json) : WorkM Scalar := do
  let values ← adapter value.getArr?
  guard (values.size ≤ 4)
  let indexed ← values.toList.mapM readTerm
  let keys := indexed.map Prod.fst
  guard ((keys.zipWith (fun a b => decide (a < b)) keys.tail).all id)
  let terms := indexed.map Prod.snd
  let coefficient := RInfScalar.legacyBasisCoefficient terms
  -- This reference inverse accepts wider sparse inputs than checkedToLegacy's
  -- word wire and still checks every resulting executable coordinate.
  let mapped ← lift ((RInfScalar.legacyInverseReference
    (coefficient 0) (coefficient 1) (coefficient 2) (coefficient 3)).mapError fun _ => .limit)
  let coordinate (entry : RInfScalar.Coefficient) : Coefficient :=
    ⟨entry.numerator,entry.exponent⟩
  let scalar : Scalar := ⟨coordinate mapped.a,coordinate mapped.b,coordinate mapped.c,coordinate mapped.d⟩
  guard (Exact.Scalar.valid scalar) .limit
  return scalar

/-- Read sparse cyclotomic terms under the caller-selected work ceiling.
The matrix must fit the current finite R3 coefficient profile. -/
def readMatrixValue (value : Json) (limit : Nat := QleisliKernel.exactWorkLimit) : WorkM Matrix := do
  guard ((← get) ≤ limit) .limit
  adapter (fields value ["format","version","domain","rows","cols","entries"])
  guard ((← adapter ((← adapter (field value "format")).getStr?)) == "qleisli.finite-matrix" &&
    (← adapter ((← adapter (field value "version")).getNat?)) == 2 &&
    (← adapter ((← adapter (field value "domain")).getStr?)) == "rinfty-dyadic")
  let rows ← adapter ((← adapter (field value "rows")).getNat?)
  let cols ← adapter ((← adapter (field value "cols")).getNat?)
  guard (Exact.matrixValid rows cols) .limit
  let entries ← adapter ((← adapter (field value "entries")).getArr?)
  guard (entries.size == rows * cols)
  exactWork (Exact.charge (4 * entries.size))
  let decoded ← entries.toList.mapM readScalar
  lift (arithmetic (Exact.Matrix.make rows cols decoded))

def readMatrix (text : String) : WorkM Matrix := do
  guard ((← get) ≤ QleisliKernel.exactWorkLimit) .limit
  readMatrixValue (← adapter (parse text))

/-- Private experimental prefix bridge; legacy type trees retain all atoms. -/
def basis (value : Json) : Except String Basis := do
  (← array value).mapM fun atom => do
    let text ← atom.getStr?
    if text == "unit" then return .unit
    if text == "bit" then return .bit
    if text == "pair" then return .pair
    if text.startsWith "bits:" then
      if text.length > 15 then throw "invalid bits atom"
      let some width := (text.drop 5).toString.toNat? | throw "invalid bits atom"
      if width > 4294967295 || text != "bits:" ++ toString width then
        throw "invalid bits atom"
      return .bits width
    if !text.startsWith "tuple:" || text.length > 16 then throw "invalid basis atom"
    let some arity := (text.drop 6).toString.toNat? | throw "invalid basis atom"
    if arity > 4294967295 || text != "tuple:" ++ toString arity then throw "invalid basis atom"
    return .tuple arity

private def nats (value : Json) : Except String (List Nat) := do (← array value).mapM nat

def circuit (value : Json) : Except String Circuit := do
  fields value ["basis","steps"]
  let steps ← (← array (← field value "steps")).mapM fun step => do
    fields step ["controls","action"]
    let controls ← (← array (← field step "controls")).mapM fun control => do
      fields control ["index","when_one"]
      return Control.mk (← nat (← field control "index")) (← (← field control "when_one").getBool?)
    let action ← field step "action"
    let tag ← (← field action "tag").getStr?
    let action ← if tag == "hadamard" then do
        fields action ["tag","target"]
        pure (Action.hadamard (← nat (← field action "target")))
      else if tag == "monomial" then do
        fields action ["tag","indices","permutation","phases"]
        pure (Action.monomial (← nats (← field action "indices"))
          (← nats (← field action "permutation")) (← nats (← field action "phases")))
      else if tag == "contract" then do
        fields action ["tag","indices","evidence","adjoint"]
        pure (Action.contract (← nats (← field action "indices"))
          (← nat (← field action "evidence")) (← (← field action "adjoint").getBool?))
      else throw "unknown finite action"
    pure ⟨controls,action⟩
  return ⟨← basis (← field value "basis"),steps⟩

def readEncoding (value : Json) : QleisliKernel.Finite.WorkM Encoding := do
  adapter (fields value ["logical","physical","map"])
  let logical ← adapter (basis (← adapter (field value "logical")))
  let physical ← adapter (basis (← adapter (field value "physical")))
  let map ← readMatrixValue (← adapter (field value "map"))
  pure ⟨logical,physical,map⟩

def readContract (value : Json) : QleisliKernel.Finite.WorkM Contract := do
  adapter (fields value ["input","output","logical"])
  let input ← readEncoding (← adapter (field value "input"))
  let output ← readEncoding (← adapter (field value "output"))
  let logical ← readMatrixValue (← adapter (field value "logical"))
  pure ⟨input,output,logical⟩

/-- Experimental complete finite-component data. This is deliberately not a
QIRF decoder, a source-binding receipt or a public production protocol. -/
def readArtifact (text : String) : QleisliKernel.Finite.WorkM QleisliKernel.Semantics.Finite.Artifact := do
  let value ← adapter (parse text)
  adapter (fields value ["format","version","root","evidence"])
  let profile ← adapter (do
    return (← (← field value "format").getStr?) == "qleisli.finite-component" &&
    (← nat (← field value "version")) == 1)
  QleisliKernel.Finite.guard profile
  let entries ← adapter (array (← adapter (field value "evidence")))
  QleisliKernel.Finite.guard (entries.length ≤ 65536) .limit
  let evidence ← entries.mapM fun entry => do
    adapter (fields entry ["circuit","claim"])
    let body ← adapter (circuit (← adapter (field entry "circuit")))
    let claim ← readContract (← adapter (field entry "claim"))
    pure (Evidence.mk body claim)
  let root ← adapter (nat (← adapter (field value "root")))
  pure ⟨evidence,root⟩

def readRequirement (text : String) : QleisliKernel.Finite.WorkM Contract := do
  readContract (← adapter (parse text))

end QleisliKernel.Protocol.FiniteCodec
