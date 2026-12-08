import Cli.Finite
import Protocol.VerificationRequest

/-! Bounded IO for the pure context-aware native dispatcher.
Native compilation, IO and host transport remain explicit assumptions.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Cli
open Protocol.ExecutionView

private def readNativeInput (maximum : Nat) (handle : IO.FS.Stream) : IO (Except Gate.Error ByteArray) := do
  let mut bytes := ByteArray.empty
  for _ in [:maximum+2] do
    if bytes.size > maximum then return .error (.native .limit)
    let chunk ← handle.read (min 4096 (maximum + 1 - bytes.size)).toUSize
    if chunk.isEmpty then return .ok bytes
    bytes := bytes ++ chunk
  return .error (.native .limit)

def runNativeContext (mode : Protocol.NativeContext.Mode) (requestedProduct : String) : IO UInt32 := do
  let input ← if requestedProduct == Protocol.productVersion then
      try readNativeInput Packet.maxPacketBytes (← IO.getStdin)
      catch _ => pure (.error .packet)
    else pure (.ok ByteArray.empty)
  let work := mode.workLimit
  let (result,left) := match input with
    | .error error => (.error error,work)
    | .ok bytes => (Protocol.NativeContext.run mode requestedProduct bytes).run work
  let reply := Protocol.NativeContext.reply mode work result left
  IO.println (String.intercalate "\n" reply.lines)
  return if reply.success then 0 else 1

private def runVerificationRequest (replyFor : ByteArray → Protocol.NativeContext.Reply) : IO UInt32 := do
  let input ← try readNativeInput Protocol.VerificationRequest.maxInputBytes (← IO.getStdin)
              catch _ => pure (.error .packet)
  let reply := match input with
    | .ok bytes => replyFor bytes
    | .error error => ⟨false, Protocol.VerificationRequest.resultLines ByteArray.empty
      ["error", Protocol.NativeContext.Mode.errorCode .ordinary error]⟩
  IO.println (String.intercalate "\n" reply.lines)
  return if reply.success then 0 else 1

/-- Read exactly the requested number of bytes or return the prefix before EOF.
The caller bounds the size before reading a body and refuses short frames. -/
private def readStreamBytes (handle : IO.FS.Stream) (size : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  for _ in [:size] do
    if bytes.size == size then return bytes
    let chunk ← handle.read (min 4096 (size - bytes.size)).toUSize
    if chunk.isEmpty then return bytes
    bytes := bytes ++ chunk
  return bytes

private def streamReply (replyFor : ByteArray → Protocol.NativeContext.Reply)
    (bytes : ByteArray) : Bool × ByteArray :=
  let reply := replyFor bytes
  (reply.success, (String.intercalate "\n" reply.lines ++ "\n").toUTF8)

/-- Each framed decision is the very same independent dispatcher invocation
as a single request, with fresh per-packet work and unchanged request digest. -/
private theorem streamReply_exact (replyFor : ByteArray → Protocol.NativeContext.Reply)
    (bytes : ByteArray) :
    streamReply replyFor bytes =
      ((replyFor bytes).success, (String.intercalate "\n" (replyFor bytes).lines ++ "\n").toUTF8) := rfl

private def streamHeader (success : Bool) (size : Nat) : ByteArray :=
  ⟨#[if success then 0 else 1, UInt8.ofNat size, UInt8.ofNat (size / 256),
    UInt8.ofNat (size / 65536), UInt8.ofNat (size / 16777216)]⟩

/-- A stream carries at most 256 complete requests. A clean boundary at EOF
ends the stream. Only complete frames have decision bytes; a transport error
exits with status 2. Replies carry one status byte and a little-endian u32 length. -/
private def runVerificationStream (replyFor : ByteArray → Protocol.NativeContext.Reply) : IO UInt32 := do
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    for _ in [:256] do
      let header ← readStreamBytes input 4
      if header.isEmpty then return 0
      if header.size != 4 then return 2
      let size := Packet.u32 header 0
      if size == 0 || size > Protocol.VerificationRequest.maxInputBytes then return 2
      let bytes ← readStreamBytes input size
      if bytes.size != size then return 2
      let (success, reply) := streamReply replyFor bytes
      if reply.size >= 4294967296 then return 2
      output.write (streamHeader success reply.size)
      output.write reply
      output.flush
    let trailing ← input.read 1
    return if trailing.isEmpty then 0 else 2
  catch _ =>
    return 2

/-- Dispatch the command line for a pure verification-request dispatcher. The
legacy artifact modes and the transport bounds are shared between checkers. -/
def runWith (replyFor : ByteArray → Protocol.NativeContext.Reply) (args : List String) : IO UInt32 :=
  match args with
  | ["--verify-request"] => runVerificationRequest replyFor
  | ["--verify-request-stream"] => runVerificationStream replyFor
  | [artifact, requirement] =>
    if (Protocol.NativeContext.Mode.parse artifact).isSome then usage
    else run artifact requirement
  | ["--phase-layout", artifact, requirement] => runPhaseLayout artifact requirement
  | ["--layout-dag", artifact, requirement] => runLayoutDag artifact requirement
  | ["--layout", artifact, requirement] => runLayout artifact requirement
  | ["--phase-dag", artifact, requirement] => runDag artifact requirement
  | _ => usage

end QleisliKernel.Cli
