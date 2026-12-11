import Protocol.RequestDigest
import Protocol.ExecutionView

/-! Internal rejection identities from the original checked source subject.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceEvidence

structure IdentityLocator where
  request : String
  artifact : String
  snapshot : String
  deriving BEq, DecidableEq, Repr

structure MeaningLocator where
  subject : IdentityLocator
  queueRow : Nat
  sourceRow : Nat
  startByte : Nat
  endByte : Nat
  hasCandidate : Bool
  deriving BEq, DecidableEq, Repr

structure ReadoutLocator where
  subject : IdentityLocator
  sourceRow : Nat
  startByte : Nat
  endByte : Nat
  deriving BEq, DecidableEq, Repr

private def appendText (buffer : ByteArray) (value : String) : ByteArray := Id.run do
  let bytes := value.toUTF8
  let mut output := buffer
  for shift in [:4] do
    output := output.push (UInt8.ofNat (bytes.size / 256^shift % 256))
  return output ++ bytes

def snapshotDigest (sources : Array (String × String)) : String :=
  RequestDigest.sha256 <| sources.foldl
    (fun buffer (name, source) => appendText (appendText buffer name) source)
    ("qleisli.source-evidence-snapshot-v1".toUTF8.push 0)

def IdentityLocator.fields (locator : IdentityLocator) : List String :=
  ["qleisli.source-evidence-locator 1",locator.request,locator.artifact,locator.snapshot,
    "invalid_evidence","identity","-"]

def MeaningLocator.fields (locator : MeaningLocator) : List String :=
  ["qleisli.source-evidence-locator 1",locator.subject.request,locator.subject.artifact,
    locator.subject.snapshot,if locator.hasCandidate then "invalid_evidence" else "missing_evidence",
    "meaning",String.intercalate ":" ([locator.queueRow,locator.sourceRow,
      locator.startByte,locator.endByte].map toString)]

def ReadoutLocator.fields (locator : ReadoutLocator) : List String :=
  ["qleisli.source-evidence-locator 1",locator.subject.request,locator.subject.artifact,
    locator.subject.snapshot,"unsupported_source","readout",
    String.intercalate ":" ([locator.sourceRow,locator.startByte,locator.endByte].map toString)]

def subjectFields (artifact request : ByteArray) : List ExecutionView.Value :=
  [.text (RequestDigest.sha256 artifact),.text (RequestDigest.sha256 request)]

end QleisliKernel.Protocol.SourceEvidence
