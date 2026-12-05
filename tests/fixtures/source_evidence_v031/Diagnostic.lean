import Protocol.VerificationRequest

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace SourceEvidenceStage1
open QleisliKernel.Protocol

inductive Obligation where
  | identity | sourceJudgment | specialization | lowering | ownership
  | effect | capability | meaning | phaseOrder | observation | workspace | bounds

def Obligation.tag : Obligation → String
  | .identity => "identity"
  | .sourceJudgment => "source_judgment"
  | .specialization => "specialization"
  | .lowering => "lowering"
  | .ownership => "ownership"
  | .effect => "effect"
  | .capability => "capability"
  | .meaning => "meaning"
  | .phaseOrder => "phase_order"
  | .observation => "observation"
  | .workspace => "workspace"
  | .bounds => "bounds"

inductive RefusalClass where
  | unsupportedProfile | missingEvidence | invalidEvidence | resourceLimit

def RefusalClass.tag : RefusalClass → String
  | .unsupportedProfile => "unsupported_profile"
  | .missingEvidence => "missing_evidence"
  | .invalidEvidence => "invalid_evidence"
  | .resourceLimit => "resource_limit"

structure Identity where
  request : String
  snapshot : String
  artifact : String

structure Occurrence where
  instantiation : UInt32
  event : UInt32

structure Refusal where
  identity : Identity
  kind : RefusalClass
  obligation : Obligation
  occurrence : Option Occurrence
  code : String
  detail : String

private def Refusal.fixtureBytes (refusal : Refusal) : String :=
  let occurrence := match refusal.occurrence with
    | none => "-"
    | some key => s!"{key.instantiation} {key.event}"
  "\n".intercalate ["qleisli.source-evidence-fixture 1", refusal.identity.request,
    refusal.identity.snapshot, refusal.identity.artifact, refusal.code, refusal.kind.tag,
    refusal.obligation.tag, occurrence, refusal.detail, ""]

def fixture (identity : Identity) : Refusal :=
  ⟨identity, .invalidEvidence, .meaning, some ⟨5, 0⟩, "contract",
    "The exact Meaning claim differs at the selected occurrence"⟩

private def frame (bytes : ByteArray) : ByteArray :=
  let length := (List.range 4).toArray.map fun i => UInt8.ofNat (bytes.size / 256^i % 256)
  ByteArray.mk length ++ bytes

private def sourceSnapshot (root : System.FilePath) : IO ByteArray := do
  let mut snapshot := "qleisli.stage1-fixture-source-v1".toUTF8.push 0
  for name in ["main.qli", "bridge.qli", "leaf.qli", "Qlirgo.toml"] do
    let source ← IO.FS.readBinFile (root / name)
    if source.size > 65536 then
      throw (IO.userError "source-evidence fixture source exceeds its bound")
    snapshot := snapshot ++ frame name.toUTF8 ++ frame source
  return snapshot

def replay (root : System.FilePath) : IO Unit := do
  let requestBytes ← IO.FS.readBinFile (root / "main.qlr")
  let artifact ← IO.FS.readBinFile (root / "main.qirf")
  if requestBytes.size > 65536 || artifact.size > 65536 then
    throw (IO.userError "source-evidence fixture request or artifact exceeds its bound")
  let .ok request := VerificationRequest.read requestBytes
    | throw (IO.userError "invalid source-evidence fixture request")
  let .ok view := ExecutionView.Packet.read request.packet
    | throw (IO.userError "invalid source-evidence fixture execution view")
  let .ok (body, _) := Validity.packet view.original
    | throw (IO.userError "invalid source-evidence fixture artifact frame")
  if view.scope != .caller || body != artifact then
    throw (IO.userError "source-evidence fixture request does not carry this artifact in caller scope")
  let result := VerificationRequest.reply requestBytes
  if !result.success then
    throw (IO.userError "native acceptance refused the source-evidence fixture request")
  let snapshot ← sourceSnapshot root
  let identity := ⟨RequestDigest.sha256 requestBytes, RequestDigest.sha256 snapshot,
                    RequestDigest.sha256 artifact⟩
  IO.print (fixture identity).fixtureBytes

end SourceEvidenceStage1

def main (args : List String) : IO UInt32 := do
  let [root] := args | return 2
  SourceEvidenceStage1.replay ⟨root⟩
  return 0
