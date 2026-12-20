import Std

/-! Inert source and caller bytes for the internal source judgment tests.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Tests.SourceJudgment.Fixture

def leaf := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/attempt-05/leaf.qli"
def root := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/attempt-05/main.qli"
def qrate := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/attempt-05/Qlirgo.toml"
def hex := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/caller.qlv3.hex"
def artifact := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/project.qirf"

namespace Structural
def file := include_str "../../../tests/fixtures/authoring_sessions/structural-lowering-v034/attempt-01/leaf.qli"
def entry := include_str "../../../tests/fixtures/authoring_sessions/structural-lowering-v034/attempt-01/main.qli"
def manifest := include_str "../../../tests/fixtures/authoring_sessions/structural-lowering-v034/attempt-01/Qlirgo.toml"
def caller := include_str "../../../tests/fixtures/authoring_sessions/structural-lowering-v034/caller.qlv3.hex"
def original := include_str "../../../tests/fixtures/authoring_sessions/structural-lowering-v034/project.qirf"
def branch := include_str "../../../tests/fixtures/authoring_sessions/structural-lowering-v034/attempt-03/main.qli"
def other := include_str "../../../tests/fixtures/authoring_sessions/structural-lowering-v034/branches.qlv3.hex"
def conditional := include_str "../../../tests/fixtures/authoring_sessions/structural-lowering-v034/branches.qirf"
end Structural

end QleisliKernel.Tests.SourceJudgment.Fixture
