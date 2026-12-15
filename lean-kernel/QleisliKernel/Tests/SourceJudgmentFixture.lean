import Std

/-! Inert source and caller bytes for the internal source judgment tests.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Tests.SourceJudgment.Fixture

def leaf := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/attempt-05/leaf.qli"
def root := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/attempt-05/main.qli"
def qrate := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/attempt-05/Qlirgo.toml"
def hex := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/caller.qlv3.hex"
def artifact := include_str "../../../tests/fixtures/authoring_sessions/source-judgments-v033/project.qirf"

end QleisliKernel.Tests.SourceJudgment.Fixture
