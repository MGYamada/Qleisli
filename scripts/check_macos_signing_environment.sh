#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
set -euo pipefail
route="repos/MGYamada/Qleisli/environments/macos-release-signing"

gh api "$route" | jq -e '
  .name == "macos-release-signing"
  and .can_admins_bypass == false
  and .deployment_branch_policy == {protected_branches: false, custom_branch_policies: true}
  and ([.protection_rules[] | select(.type == "required_reviewers") | .reviewers[]
        | {type, id: .reviewer.id}] == [{type: "User", id: 26708589}])
' >/dev/null

gh api "$route/deployment-branch-policies?per_page=100" | jq -e '
  .total_count == 1 and ([.branch_policies[] | {name, type}] == [{name: "main", type: "branch"}])
' >/dev/null
