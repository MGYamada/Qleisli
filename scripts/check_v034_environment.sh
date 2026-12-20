#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
set -euo pipefail
route="repos/MGYamada/Qleisli/environments/qleisli-v034-qualification"

gh api "$route" | jq -e '
  .name == "qleisli-v034-qualification" and .id == 31472539773
  and .can_admins_bypass == false
  and .deployment_branch_policy == {protected_branches: false, custom_branch_policies: true}
  and ([.protection_rules[] | select(.type == "required_reviewers") | .reviewers[]
        | {type, id: .reviewer.id, login: .reviewer.login}]
       == [{type: "User", id: 26708589, login: "MGYamada"}])
' >/dev/null

gh api "$route/deployment-branch-policies?per_page=100" | jq -e '
  .total_count == 1
  and ([.branch_policies[] | {name, type, id}] == [{name: "main", type: "branch", id: 71799016}])
' >/dev/null
