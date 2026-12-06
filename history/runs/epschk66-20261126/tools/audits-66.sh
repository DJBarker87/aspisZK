#!/bin/bash
set -eu
W="$HOME/project-offloads/epschk66-20261126"
R="$W/audits-66"
mkdir "$R"
exec >"$R/launcher" 2>&1
for module in ComposeCheckZeroAuditWitness ComposeCheckZeroAuditNonzero; do
  bash "$W/evidence/epschk66-20261126/tools/target.sh" "$module" f5ee8096513 "${module}-dedicated"
  test "$(cat "$W/receipts/${module}-dedicated/exit")" = 0 || exit 1
done
touch "$R/DONE"
