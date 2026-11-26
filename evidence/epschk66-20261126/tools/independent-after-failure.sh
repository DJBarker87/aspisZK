#!/bin/bash
set -eu
W="$HOME/project-offloads/epschk66-20261126"
R="$W/controller-independent"
mkdir "$R"
exec >"$R/launcher" 2>&1
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh" >"$R/admission" 2>&1
set +e
systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 bash -c '
  set -eu
  W="$HOME/project-offloads/epschk66-20261126"
  for module in ComposeCheckZeroSuffixOracle ComposeCheckZeroWitnessFixture ComposeCheckZeroOracleFinding ComposeCheckZeroAuditNonzero ComposeCheckZeroAuditWitness; do
    bash "$W/evidence/epschk66-20261126/tools/target.sh" "$module" 576611cbca3 "${module}-independent"
    test "$(cat "$W/receipts/${module}-independent/exit")" = 0 || exit 1
  done
'
rc=$?
printf '%s\n' "$rc" >"$R/exit"
touch "$R/DONE"
