#!/usr/bin/env bash
# One extension step of the clean pin3 replay: generate the final selection, stage it, extend the directory, compile, report.
# usage (from the worktree root): PIN3_BUILD_HOST=user@host extend_step.sh <step number>
set -euo pipefail
n="$1"; D=artefact/selection-pin3-20261202; T=$(mktemp -d); H="$PIN3_BUILD_HOST"; R=replay-pin3-20261202
python3 $D/gen_selection_pin3.py --config $D/selection-pin3-config.json --repo . --out-dir "$T/sel" | grep -E 'Mode|Selected|Conflicts|Missing|MISSING|Old|Forb'
test -f "$T/sel/SELECTION.tsv"; mkdir -p "$D/final$n"; cp "$T"/sel/* "$D/final$n/"
python3 $D/replay/stage_replay_pin3.py --selection "$D/final$n/SELECTION.tsv" --repo . --out-dir "$T/staged" | tail -1 | cut -c1-70
COPYFILE_DISABLE=1 tar -C "$T/staged" --no-xattrs -czf - . | ssh -o BatchMode=yes "$H" "set -e; cd ~/project-offloads; N=$R-final$n-staged; test ! -e \$N; mkdir \$N; tar -xzf - -C \$N; (cd \$N; sha256sum -c STAGED.sha256 --quiet); python3 $R/scripts/extend_replay_pin3.py --build-dir $R --new \$N | head -2; python3 $R/scripts/extend_replay_pin3.py --build-dir $R --new \$N --apply | tail -1; systemctl --user start aspis-replay-pin3.service"
for _ in $(seq 1 36); do ssh -o BatchMode=yes "$H" "ls ~/project-offloads/$R | grep -qE '^(DONE|EXIT-)'" && break; sleep 15; done
ssh -o BatchMode=yes "$H" "cd ~/project-offloads/$R; cat DONE EXIT-* 2>/dev/null; cut -c1-500 BREAKAGE.tsv | head; sha256sum -c OBJECTS.sha256 --quiet && echo \"hashes OK \$(wc -l < OBJECTS.sha256)\""
rm -rf "$T"
