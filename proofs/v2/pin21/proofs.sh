#!/usr/bin/env bash
# Generate the focused modules after joint.py. Compile each with one.sh.
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
test ! -L joint/src
if [[ ${1:-} != --sources-only ]]; then
    (cd joint/src && sha256sum --quiet -c "$p/joint.sha256")
fi
cp "$p"/proofs/*.lean joint/src/
python3 -B "$p/master.py" joint/src/Master7.lean
python3 -B "$p/writes.py" joint/src/Writes7.lean
python3 -B "$p/custody.py" joint/src/Custody7.lean
cp "$p/../compose6/Machine.lean" joint/src/Codec7.lean
python3 -B "$p/witness.py" joint/src/Witness7.lean
python3 -B "$p/credit.py" joint/src/Credit7.lean
python3 -B "$p/payout.py" joint/src/Payout7.lean
python3 -B "$p/legs.py" joint/src/Legs7.lean
python3 -B "$p/terminal.py" joint/src/Terminal7.lean
capture=$(mktemp -d "$PWD/joint/records.XXXXXXXX")
trap 'rm -r "$capture"' EXIT
python3 -B "$p/snapshot.py" "$capture"
python3 -B "$p/observed.py" "$capture" joint/src/Observed7.lean
python3 -B "$p/init.py" joint/src/Init7.lean
python3 -B "$p/codec_port.py" joint/src/Master7.lean joint/src/Header7.lean
python3 -B "$p/joint_calls.py" joint/src/Master7.lean joint/src/JointCalls7.lean
