#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
stage=${2:-opt7}

case "$stage" in
    base|opt1|opt2|opt3|opt4|opt5|opt6|opt7) ;;
    *)
        echo "unknown stage: $stage (expected base or opt1..opt7)" >&2
        exit 1
        ;;
esac

bash "$here/prepare_ram.sh" "$out" a2t 5
cd "$out/source"
cp "$here/bincu_gaff.py" \
   "$here/bincu_opt1_joint_base.py" \
   "$here/bincu_opt2_field_wide.py" \
   "$here/bincu_opt3_terminal.py" \
   "$here/bincu_opt4_merkle.py" \
   "$here/bincu_opt5_adapter.py" \
   "$here/bincu_opt6_transcript_slices.py" \
   "$here/bincu_opt7_weights_merkle_pair.py" \
   "$here/bincu_profile.py" \
   "$here/bincu_fixture.rs" .
cp "$here/bincu_fixture.rs" crates/aspis-r1-cost-probe/examples/bincu_fixture.rs

python3 bincu_gaff.py .
if [ "$stage" = "base" ]; then
    exit 0
fi

overlays=(
    "opt1:bincu_opt1_joint_base.py"
    "opt2:bincu_opt2_field_wide.py"
    "opt3:bincu_opt3_terminal.py"
    "opt4:bincu_opt4_merkle.py"
    "opt5:bincu_opt5_adapter.py"
    "opt6:bincu_opt6_transcript_slices.py"
    "opt7:bincu_opt7_weights_merkle_pair.py"
)

for entry in "${overlays[@]}"; do
    key="${entry%%:*}"
    script="${entry#*:}"
    python3 "$script" .
    if [ "$stage" = "$key" ]; then
        break
    fi
done

if [ "$stage" = "opt7" ] && [ -f "$here/bincu-sources.sha256" ]; then
    cp "$here/bincu-sources.sha256" bincu-sources.sha256
    shasum -a 256 -c bincu-sources.sha256
fi
