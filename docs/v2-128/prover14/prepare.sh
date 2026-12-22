#!/usr/bin/env bash
# Run in a fresh work/ with the PIN-5 cache and library variables exported.
set -euo pipefail
(cd src; sha256sum --quiet -c ../src.sha256; awk 'NR>1 {print $6"  "$1".lean"}' ../runs.tsv | sha256sum --quiet -c -)
base=$(realpath "${PIN5_BASE:?}")
(cd "$base/src" && sha256sum --quiet -c "$OLDPWD/compiled.sha256")
awk '{print $3"  src/"$1".lean"}' chunks.tsv | sha256sum --quiet -c -
if grep -E 'unfold|simp|native_decide|norm_num|sorry|trustCompiler' src/Part14_*.lean; then exit 1; fi
mkdir lib logs lib/compose logs/compose
printf 'name = "prover14"\n' >lakefile.toml
bash scope.sh "$LEAN_BIN_DIR/lean" --version | grep -F 'version 4.36.0-rc2,'
bash scope.sh bash -ec 'python3 -B deps.py Blocks8 Compression13 Recording9 Segment14 && bash one.sh Common14 10'
bash scope.sh bash part.sh Part14_noise_8193 &
noise=$!
bash scope.sh bash part.sh Part14_legacy_2561 &
legacy=$!
bash scope.sh bash part.sh Part14_d_769
wait "$noise"
wait "$legacy"
bash scope.sh bash one.sh Tail14
