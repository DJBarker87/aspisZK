#!/bin/bash
# Base library environment from public pins. usage: base.sh <empty-work-directory>
# Run inside one memory-capped scope (MemoryHigh=7G MemoryMax=8G MemorySwapMax=0). Needs git, curl, tar with zstd, network.
# Output: <work>/aeneas/backends/lean with its .lake tree = BASE_ROOT, <work>/BASE-OBJECTS.sha256, and
# <work>/aeneas-direct with three directly compiled Aeneas objects (first on the search path).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
W="$1"; [ -d "$W" ] && [ -z "$(ls -A "$W")" ] || { echo "work directory must exist and be empty"; exit 2; }
pin() { awk -F'\t' -v n="$1" '$1==n{print $2}' "$HERE/PINS.tsv"; }
cd "$W"
# 0. the Lean toolchain from its official release archive (x86_64 Linux), checked against the pinned sha256 and
#    the pinned file list; TOOLCHAIN_ROOT is then the only Lean used below and by the project builds
curl -sL -o lean-release.tar.zst "$(awk -F'\t' '$1=="lean-release-archive"{print $3}' "$HERE/PINS.tsv")"
echo "$(pin lean-release-archive)  lean-release.tar.zst" | sha256sum -c -
mkdir toolchain && tar --zstd -xf lean-release.tar.zst -C toolchain --strip-components=1 && rm lean-release.tar.zst
( cd toolchain && find . -type f | LC_ALL=C sort | xargs sha256sum | sed 's#  \./#  #' ) > "$W/toolchain-files.sha256"
diff "$W/toolchain-files.sha256" "$HERE/TOOLCHAIN-FILES.sha256"
export TOOLCHAIN_ROOT="$W/toolchain"; export PATH="$TOOLCHAIN_ROOT/bin:$PATH"; unset ELAN_TOOLCHAIN || true
git init -q aeneas && cd aeneas
git remote add origin "$(awk -F'\t' '$1=="aeneas"{print $3}' "$HERE/PINS.tsv")"
git fetch -q --depth 1 origin "$(pin aeneas)" && git checkout -q FETCH_HEAD
[ "$(git rev-parse HEAD)" = "$(pin aeneas)" ]
cd backends/lean
[ "$(cat lean-toolchain)" = "$(pin lean-toolchain)" ]
# 1. the library sources are exactly the pinned ones
find Aeneas AeneasMeta Aeneas.lean AeneasMeta.lean lakefile.lean lake-manifest.json lean-toolchain -type f \
  \( -name '*.lean' -o -name '*.json' -o -name 'lean-toolchain' \) | LC_ALL=C sort | xargs sha256sum > "$W/aeneas-sources.sha256"
diff "$W/aeneas-sources.sha256" "$HERE/AENEAS-SOURCES.sha256"
# 2. the package revisions in the manifest are the pinned ones
python3 - "$HERE/PINS.tsv" <<'PY'
import json, sys, csv
pins = {r['name']: r['revision'] for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
for p in json.load(open('lake-manifest.json'))['packages']:
    assert pins[p['name']] == p['rev'], (p['name'], p['rev'])
print('manifest revisions equal PINS.tsv')
PY
# 3. the one library change
patch -s Aeneas/Data/Discriminant.lean < "$HERE/aeneas-discriminant.diff"
sha256sum Aeneas/Data/Discriminant.lean | tee "$W/discriminant-patched.sha256"
grep -q '^59d2ad965bd685feb177bfd52f241e1f85b45fc423d2c3a1b3c7d907e05fce28 ' "$W/discriminant-patched.sha256"
# 4. packages at their pins; Mathlib objects from its public cache; then the Aeneas library from source
[ "$(command -v lean)" = "$TOOLCHAIN_ROOT/bin/lean" ] && [ "$(command -v lake)" = "$TOOLCHAIN_ROOT/bin/lake" ]
lake update --keep-toolchain 2>&1 | tail -5 || true
git diff --quiet -- lake-manifest.json || { echo "lake-manifest.json changed"; exit 3; }
lake exe cache get 2>&1 | tail -3
/usr/bin/time -v -o "$W/aeneas-build.time" lake build Aeneas 2>&1 | tail -5
# 5. object hashes, relative paths
( find .lake/build/lib/lean .lake/packages/*/.lake/build/lib/lean -type f -name '*.olean' | LC_ALL=C sort | xargs sha256sum ) > "$W/BASE-OBJECTS.sha256"
wc -l < "$W/BASE-OBJECTS.sha256"
# 6. the three Aeneas objects in directly compiled form, as the existing environments use them; this directory
#    goes first on a project build's search path, so that the effective object set equals the recorded one
bash "$HERE/direct-three.sh" "$PWD" "$W/aeneas-direct"
echo "base-exit=0"
