#!/usr/bin/env bash
# Args: emission directory (raw/), new object workspace.
source "$(dirname "$0")/common.sh"
emission=$(realpath "${1:?emission}")
mkdir "${2:?new object workspace}"
out=$(realpath "$2")
cd "$out"
: "${LEAN_BIN_DIR:?}" "${AENEAS_LEAN:?}" "${PIN5_BASE:?}" "${MAIN:?}"
unset LEAN_PATH LEAN_SRC_PATH
export PATH="$LEAN_BIN_DIR:$PATH"
ns=AspisV2Client
mkdir -p src/$ns lib/$ns
echo 'name = "xclient"' > lakefile.toml
if [[ -f "$here/raw.sha256" ]]; then (cd "$emission"; sha256sum --quiet -c "$here/raw.sha256"); fi
raw=$emission/raw/$ns
for m in Types Funs; do
    cp "$raw/$m.lean" "src/$ns/$m.lean"
    # The raw templates declare names at the root. Keep even the external
    # types private to the client's namespace to permit a joint import.
    sed '/^set_option maxRecDepth 4096$/a namespace AspisV2Client' \
        "$raw/${m}External_Template.lean" > "src/$ns/${m}External.lean"
    if grep -E '\b(sorry|axiom|opaque)\b' "src/$ns/$m.lean"; then exit 1; fi
done
export LEAN_PATH=$out/lib:$AENEAS_LEAN/.lake/build/lib/lean
for pkg in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$pkg"; done
compile_module() {
    scope "$1" lake env lean -j1 -M7000 -DElab.async=false --root=src \
        -o "lib/$ns/$1.olean" "src/$ns/$1.lean"
    if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "$1.log"; then exit 1; fi
}
for module in TypesExternal Types FunsExternal Funs; do compile_module "$module"; done
python3 -B "$here/smoke.py" "$raw/Funs.lean" "src/$ns/Smoke.lean"
compile_module Smoke
python3 -B "$here/axioms.py"
# Only add the three old modules for the joint import. Verify every directory
# supplying a matching module before adding the directories to LEAN_PATH.
for part in AspisV2 AspisV2Prover AspisV2Pool; do
    found=0
    for base in "$PIN5_BASE" "$MAIN"; do
        if [[ -e "$base/lib/$part" ]]; then
            [[ -f "$base/lib/$part/Funs.olean" ]]
            for file in Funs Types; do
                expected=$(awk -v suffix="/raw/$part/$file.lean" 'index($2,suffix){print $1}' "$v2/pin18/pin18-raw-lean.sha256")
                echo "$expected  $base/src/$part/$file.lean" | sha256sum --quiet -c -
                printf '%s  %s/%s.lean\n' "$expected" "$part" "$file" >> imports.tmp
            done
            found=1
        fi
    done
    [[ $found == 1 ]]
done
sort -u imports.tmp > imports.sha256
export LEAN_PATH="$out/lib:$PIN5_BASE/lib:$MAIN/lib:${BCHLINK_LIB:?}:$LEAN_PATH"
cp "$here/Joint.lean" "src/$ns/Joint.lean"
compile_module Joint
sha256sum src/$ns/*.lean > compiled.sha256
for file in imports.sha256 compiled.sha256 functions.tsv axioms.tsv; do
    if [[ -f "$here/$file" ]]; then cmp "$here/$file" "$file"; fi
done
