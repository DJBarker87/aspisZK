#!/bin/bash
set -eu
module=${1:?module}; revision=${2:?revision}
[[ "$module" =~ ^(ComposeCheckZero[A-Za-z0-9_]+|ComposeFinalWt|ComposeFinalWu|AspisPrivacyCertificate55cP|AspisPrivacyCertificate55eP|AspisPrivacyCertificate63n)$ && "$revision" =~ ^[0-9a-f]+$ ]] || exit 96
case "$module" in
  ComposeFinalWt|ComposeFinalWu|AspisPrivacyCertificate55cP|AspisPrivacyCertificate55eP|AspisPrivacyCertificate63n) source_root=lean/vendor-selfcheck ;;
  *) source_root=lean ;;
esac
W="$HOME/project-offloads/epschk66-20261126"
R="$HOME/project-offloads/rootswitch"
LIB="$HOME/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean"
receipt="$W/receipts/${3:-$module}"
[ ! -e "$receipt" ] || exit 97
mkdir -p "$receipt" "$W/objects"
exec > "$receipt/launcher" 2>&1
finish() { printf '%s\n' "$1" > "$receipt/exit"; touch "$receipt/DONE"; }
trap 'finish 98' ERR
[ "$(df -Pk "$W" | awk 'NR==2 {print $4}')" -ge 65011712 ] || { finish 94; exit 0; }
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2
LEAN_PATH="$W/objects:$R/objects-emission:$R/objects:$HOME/project-offloads/codex-pv-unify-20261125/objects:$HOME/project-offloads/codex-pv-unify-cert-20261125/objects"
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LEAN_PATH="$LEAN_PATH:$LIB/.lake/packages/$pkg/.lake/build/lib/lean"; done
export LEAN_PATH="$LEAN_PATH:$HOME/project-offloads/future-version-20261111/x20/aeneas-objs"
export STREAMB_CAP_G=6
"$HOME/streamb-slots/turn.sh" > "$receipt/admission" 2>&1
[ "$(df -Pk "$W" | awk 'NR==2 {print $4}')" -ge 65011712 ] || { finish 94; exit 0; }
cd "$LIB"
set +e
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 /usr/bin/time -f '%e\t%M\t%W' -o "$receipt/time" timeout -k 5s 600s lake env env LEAN_PATH="$LEAN_PATH" lean --root="$W/$source_root" -j1 -M5000 -DElab.async=false -o "$W/objects/$module.olean" "$W/$source_root/$module.lean" > "$receipt/output" 2>&1
rc=$?
set -e
printf '%s\n' "$revision" > "$receipt/revision"
finish "$rc"
