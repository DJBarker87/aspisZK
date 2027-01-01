#!/usr/bin/env bash
# Build the four V2-PIN-10 programs (SBF v3) from the main tree in registry mode (crates.io solmath-fields =0.1.0)
# and compare them with the pinned hashes in proofs/v2/pin10rc/receipts/elf-sha256.tsv.
#
#   build/programs/build-v2-programs.sh WORK_DIR [REPO_ROOT]
#
# All four programs are built in Profile N (crate-type = ["cdylib"], fat LTO, one codegen unit; opt-level 2 for
# verifier, registry and upload) in a scratch copy so the working tree is not edited.  Every build runs in its own
# systemd scope (MemoryHigh 6G, MemoryMax 8G, MemorySwapMax 0, -j2) with a fresh target directory.  Requires
# cargo-build-sbf with platform tools v1.57.
# Output: WORK_DIR/elf/*.so, WORK_DIR/elf/build.tsv, and exit status 0 only if all four canonical hashes equal
# proofs/v2/pin10rc/receipts/elf-sha256.tsv.
set -euo pipefail
W=$(mkdir -p "${1:?work directory}" && cd "$1" && pwd)
ROOT=$(cd "${2:-$(dirname "$0")/../..}" && pwd)
export PATH=$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH
export PYTHONDONTWRITEBYTECODE=1
mkdir -p "$W/elf" "$W/tgt"
if [[ ! -d $W/srcN ]]; then
  mkdir "$W/srcN"
  rsync -a --exclude target --exclude .git --exclude node_modules "$ROOT/" "$W/srcN/"
  python3 -B - "$W/srcN" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])
for rel in (
    "programs/aspis-pool/Cargo.toml",
    "programs/r1-cost-probe/Cargo.toml",
    "programs/aspis-registry/Cargo.toml",
    "programs/aspis-upload/Cargo.toml",
):
    p = root / rel
    s = p.read_text()
    assert s.count('crate-type = ["cdylib", "lib"]') == 1, rel
    p.write_text(s.replace('crate-type = ["cdylib", "lib"]', 'crate-type = ["cdylib"]', 1))
PY
fi
build() { # name tree manifest features lto cgu [opt]
  local name=$1 tree=$2 manifest=$3 features=$4 lto=${5:-} cgu=${6:-} opt=${7:-}
  local out=$W/elf/$name.d; mkdir -p "$out"
  (
    [[ -n $lto ]] && export CARGO_PROFILE_RELEASE_LTO=$lto
    [[ -n $cgu ]] && export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=$cgu
    [[ -n $opt ]] && export CARGO_PROFILE_RELEASE_OPT_LEVEL=$opt
    export CARGO_TARGET_DIR=$W/tgt/$name
    unset RUSTFLAGS
    cd "$tree"
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%e %M %W" -o "$out/time" \
      cargo-build-sbf --manifest-path "$manifest/Cargo.toml" --sbf-out-dir "$out" ${features:+--features $features} \
        --tools-version v1.57 --arch v3 --offline -j 2 -- --locked >"$out/build.log" 2>&1
  )
  cp "$out"/*.so "$W/elf/"
  echo "$name $(cat "$out/time") diag=$(grep -c 'overflows the maximum allowed frame space' "$out/build.log" || true)"
}
build pool     "$W/srcN" programs/aspis-pool "v7-pair-forest-one-tx-candidate,r1-split-checkpoint" fat 1
build verifier "$W/srcN" programs/r1-cost-probe "aspis" fat 1 2
build registry "$W/srcN" programs/aspis-registry "" fat 1 2
build upload   "$W/srcN" programs/aspis-upload "" fat 1 2
rc=0
printf 'artifact\tbytes\tsha256\n' >"$W/elf/build.tsv"
while IFS=$'\t' read -r target name bytes diags sha _; do
  case "$target" in
    pool_profile_n_registry|verifier_vercrate_registry_v1|registry_n|upload_n) ;;
    *) continue ;;
  esac
  got=$(sha256sum "$W/elf/$name" | cut -d' ' -f1); size=$(stat -c %s "$W/elf/$name")
  printf '%s\t%s\t%s\n' "$name" "$size" "$got" >>"$W/elf/build.tsv"
  if [[ $got == "$sha" && $size == "$bytes" ]]; then echo "MATCH $name $size $got"; else echo "DIFFER $name $size $got (pinned $sha)"; rc=1; fi
done <"$ROOT/proofs/v2/pin10rc/receipts/elf-sha256.tsv"
exit $rc
