#!/usr/bin/env bash
# Build the four V2-PIN-6 programs (SBF v3) from the main tree and compare them with the pinned hashes.
#
#   build/programs/build-v2-programs.sh WORK_DIR [REPO_ROOT]
#
# The Pool is built with the Cargo default profile.  The verifier, registry and upload programs are built with
# ELFSIZE variant N: the manifests of a copy of the tree are edited by `v2_pin6.py --mode sbf-n` (cdylib only) and
# the profile is set through CARGO_PROFILE_RELEASE_* (fat LTO, one codegen unit, opt-level 2).  The tree itself
# is not edited.  Every build runs in its own systemd scope (MemoryHigh 6G, MemoryMax 8G, MemorySwapMax 0, -j3)
# with a fresh target directory that is removed afterwards.  Requires cargo-build-sbf with platform tools v1.57.
# Output: WORK_DIR/elf/*.so, WORK_DIR/elf/build.tsv, and an exit status of 0 only if all four hashes equal
# proofs/v2/pin18/pin18-elf.tsv.
set -euo pipefail
W=$(mkdir -p "${1:?work directory}" && cd "$1" && pwd)
ROOT=$(cd "${2:-$(dirname "$0")/../..}" && pwd)
export PATH=$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH
export PYTHONDONTWRITEBYTECODE=1
mkdir -p "$W/elf" "$W/tgt"
if [[ ! -d $W/src ]]; then
  mkdir "$W/src" "$W/srcN"
  rsync -a --exclude target --exclude .git --exclude node_modules "$ROOT/" "$W/src/"
  rsync -a --exclude target --exclude .git --exclude node_modules "$ROOT/" "$W/srcN/"
  python3 -I "$ROOT/proofs/v2/pin18/v2_pin6.py" "$W/srcN" --mode sbf-n
fi
build() { # name tree manifest features [lto cgu opt]
  local name=$1 tree=$2 manifest=$3 features=$4 lto=${5:-} cgu=${6:-} opt=${7:-}
  local out=$W/elf/$name.d; rm -rf "$out" "$W/tgt/$name"; mkdir -p "$out"
  (
    [[ -n $lto ]] && export CARGO_PROFILE_RELEASE_LTO=$lto
    [[ -n $cgu ]] && export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=$cgu
    [[ -n $opt ]] && export CARGO_PROFILE_RELEASE_OPT_LEVEL=$opt
    export CARGO_TARGET_DIR=$W/tgt/$name
    cd "$tree"
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f "%e %M %W" -o "$out/time" \
      cargo-build-sbf --manifest-path "$manifest/Cargo.toml" --sbf-out-dir "$out" ${features:+--features $features} \
        --tools-version v1.57 --arch v3 --offline -j 3 -- --locked >"$out/build.log" 2>&1
  )
  rm -f "$out"/*-keypair.json
  cp "$out"/*.so "$W/elf/"
  rm -rf "$W/tgt/$name"
  echo "$name $(cat "$out/time") diag=$(grep -c 'overflows the maximum allowed frame space' "$out/build.log" || true)"
}
build pool     "$W/src"  programs/aspis-pool "v7-pair-forest-one-tx-candidate,r1-split-checkpoint"
build verifier "$W/srcN" programs/r1-cost-probe "aspis" fat 1 2
build registry "$W/srcN" programs/aspis-registry "" fat 1 2
build upload   "$W/srcN" programs/aspis-upload "" fat 1 2
rc=0
printf 'artifact\tbytes\tsha256\n' >"$W/elf/build.tsv"
while IFS=$'\t' read -r name bytes sha _; do
  [[ $name == artifact ]] && continue
  got=$(sha256sum "$W/elf/$name" | cut -d' ' -f1); size=$(stat -c %s "$W/elf/$name")
  printf '%s\t%s\t%s\n' "$name" "$size" "$got" >>"$W/elf/build.tsv"
  if [[ $got == "$sha" && $size == "$bytes" ]]; then echo "MATCH $name $size $got"; else echo "DIFFER $name $size $got (pinned $sha)"; rc=1; fi
done <"$ROOT/proofs/v2/pin18/pin18-elf.tsv"
exit $rc
