#!/usr/bin/env bash
set -euo pipefail
: "${DEPS:?PIN-6 client release dependency directory}" "${RUSTC:?Rust 1.94.1}"
args=()
: > deps.sha256
for lib in aspis_core aspis_statement aspis_pool aspis_prover aspis_pq_notes hkdf base64 sha2 \
    zeroize unicode_normalization serde_json chacha20poly1305 subtle getrandom argon2; do
  case $lib in
    base64) pattern='base64-0.22.1/' ;;
    sha2) pattern='sha2-0.11.0/' ;;
    getrandom) pattern='getrandom-0.3.4/' ;;
    *) pattern='' ;;
  esac
  found=''
  for f in "$DEPS"/lib"$lib".rlib "$DEPS"/lib"$lib"-*.rlib; do
    [[ -f "$f" ]] || continue
    dep=${f##*/lib}
    if [[ -z $pattern ]] || grep -Fq "$pattern" "$DEPS/${dep%.rlib}.d"; then found=$f; break; fi
  done
  [[ -n $found ]] || { echo "missing $lib"; exit 1; }
  args+=(--extern "$lib=$found")
  (cd "$DEPS" && sha256sum "${found##*/}") >> deps.sha256
done
run() {
  local name=$1
  shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "$name\t%x\t%e\t%M\t%W" -o "$name.time" "$@"
  cat "$name.time"
}
run compile "$RUSTC" --test -O --edition 2021 -C codegen-units=1 -L "dependency=$DEPS" \
  "${args[@]}" parity.rs -o parity
run tests ./parity --test-threads=1 parity_ scan_resolve_v2::tests history_v2::tests
