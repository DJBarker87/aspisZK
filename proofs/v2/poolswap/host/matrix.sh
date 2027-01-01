#!/usr/bin/env bash
# Step 3b: signed LiteSVM genesis lifecycle (v2_pin6_lifecycle_matrix, the harness PIN-9's matrix used)
# for the PIN-9 Pool and the full-swap Pool, verifier 6c2b434b and SPL noop 79ece80b, REG=2, BUMP 254 and 241.
# The swap runs start from a copy of the PIN-9 run's proof cache, so every cached proof must verify
# against the swap Pool's afterstate.
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
P10=$W/../pin10.work
mkdir -p "$W/bin" "$W/elf-ref" "$W/matrix"
[ -x "$W/bin/v2_pin6_lifecycle_matrix" ] || cp "$P10/harness-target/release/v2_pin6_lifecycle_matrix" "$W/bin/"
for f in aspis_r1_cost_probe_program.so spl_noop.so; do [ -f "$W/elf-ref/$f" ] || cp "$P10/elf-pin9/$f" "$W/elf-ref/"; done
(cd "$W/elf-ref" && sha256sum *.so; sha256sum "$W/bin/v2_pin6_lifecycle_matrix" | sed "s|$W/||") | tee "$W/matrix/inputs.sha256"
grep -q 6c2b434b02113628b7ffd8d248ab88d3a7f59c4494db09327fc4aeb37256e447 "$W/matrix/inputs.sha256" || exit 1
grep -q 79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9 "$W/matrix/inputs.sha256" || exit 1
for bump in 254 241; do
  rm -rf "$W/matrix/cache-pin9-$bump" "$W/matrix/cache-swap-$bump"
  scope matrix_pin9_$bump env BUMP=$bump REG=2 "$W/bin/v2_pin6_lifecycle_matrix" \
    "$W/elf-pin9/aspis_pool.so" "$W/elf-ref/aspis_r1_cost_probe_program.so" "$W/elf-ref/spl_noop.so" \
    "$W/matrix/pin9-$bump.json" "$W/matrix/cache-pin9-$bump"
  cp -a "$W/matrix/cache-pin9-$bump" "$W/matrix/cache-swap-$bump"
  scope matrix_swap_$bump env BUMP=$bump REG=2 "$W/bin/v2_pin6_lifecycle_matrix" \
    "$W/elf-swap/aspis_pool.so" "$W/elf-ref/aspis_r1_cost_probe_program.so" "$W/elf-ref/spl_noop.so" \
    "$W/matrix/swap-$bump.json" "$W/matrix/cache-swap-$bump"
  grep "GENESIS" "$W/logs/matrix_pin9_$bump.log" "$W/logs/matrix_swap_$bump.log"
done
