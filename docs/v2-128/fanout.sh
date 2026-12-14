set -eu
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
O="$HOME/project-offloads"
P="$O/gm-pqpin2-20261207/v3-elf-a/aspis_pool.so"
for m in "$@"; do
 python3 width.py fast8; python3 "${PROBE:-fanout}.py" "$m"
 cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/full${QUERIES:-26}" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >"$m.build" 2>&1 || { tail -10 "$m.build"; exit 1; }
 cp full${QUERIES:-26}/aspis_r1_cost_probe_program.so "$m.so"
 for asset in spl sol; do
  unset NATIVE DIAG
  if [ "$asset" = sol ]; then export NATIVE=1; fi
  for cap in diag; do
   if [ "$cap" = diag ]; then export DIAG=1; fi
   f="$m-$asset-$cap"
   ./relayer_stage2 "$P" "$P" "$PWD/$m.so" "$O/demo-relayer-20261201/artifacts/noop/spl_noop.so" "$O/gm-pqpin-20261207/out-sbf-fault/relayer_fee_fault_token.so" "$PWD/full${QUERIES:-26}/$f.json" >"$f.log" 2>&1 || { tail -4 "$f.log" | cut -c1-130; exit 1; }
   echo "$f"; grep -E '^ok|^FAIL' "$f.log" | cut -c1-85
   if ! grep -q '^FAIL' "$f.log"; then break; fi
  done
 done
done
