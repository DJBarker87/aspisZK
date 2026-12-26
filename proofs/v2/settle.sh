set -eu
unset DIAG
export SIM_SIGNER="$PWD/../sim-keys/oct$QUERIES"
O="$HOME/project-offloads"
P="$O/gm-pqpin2-20261207/v3-elf-a/aspis_pool.so"
m=contiguous
for asset in spl sol; do
 unset NATIVE
 if [ "$asset" = sol ]; then export NATIVE=1; fi
 f="signed-$asset-strict"
 ./signed_runner "$P" "$P" "$PWD/$m.so" "$O/demo-relayer-20261201/artifacts/noop/spl_noop.so" "$O/gm-pqpin-20261207/out-sbf-fault/relayer_fee_fault_token.so" "$PWD/full$QUERIES/$f.json" >"$f.log" 2>&1 || { tail -6 "$f.log"|cut -c1-140; exit 1; }
 grep -E '^ok|^FAIL' "$f.log" | cut -c1-125
 test "$(grep -c '^ok' "$f.log")" = 4
done
