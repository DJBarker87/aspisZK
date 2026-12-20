#!/usr/bin/env bash
# Usage: emit_v2.sh both|verifier|prover|pairs|timing|baseline|fixtures NEW_DIR
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
mode=${1:?both, verifier, prover, pairs, timing, baseline or fixtures}
mkdir "${2:?new output directory}"
work=$(realpath "$2")
if [[ $mode == both ]]; then
    for side in verifier prover; do
        bash "$here/emit_v2.sh" "$side" "$work/$side"
    done
    exit
fi
out=$work/emission
mkdir "$out"
: "${ASPIS_TOOLS_BIN:?directory containing the V1 tools}"
export PATH="${CARGO_BIN:-$HOME/.cargo/bin}:/usr/bin:/bin"
(cd "$ASPIS_TOOLS_BIN" && sha256sum charon charon-driver aeneas) >"$out/tools.sha256"
if [[ ${ASPIS_TOOL_HASHES:-check} != record ]]; then
    diff -u "$here/tools.sha256" "$out/tools.sha256"
fi
scope() {
  local label=$1; shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 /usr/bin/time -f '%x\t%e\t%M\t%W' -o "$out/$label.time" "$@" >"$out/$label.log" 2>&1 || { local status=$?; head -8 "$out/$label.log"; tail -8 "$out/$label.log"; return "$status"; }
  cat "$out/$label.time"
}
case "$mode" in
timing)
    : "${V2_PAIR_DIR:?output directory from pairs}" "${V2_PAIR_CPUS:?one to three distinct CPU numbers}"
    cp "$V2_PAIR_DIR"/emission/{original,translated,executables.sha256,versions.txt} "$out/"
    cd "$out"
    sha256sum -c executables.sha256
    scope compare python3 "$here/compare.py" --timing --cpus "$V2_PAIR_CPUS"
    cat compare.log
    sha256sum pairs.tsv
    exit ;;
verifier|baseline|fixtures)
entry=crate::process_r1_cost_probe_instruction
manifest=programs/r1-cost-probe/Cargo.toml
features=aspis
ns=AspisV2
extra=(--opaque crate::r1_pool_adapter::write_zero_data --opaque crate::r1_pool_adapter::write_lamports)
if [[ $mode != baseline ]]; then
    extra+=(
        --opaque crate::r1_pool_adapter::pool_program_id --opaque crate::r1_pool_adapter::registry_program_id
        --opaque crate::r1_pool_adapter_w24::pool_program_id --opaque crate::r1_pool_adapter_w24::registry_program_id
    )
fi
prepare=prepare_v2_record.sh ;;
prover|pairs)
entry=crate::f5w24_prover::prove_f5w24_with_ranks
manifest=crates/aspis-r1-cost-probe/Cargo.toml
features=r1p-check,aspis
ns=AspisV2Prover
extra=(--include aspis_prover --opaque aspis_prover::host_hashv
       --opaque aspis_prover::state_only_hiding::volatile_store
       --opaque crate::speed_kernels::sha256_fast::sha256)
prepare=prepare_v2_zkfix.sh ;;
*) exit 2 ;;
esac
bash "$here/../$prepare" "$work/tree" >"$out/prepare.log" 2>&1
cd "$work/tree/source"
if [[ $mode == prover || $mode == pairs ]]; then
    python3 "$here/../v2_private_rank.py" .
    sha256sum -c "$here/../p11-sources.sha256"
    if [[ $mode == pairs ]]; then cp -a . "$work/reference"; fi
    python3 "$here/rewrite.py" --prover
    python3 "$here/prover.py"
    sha256sum -c "$here/prover-sources.sha256"
fi
if [[ $mode == verifier || $mode == fixtures ]]; then
    if [[ $mode == fixtures ]]; then
        cp crates/aspis-r1-cost-probe/src/f5_one_tx.rs "$out/before.rs"
    fi
    python3 "$here/rewrite.py"
    python3 "$here/legacy.py"
    sha256sum -c "$here/rewritten.sha256"
fi
if [[ $mode != baseline ]]; then
    # Check the complete generated tree before Cargo or any test exports.
    python3 - "$ns" >"$out/tree.tsv" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
files = sorted(p for p in Path('.').rglob('*') if p.is_file())
digest = sha256()
for path in files:
    digest.update(sha256(path.read_bytes()).digest() + str(path).encode() + b'\0')
print(sys.argv[1], len(files), digest.hexdigest(), sep='\t')
PY
    grep -Fx -f "$out/tree.tsv" "$here/trees.tsv"
fi
sha256sum Cargo.lock >"$out/lock.sha256"
unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS CHARON_TOOLCHAIN_IS_IN_PATH ASPIS_R1_POOL_PROGRAM_ID ASPIS_R1_REGISTRY_PROGRAM_ID
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=3
if [[ $mode == pairs ]]; then
    export CARGO_TARGET_DIR="${V2_TEST_TARGET:-$work/test-target}"
    rustc +1.94.1 --version >"$out/versions.txt"
    for build in original translated; do
        if [[ $build == original ]]; then cd "$work/reference"; else cd "$work/tree/source"; fi
        # Both copies may predate cached objects with the same Cargo package IDs.
        # Invalidate the changed crates, keeping third-party dependencies warm.
        awk '{print $2}' "$here/prover-sources.sha256" | xargs touch
        python3 "$here/prover_fixture.py" "$build"
        scope "$build" cargo +1.94.1 build --release --offline --locked -j3 -p aspis-r1-cost-probe \
            --features r1p-check,aspis,deterministic-test-seed --example extract_fixture
        cp "$CARGO_TARGET_DIR/release/examples/extract_fixture" "$out/$build"
    done
    cd "$out"
    sha256sum original translated >executables.sha256
    python3 "$here/retry_test.py" "$work/reference" "$work/tree/source" >retry.rs
    scope retry-build rustc +1.94.1 --edition 2021 -O -Ccodegen-units=1 -Clink-arg=-Wl,--threads=1 retry.rs -o retry
    scope retry ./retry
    cat retry.log
    scope compare python3 "$here/compare.py" ${V2_PAIR_CPUS:+--cpus "$V2_PAIR_CPUS"}
    cat compare.log
    sha256sum pairs.tsv
    exit
fi
# Run on a separate copy after extraction. Never mix test exports into the LLBC.
if [[ $mode == fixtures ]]; then
    : "${SIM_SIGNER:?path to an existing LiteSVM simulator key}"
    : "${V2_HARNESS:?record directory with the signed binaries, pool and proof caches}"
    ref=$(realpath "$V2_HARNESS")
    export PATH="$PATH:${SBF_BIN:?directory containing cargo-build-sbf}"
    unset DIAG DIAG_LIMIT
    export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=3"
    export CARGO_TARGET_DIR="${V2_TEST_TARGET:-$work/test-target}"
    mkdir "$out/elf"
    (cd "$ref" && sha256sum -c "$here/harness.sha256")
    scope sbf cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --features aspis \
        --tools-version v1.57 --arch v3 -j 3 --sbf-out-dir "$out/elf" -- --locked
    elf=$out/elf/aspis_r1_cost_probe_program.so
    (cd "$out/elf" && sha256sum aspis_r1_cost_probe_program.so) | tee "$out/elf.sha256"
    cp -R "$ref"/out_record/{f5w24-proof-cache,f5h-neg-cache} "$out/"
    for tool in f5w24_matrix v2_record_negative; do
        scope "$tool" "$ref/stage/proofs/emission/r1-cost-probe/target/release/$tool" \
            "$ref/pool_h_sbf_final/aspis_pool.so" "$elf" "$ref/spl_noop.so" "$out/$tool.json"
    done
    python3 "$here/oct_test.py" "$out/before.rs" crates/aspis-r1-cost-probe/src/f5_one_tx.rs >"$out/oct.rs"
    scope oct-build rustc +1.94.1 --edition 2021 -O -Ccodegen-units=1 -Clink-arg=-Wl,--threads=1 "$out/oct.rs" -o "$out/oct"
    scope oct "$out/oct"
    cat "$out/oct.log"
    python3 v2_record_test_exports.py .
    scope native-build cargo +1.94.1 build --locked --offline --release -j3 \
        -p aspis-r1-cost-probe --features r1p-check,prover,aspis --example f5h_diff --example v2_record_fixture
    scope diff "$CARGO_TARGET_DIR/release/examples/f5h_diff"
    grep 'ALL HARDENED F5H STATEMENT DIFFERENTIAL AND AIR CHECKS PASSED' "$out/diff.log"
    for kind in withdrawal transfer; do
        scope "$kind" "$CARGO_TARGET_DIR/release/examples/v2_record_fixture" "$kind"
        grep 'mutations=672/672' "$out/$kind.log"
    done
    python3 - "$out" "$here/../v2-record-evidence/v2_record_matrix_strict.json" <<'PY'
import hashlib, json, sys
from pathlib import Path
d = Path(sys.argv[1])
ref = json.loads(Path(sys.argv[2]).read_text())['cases']
matrix = json.loads((d/'f5w24_matrix.json').read_text())
elf = hashlib.sha256((d/'elf/aspis_r1_cost_probe_program.so').read_bytes()).hexdigest()
assert matrix['verifier_elf_sha256'] == elf
cases = matrix['cases']
assert len(cases) == len(ref) == 8
for r, c in zip(ref, cases):
    assert c['signed_cu_limit'] == 1299999 and c['transaction_cu'] <= 1299999 and c['replay_unchanged']
    assert all(r[k] == c[k] for k in r.keys() - {'transaction_cu', 'headroom_below_1300000'})
    print(c['case'], c['transaction_cu'], c['transaction_cu'] - r['transaction_cu'])
t = json.loads((d/'v2_record_negative.json').read_text())
assert t['verifier_elf_sha256'] == elf
assert t['all_passed'] and len(t['tests']) == 61 and all(r['passed'] for r in t['tests'])
assert (d/'v2_record_negative.log').read_text().count('state unchanged') == 55
PY
    exit
fi
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR="${V2_CHARON_TARGET:-$work/charon-target}"
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=3 RAYON_NUM_THREADS=1 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
export RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1'
{
    "$ASPIS_TOOLS_BIN/charon" version
    "$ASPIS_TOOLS_BIN/aeneas" -version
    rustc --version
    cargo --version
} >"$out/versions.txt" 2>&1
scope charon "$ASPIS_TOOLS_BIN/charon" cargo --preset aeneas --mir built --sysroot default \
    --include core::option::Option --include core::result::Result --include core::option::_::ok_or \
    --start-from "$entry" --include aspis_r1_cost_probe --include aspis_statement --include aspis_core \
    "${extra[@]}" --dest-file "$out/out.llbc" -- --manifest-path "$PWD/$manifest" \
    --locked --offline --release --lib --jobs 3 --features "$features"
sha256sum -c "$out/lock.sha256"
scope inventory python3 - "$out/out.llbc" <<'PY'
import hashlib, json, os, sys
from pathlib import Path
p = Path(sys.argv[1])
data = p.read_bytes()
doc = json.loads(data)
assert not doc['has_errors']
print(sum(f is not None for f in doc['translated']['fun_decls']), "function declarations")
del doc
print(hashlib.sha256(data).hexdigest(), p.name)
for old, new in [(str(p), 'out.llbc'), (os.getcwd(), 'source')]:
    data = data.replace(old.encode(), new.encode())
print(hashlib.sha256(data).hexdigest(), 'paths normalised')
PY
cat "$out/inventory.log"
case "$mode" in
    verifier) record=strict13 ;;
    baseline) record=v0 ;;
    prover) record=guarded ;;
esac
expected=$(awk -v key="$record" '$1 == key { print $5 }' "$here/llbc.tsv")
actual=$(awk '/paths normalised/ { print $1 }' "$out/inventory.log")
if [[ -z $expected || $actual != "$expected" ]]; then
    echo "Normalised LLBC differs from the record" >&2
    exit 1
fi
if [[ ${LLBC_ONLY:-0} == 1 ]]; then exit 0; fi
cd "$out"
flags=(-diagnose-translation -sequential -no-progress-bar)
if [[ ${DIAGNOSTIC_ONLY:-0} == 1 ]]; then
    label=diagnose
else
    label=aeneas
    flags+=(-abort-on-error)
fi
rc=0
scope "$label" "$ASPIS_TOOLS_BIN/aeneas" "${flags[@]}" \
    -max-recdepth 4096 -backend lean -namespace "$ns" -dest "$out/raw" -subdir "$ns" -split-files "$out/out.llbc" || rc=$?
if ((rc != 0)) && [[ $label != diagnose || ! -f raw/$ns/Funs.lean ]]; then exit "$rc"; fi
sha256sum raw/"$ns"/*.lean > raw.sha256
python3 "$here/inventory.py" "raw/$ns" > boundaries.txt
: "${AENEAS_LEAN:?native backends/lean with compiled objects}"
: "${LEAN_BIN:?Lean 4.36.0-rc2 executable}"
sha256sum "$AENEAS_LEAN/.lake/build/lib/lean/Aeneas.olean" | cut -d' ' -f1 >native.sha256
"$LEAN_BIN" --version | tee lean-version.txt >>versions.txt
mkdir -p "src/$ns" "lib/$ns"
lp=$out/lib:$AENEAS_LEAN/.lake/build/lib/lean
for p in "$AENEAS_LEAN"/.lake/packages/*; do lp="$lp:$p/.lake/build/lib/lean"; done
for m in TypesExternal Types FunsExternal Funs; do
    src="raw/$ns/$m.lean"
    if [[ $m == *External ]]; then src="raw/$ns/${m}_Template.lean"; fi
    if [[ $m == *External && ! -e "$src" ]]; then continue; fi
    cp "$src" "src/$ns/$m.lean"
    scope "$m" env LEAN_PATH="$lp" "$LEAN_BIN" -j1 -M7000 -DElab.async=false -DmaxErrors=100000 \
      -R src -o "lib/$ns/$m.olean" "src/$ns/$m.lean" || rc=$?
    printf '%s errors %s\n' "$m" "$(grep -c ': error' "$out/$m.log" || true)"
done
if [[ $label == aeneas && $mode != baseline ]]; then
    awk -v key="$record" 'index($2,key "/raw/")==1 {sub(/^[^/]+\//, "", $2); print $1 "  " $2}' \
        "$here/lean.sha256" >expected.sha256
    diff -u expected.sha256 raw.sha256
    boundary=boundaries.txt
    if [[ $mode == prover ]]; then boundary=guarded-boundaries.txt; fi
    diff -u "$here/$boundary" boundaries.txt
    if grep -E '^(sorry|axiom|opaque) [1-9]' boundaries.txt ||
       grep -E ': error|declaration uses .sorry.' {Types,Funs}{,External}.log; then exit 1; fi
    diff -u "$here/versions.txt" versions.txt
fi
exit "$rc"
