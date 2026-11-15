#!/bin/bash
# Y2 clean-emission gate (x): positive tests of the translator library's mutable-borrow definitions. A tool record;
# nothing here is a proof.
#
# For every definition of the translator's Lean library (Aeneas 0d21a9ec) that the emissions reach and that takes or
# yields a mutable borrow, a small Rust function writes through it the way the Aspis code does (rust/y2_pos); the
# function is emitted with the same tool pair and flags as the programs (Charon 454586e9 --preset aeneas --mir built,
# overflow checks off, the Option/Result includes; Aeneas -abort-on-error -max-recdepth 4096), in the crate form (built
# MIR) and in the dependency form (optimized MIR, as the program emissions read the Aspis library crates); the raw
# output is compiled against the native library with zero edits (W/x7/bin/fv_emit_native.sh, unchanged); each case is
# evaluated in Lean by #eval on its input and compared with the Rust function's result on the same input (release
# build). Negative control: rust/y2_neg (Rev over IterMut, a shape this pair translates with the write lost). Shapes
# named by the specification that the Aspis code does not use, or uses only in the prover's failing functions, are
# in rust/y2_explore (Aeneas without -abort-on-error; outcome recorded, not a pass condition). The inventory
# (y2_inventory.py) is rerun on the three emissions named in emissions.tsv and every row the code uses must be covered
# by a case or listed with a reason (y2_coverage.py).
#
# Runs INSIDE one fv_slot.sh scope (MemoryHigh 6G, MemoryMax 8G, no swap).
# Usage: fv_emit_gate_libwrites.sh <copy of the y2-libwrites directory> <label>
# Output: W/y2/runs/<label>/ (steps.tsv, rust.out, <form>/{charon,aeneas,native,test.log}, table.tsv, gate.txt,
#         inventory/, coverage.tsv). Exit 0 iff every positive case is equal in both forms, the negative control
#         differs (or is reported as not evaluable, see gate.txt), and coverage passes.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
SRC=$(cd $1 && pwd); L=$2; O=${Y2_RUN_DIR:-$W/y2/runs/$L}   # Y1 (consolidated X7 driver): run directory as a parameter
NAT=${Y2_NATIVE_SH:-$W/x7/bin/fv_emit_native.sh}   # Y1: the native-compile script as a parameter (default unchanged)
BIN=/home/dombarker/project-offloads/codex-pc-prov-p4x-20261110/PCWH_T004_out/bin
LIB=$W/x3/aeneas-src/backends/lean
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O; cp -r $SRC $O/src; S=$O/src
printf 'step\texit\twall\tpeak_rss_kb\n' > $O/steps.tsv
st() {  # st <name> <cmd...>
  local n=$1; shift; mkdir -p $O/steps
  /usr/bin/time -v -o $O/steps/$n.time "$@" > $O/steps/$n.log 2>&1; local rc=$?
  printf '%s\t%s\t%s\t%s\n' $n $rc "$(grep Elapsed $O/steps/$n.time | awk '{print $NF}')" "$(grep 'Maximum resident' $O/steps/$n.time | awk '{print $NF}')" >> $O/steps.tsv
  return $rc
}
# ---- tools and library, by hash (the values of fv_emit_job.sh)
ok=0
while read -r f want; do
  got=$(sha256sum $f | cut -d' ' -f1); [ "$got" = "$want" ] && v=pass || { v=FAIL; ok=1; }
  printf '%s\t%s\t%s\n' $f $got $v
done > $O/tools.tsv <<EOT
$BIN/charon 57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851
$BIN/charon-driver 6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845
$BIN/aeneas 230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91
$LIB/lean-toolchain 414acabc0b69c985a83eb7015af2317f0df08f7513779d512945456f8eedfdd9
$LIB/lake-manifest.json 12fb593d2fe949112f0db995ea6648dd0a8521ed1951005839942ab084eb3364
$LIB/lakefile.lean 784d5c0d761f6d4d246c03483b60a9dd9d9a926b0c0bcba448aff4e6daf5ffac
EOT
printf 'tools\t%s\t-\t-\n' $ok >> $O/steps.tsv
[ $ok -eq 0 ] || { echo "tool or library hash mismatch"; cat $O/tools.tsv; exit 3; }
# ---- generated files (Rust printer, dependency root, Lean test files)
st gen python3 -I $S/y2_gen.py $S $O/lean
( cd $S && find rust y2_cases.tsv emissions.tsv *.py *.sh -type f 2>/dev/null | grep -v '/target/' | sort | xargs sha256sum ) > $O/inputs.sha256
# ---- environment of the program runs (fv_emit_run.py): toolchain, single-threaded rustc, overflow checks off
E="env -u RUSTFLAGS -u RUSTC_WRAPPER -u CARGO_ENCODED_RUSTFLAGS PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 RAYON_NUM_THREADS=1 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=2 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false"
RF='-Zthreads=1 -C link-arg=-Wl,--threads=1'
INC="--include core::option::Option --include core::result::Result --include core::option::_::ok_or"
# ---- the Rust result (release, overflow checks off)
st rust sh -c "cd $S/rust/y2_rust && $E RUSTFLAGS='$RF' CARGO_TARGET_DIR=$O/target-rust cargo run --release --offline > $O/rust.out"
# ---- emissions. emit <form> <tag> <crate dir> <namespace> <abort flag or ""> <lean test file> <charon start flags...>
#      writes $O/<form>/<tag>/{out.llbc,aeneas/,native/,test.log}; returns 0 iff Charon, Aeneas and the zero-edit native
#      compile succeed (the test log is read by y2_compare.py)
LPB=$LIB/.lake/build/lib/lean
for p in $LIB/.lake/packages/*; do LPB=$LPB:$p/.lake/build/lib/lean; done
emit() {
  local F=$1 T=$2 DIR=$3 NS=$4 AB=$5 TF=$6; shift 6
  local D=$O/$F/$T rc=0
  mkdir -p $D/aeneas
  st charon-$F-$T sh -c "cd $S/rust/$DIR && $E RUSTFLAGS='$RF' CARGO_TARGET_DIR=$O/target-$F $BIN/charon cargo --preset aeneas --mir built --sysroot default $INC $* --dest-file $D/out.llbc -- --release --lib --offline > $D/charon.log 2>&1" || rc=1
  [ -f $D/out.llbc ] || return 1
  st aeneas-$F-$T sh -c "cd $D/aeneas && $BIN/aeneas -diagnose-translation -sequential -no-progress-bar $AB -max-recdepth 4096 -backend lean -namespace $NS -dest $D/aeneas/raw -subdir $NS -split-files $D/out.llbc > $D/aeneas/aeneas.log 2>&1" || rc=1
  sed 's/\x1b\[[0-9;]*m//g' $D/aeneas/aeneas.log | grep -a -A2 '^\[Error\]' | grep -av '^Called from' > $D/aeneas/errors.txt
  [ -f $D/aeneas/raw/$NS/Funs.lean ] || return 1
  st native-$F-$T bash $NAT $D/aeneas/raw/$NS $NS $D/native
  grep -q ' errors [1-9]' $D/native/exit.txt && rc=1
  grep -qv ' 0 errors 0 ' $D/native/exit.txt && rc=1
  st test-$F-$T sh -c "cd $O/lean && env PATH=/usr/bin:/bin LEAN_PATH=$D/native/out:$LPB timeout 1800 $TCD/bin/lean -j1 -M7000 -DmaxErrors=100000 $O/lean/$TF > $D/test.log 2>&1"
  return $rc
}
fns() { grep -o 'pub fn [a-z0-9_]*' $S/rust/$1/src/lib.rs | awk '{print $3}'; }
# positive cases: the whole crate in one emission (the condition of the gate); if any step fails, one emission per
# function as well, to isolate the failing ones (the table then says which emission each result comes from)
emit pos-crate whole y2_pos AspisY2Pos -abort-on-error pos-crate.lean || {
  for f in $(fns y2_pos); do emit pos-crate fn-$f y2_pos AspisY2Pos -abort-on-error pos-crate__$f.lean --start-from crate::$f; done; }
emit pos-dep whole y2_root AspisY2Dep -abort-on-error pos-dep.lean --start-from crate::root_all --include y2_pos || {
  for f in $(fns y2_pos); do emit pos-dep fn-$f y2_root AspisY2Dep -abort-on-error pos-dep__$f.lean --start-from crate::root_$f --include y2_pos; done; }
# negative control and exploratory shapes: one emission per function (a shape that fails must not hide the others);
# the exploratory ones without -abort-on-error
for f in $(fns y2_neg); do emit neg fn-$f y2_neg AspisY2Neg -abort-on-error neg__$f.lean --start-from crate::$f; done
for f in $(fns y2_explore); do emit explore fn-$f y2_explore AspisY2Explore "" explore__$f.lean --start-from crate::$f; done
# negative control, evaluation fixture (README): for an emission of y2_neg whose bodiless declarations are std
# externals with no library definition (Cell), the templates with those axioms replaced by the definitions of
# y2_neg_fixture.py; the emitted Types.lean and Funs.lean are byte-copied and unchanged
for f in $(fns y2_neg); do
  R=$O/neg/fn-$f/aeneas/raw/AspisY2Neg; [ -f $R/Funs.lean ] || continue
  grep -q '^axiom' $R/FunsExternal_Template.lean $R/TypesExternal_Template.lean 2>/dev/null || continue
  D=$O/negfix/fn-$f; mkdir -p $D
  st negfix-$f sh -c "python3 -I $S/y2_neg_fixture.py $R $D/raw > $D/fixture.log 2>&1 && bash $NAT $D/raw AspisY2Neg $D/native"
  st test-negfix-$f sh -c "cd $O/lean && env PATH=/usr/bin:/bin LEAN_PATH=$D/native/out:$LPB timeout 1800 $TCD/bin/lean -j1 -M7000 -DmaxErrors=100000 $O/lean/neg__$f.lean > $D/test.log 2>&1"
done
# ---- inventory on the three emissions and coverage
st inventory sh -c "python3 -I $S/y2_inventory_all.py $S/emissions.tsv $LIB $O/inventory > $O/inventory.log 2>&1"
st compare sh -c "python3 -I $S/y2_compare.py $O > $O/gate.txt"
cat $O/steps.tsv; cat $O/gate.txt
grep -q '^gate (x) .*: pass' $O/gate.txt
