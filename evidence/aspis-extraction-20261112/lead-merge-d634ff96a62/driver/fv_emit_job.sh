#!/bin/bash
# Status: target not yet established.
# X7: the clean-emission check of one source tree, both on-chain programs. Runs INSIDE one fv_slot.sh scope
# (MemoryHigh 6G, MemoryMax 8G, no swap), started by fv_emit_candidate.sh. A tool record; nothing here is a proof.
# Usage: fv_emit_job.sh <tree name under W> <label>
# Steps (each timed with /usr/bin/time -v; one line per step in <run>/steps.tsv: name, exit, wall, peak RSS kB):
#   tools        tool and library hashes against the pinned values (stop on mismatch)
#   tree         cargo tree, both programs, host and SBF (resolved features)
#   emit-P       one Charon run and one Aeneas -abort-on-error run of program P (fv_emit_run.py)
#   native-P     the raw output compiled against the native library with zero edits (fv_emit_native.sh), errors listed
#   gates        (i) bodiless, (ii) completeness, (iii) reversed mutable iterator (name scan) and (iii') by type,
#                (iv) write route (name scan) and (iv') by type, (v) read before write and write order, (vi) boundary
#                grammar (planted negatives first), (vii) target_os, (viii) branch- and call-following read after write;
#                planted controls of the scans (crate, dependency, the privacy lead's control2)
#   tables, shared-function comparison, constants, MANIFEST.json
# Consolidated driver (lane Y1, 15 November; evidence/aspis-extraction-20261112/host-final/README.md has the table of
# every gate and its source). It is lane R2F's copy (W/r2f/x7/bin, round 2f final 43f80fd9d67) with lane Y1's gate (ix)
# steps added:
#   Y3:  gate (v) of both programs is Y3's sequence form against the frozen references (fv_emit_gate_writeorder_seq.py,
#        fv_emit_writeorder_ref_{pool,verifier}_3d700effcab.json, derived by Y3's y3_frozen_writes.py from 3d700effcab;
#        Y3's patches g5-pool-on-r2f and g5-verifier-on-r2f, ee564563d11); the text form, whose reference is outdated
#        since round 2d, is written to info/ for the record. Cross-program calls are not yet path steps of gate (v)
#        (a later patch of Y3's); each run says so in notes.txt.
#   R2F: gate (iv-c) is the cross-program call route (fv_emit_gate_cpiroute.py); gate
#        (viii) includes (viii'), read after call, and (viii') account-sensitive with reasons and its teeth; gate (vi)
#        includes form C with the owner element; gate (i) and the tables accept the config's cpi_read_boundaries.
#   Y1:  gate (ix) per program: g9 dropped give-back on the raw Lean with exact give-backs from the LLBC (boundary list
#        = the config's write_boundaries only: the CPI read boundaries are not exempted), g9c every rule C/D callee
#        has a row of the program's trust maps, g9e the iterator-walk rules E1-E3 on the LLBC (provisional keeps
#        printed); after the tables, g9c2 every externals.tsv row (functions and types) has a row, g9c3 every class
#        change of the maps against their previous version is in the changelog; then t9, every Y1 check on its
#        planted cases (fv_emit_gate_y1_teeth.py). The trust maps, their previous version and the changelog section
#        come from trust/TRUST-MAPS.tsv. Gate (xi) per program: borrow confinement (fv_emit_gate_borrow.py, the soundness
#        lead's O-BORROW): no mutable borrow of an account cell outside the boundary bodies; every shared borrow and
#        accessor listed with its function and handlers; on the Pool, a planted emission (BORROW_PLANT_LLBC) must add
#        exactly one mutable borrow, in the checkpoint handler.
#   Y2:  gate (x-lib), library writes for the verifier and the Pool (fv_emit_y2_libwrites/, lane Y2's gate and cases;
#        fv_emit_gate_x_libwrites.sh; its negative control, iter_mut().rev() and Cell::set, is the plant).
#   F3:  gate (x), the deposit lane decoder of round 2g (fv_emit_gate_deposit_decoder.py, tools/aspis-emission-gates/ at
#        80a44547ef4, unchanged), with its self-test and F3's planted emission (fv_emit_gate_x_deposit.sh).
# Post phase: when the run has no tree/ (a run assembled from another run's emission), the tree step runs first; the
# gates that read resolved features (iv, iv-c, vii, shared, tables) stop the run if those files are missing.
# Output root: FV_X7_ROOT (default W/x7): runs under $FV_X7_ROOT/runs/<label>, Charon target under $FV_X7_ROOT/target.
set -u
export PYTHONDONTWRITEBYTECODE=1   # Y1: a run writes nothing into the script directory
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd)
X=${FV_X7_ROOT:-$W/x7}
S=$W/$1; L=$2; O=$X/runs/$L; TG=$X/target/$L
TRUST=${FV_TRUST_ROOT:-$B/trust}
CV=$B/fv_emit_cfg_verifier.json; CP=$B/fv_emit_cfg_pool.json
PLANT_M=$W/x1b/runs/probe-m/runs/C/out.llbc     # X1b's control crate x1b_probe_m (reversed mutable iterator)
PLANT_W=$W/x1/runs/rw2b/runs/C/out.llbc         # X1's rw2b emission (lifecycle handlers borrow mutably)
test -d $S || { echo "no tree $S"; exit 2; }
PHASE=${PHASE:-all}   # all; or emit (tools, tree, Charon and Aeneas), native (the zero-edit native compile), post
                      # (gates, tables, comparison, constants, manifest): each phase in its own scope (Y1), so that
                      # each can have its own cap; emit starts a run, native and post continue it
case $PHASE in all|emit|native|post) ;; *) echo "PHASE must be all, emit, native or post"; exit 2;; esac
if [ $PHASE = all ] || [ $PHASE = emit ]; then
  test ! -e $O/steps.tsv || { echo "exists: $O"; exit 2; }
  mkdir -p $O/gates $TG
  printf 'step\texit\twall\tpeak_rss_kb\n' > $O/steps.tsv
else
  test -e $O/steps.tsv || { echo "no run at $O"; exit 2; }
  printf '%s-phase\t-\t%s\t-\n' $PHASE "$(date -u +%FT%TZ)" >> $O/steps.tsv
fi
st() {  # st <name> <cmd...>: run, log to steps/<name>.log, record exit, wall, peak
  local n=$1; shift; mkdir -p $O/steps
  /usr/bin/time -v -o $O/steps/$n.time "$@" > $O/steps/$n.log 2>&1; local rc=$?
  printf '%s\t%s\t%s\t%s\n' $n $rc "$(grep Elapsed $O/steps/$n.time | awk '{print $NF}')" "$(grep 'Maximum resident' $O/steps/$n.time | awk '{print $NF}')" >> $O/steps.tsv
  return $rc
}
# ---- tools and library
tools() {
  local C=/home/dombarker/project-offloads/codex-pc-prov-p4x-20261110/PCWH_T004_out/bin LIB=$W/x3/aeneas-src/backends/lean ok=0
  while read -r f want; do
    got=$(sha256sum $f | cut -d' ' -f1); [ "$got" = "$want" ] && v=pass || { v=FAIL; ok=1; }
    printf '%s\t%s\t%s\t%s\n' $f $got $want $v
  done <<EOT
$C/charon 57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851
$C/charon-driver 6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845
$C/aeneas 230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91
$LIB/lean-toolchain 414acabc0b69c985a83eb7015af2317f0df08f7513779d512945456f8eedfdd9
$LIB/lake-manifest.json 12fb593d2fe949112f0db995ea6648dd0a8521ed1951005839942ab084eb3364
$LIB/lakefile.lean 784d5c0d761f6d4d246c03483b60a9dd9d9a926b0c0bcba448aff4e6daf5ffac
EOT
  return $ok
}
if [ $PHASE = all ] || [ $PHASE = emit ]; then
tools > $O/tools.tsv 2>&1; rc=$?
printf 'tools\t%s\t-\t-\n' $rc >> $O/steps.tsv
[ $rc -eq 0 ] || { echo "tool or library hash mismatch"; cat $O/tools.tsv; exit 3; }
st tree bash $B/fv_emit_tree.sh $S $O/tree $TG
for P in verifier pool; do
  CF=$B/fv_emit_cfg_$P.json
  st emit-$P python3 -I $B/fv_emit_run.py $CF $S $O/$P $TG/charon
done
fi
if [ $PHASE = all ] || [ $PHASE = native ]; then
for P in verifier pool; do
  CF=$B/fv_emit_cfg_$P.json; NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $CF)
  R=$O/$P/aeneas/raw/$NS
  if [ -f $R/Funs.lean ]; then
    st native-$P bash $B/fv_emit_native.sh $R $NS $O/$P/native
    python3 -I $B/fv_emit_errs.py $O/$P/native $NS > $O/$P/native-errors.tsv
  else
    echo "no Funs.lean for $P" >> $O/steps.tsv
  fi
done
fi
if [ $PHASE = emit ] || [ $PHASE = native ]; then
  cat $O/steps.tsv
  ! awk -F'\t' 'NR>1 && $2 != "-" && $2 != "0"' $O/steps.tsv | grep -q .
  exit $?
fi
# ---- resolved features: the post phase of a run assembled from another run's emission makes tree/ first; the gates
# that read them (iv, iv-c, vii, shared, tables) stop the run if the files are missing (Y1)
if [ $PHASE = post ] && [ ! -s $O/tree/pool-host-pkgfeatures.txt ]; then mkdir -p $TG; st tree bash $B/fv_emit_tree.sh $S $O/tree $TG; fi
for f in verifier-host-pkgfeatures verifier-sbf-pkgfeatures pool-host-pkgfeatures pool-sbf-pkgfeatures; do
  test -s $O/tree/$f.txt || { echo "missing $O/tree/$f.txt: the gates that read resolved features cannot run"; exit 2; }
done
# ---- gates (each prints a final 'gate (..) ...: pass|FAIL' line)
rm -f $O/gates/*.txt $O/notes.txt   # a post phase regenerates every gate output
tcfg() {  # tcfg <program> <column>: a column of trust/TRUST-MAPS.tsv (2 maps, 3 previous maps, 4 section, 5 transition)
  awk -F'\t' -v p=$1 -v c=$2 '$1==p {print $c}' $TRUST/TRUST-MAPS.tsv
}
st r2ib-output-value sh -c "python3 -I $B/r2ib_output_value.py $O/verifier/aeneas/raw/AspisX1/Funs.lean > $O/gates/r2ib-output-value.txt" || exit 1
st r2i-sites sh -c "python3 -I $B/r2i_return_sites.py $S $O > $O/gates/r2i-sites.txt" || exit 1
for P in verifier pool; do
  CF=$B/fv_emit_cfg_$P.json; NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $CF); R=$O/$P/aeneas/raw/$NS
  st g1-$P sh -c "python3 -I $B/fv_emit_bodiless.py $R $CF > $O/gates/i-bodiless-$P.txt"
  st g2-$P sh -c "python3 -I $B/fv_emit_complete.py $O/$P/charon/out.llbc $R $CF > $O/gates/ii-complete-$P.txt"
  mkdir -p $O/info
  st g5-text-$P sh -c "python3 -I $B/fv_emit_gate_writeorder.py $CF $R > $O/info/v-writeorder-text-$P.txt"
  if [ "$P" = pool ]; then
    st r2i-cpi-teeth sh -c "python3 -I $B/r2i_cpi_teeth.py $R $O/gates/r2i-cpi-teeth > $O/gates/r2i-cpi-teeth.txt" || exit 1
    st r2i-rac-teeth sh -c "python3 -I $B/r2i_rac_teeth.py $O/pool/charon/out.llbc > $O/gates/r2i-rac-teeth.txt" || exit 1
  fi
  st g5-$P sh -c "python3 -I $B/fv_emit_gate_writeorder_seq.py $CF $R $B/fv_emit_writeorder_ref_${P}_3d700effcab.json > $O/gates/v-writeorder-seq-$P.txt"
  echo "g5 $P: calls as path steps (Y3 patch g5-calls-on-g5, 15 November)" >> $O/notes.txt
  # (ix) Y1: the boundary list is the write boundaries only (R2F's copy also listed the CPI read boundaries, which
  # would exempt a hit inside them; stricter here)
  BD=$(python3 -c "import json,sys;print(','.join(json.load(open(sys.argv[1]))['write_boundaries']))" $CF)
  st g9-$P sh -c "python3 -I $B/fv_emit_gate_backfn.py --funs $R/Funs.lean --funs-external $R/FunsExternal_Template.lean --types $R/Types.lean --types-external $R/TypesExternal_Template.lean --lib-types $B/fv_emit_gate_backfn_libtypes.tsv --llbc $O/$P/charon/out.llbc --boundary $BD --label $P --out $O/gates/ix-$P > $O/gates/ix-backfn-$P.txt"
  TM=""; for m in $(tcfg $P 2); do TM="$TM --map $TRUST/$m"; done
  st g9c-$P sh -c "python3 -I $B/fv_emit_gate_rulec_rows.py --listed $O/gates/ix-$P.listed.tsv --funs-external $R/FunsExternal_Template.lean $TM --label $P > $O/gates/ix-c-rows-$P.txt"
  st g9e-$P sh -c "python3 -I $B/fv_emit_gate_iterwalk.py $O/$P/charon/out.llbc aspis_ --keeps $B/fv_emit_gate_iterwalk_keeps.txt --label $P > $O/gates/ix-e-$P.txt"
  # (xi) borrow confinement (O-BORROW); the Pool's planted emission must add exactly one mutable borrow
  PL=""; [ $P = pool ] && PL="--plant ${BORROW_PLANT_LLBC:-$W/y1/final/plants/borrowplant-80a44547ef4/pool/charon/out.llbc} --plant-function process_pair_forest_checkpoint_with_runtime_v1"
  st g11-$P sh -c "python3 -I $B/fv_emit_gate_borrow.py $O/$P/charon/out.llbc $CF $S --label $P $PL > $O/gates/xi-borrow-$P.txt"
  # (x) deposit lane decoder (Pool)
  [ $P = pool ] && st g10-pool sh -c "bash $B/fv_emit_gate_x_deposit.sh $O $R > $O/gates/x-deposit-decoder-pool.txt"
done
sha256sum $PLANT_M $PLANT_W > $O/gates/planted-llbc.sha256
st g3 sh -c "python3 -I $B/fv_emit_gate_mutiter.py $PLANT_M $S $O/gates/iii verifier=$O/verifier/charon/out.llbc,programs/r1-cost-probe,crates/aspis-r1-cost-probe,crates/aspis-statement,crates/aspis-core pool=$O/pool/charon/out.llbc,programs/aspis-pool,crates/aspis-statement,crates/aspis-core > $O/gates/iii-mutiter-both.txt"
st g4 sh -c "python3 -I $B/fv_emit_gate_writeroute.py $PLANT_W $S $O $O/gates/iv $CV $CP > $O/gates/iv-writeroute-both.txt"
st g4c sh -c "python3 -I $B/fv_emit_gate_cpiroute.py $S $O $CP > $O/gates/iv-c-cpiroute-pool.txt"
st g6 sh -c "bash $B/fv_emit_gate_grammar.sh $S > $O/gates/vi-grammar-both.txt"
st g3t sh -c "for P in verifier pool; do python3 -I $B/fv_emit_gate_types.py iter $O/\$P/charon/out.llbc aspis_; done > $O/gates/iii-t-types-both.txt"
st g4t sh -c "python3 -I $B/fv_emit_gate_types.py state $O/verifier/charon/out.llbc aspis_ write_zero_data,write_lamports > $O/gates/iv-t-types-both.txt; python3 -I $B/fv_emit_gate_types.py state $O/pool/charon/out.llbc aspis_ write_account_data_v1 >> $O/gates/iv-t-types-both.txt"
st plant sh -c "bash $B/fv_emit_plant.sh $O/gates/plant > $O/gates/plant-table.txt"
st t5 sh -c "bash $B/fv_emit_gate_v_teeth.sh $O > $O/gates/v-teeth.txt"
st g8 sh -c "bash $B/fv_emit_gate_raw.sh $O $CV $CP > $O/gates/viii-raw-both.txt"
st r2i-rac-seen sh -c "python3 -I $B/r2i_rac_seen.py $O/gates/viii-r-pool.txt $O/pool/charon/out.llbc > $O/gates/r2i-rac-seen.txt" || exit 1
st g7 sh -c "python3 -I $B/fv_emit_gate_targetos.py $S $O $CV $CP > $O/gates/vii-targetos-both.txt"
# ---- tables, comparison, constants, manifest
st tables-verifier python3 -I $B/fv_emit_tables.py $CV $S $O
st tables-pool python3 -I $B/fv_emit_tables.py $CP $S $O
# (ix) Y1, after the tables (they write externals.tsv): C2 and C3 per program, then the Y1 teeth
for P in verifier pool; do
  TM=""; for m in $(tcfg $P 2); do TM="$TM --map $TRUST/$m"; done
  st g9c2-$P sh -c "python3 -I $B/fv_emit_gate_extmap.py --externals $O/$P/externals.tsv $TM --label $P > $O/gates/ix-c2-$P.txt"
  C3A=""; for m in $(tcfg $P 3); do C3A="$C3A --old $TRUST/$m"; done; for m in $(tcfg $P 2); do C3A="$C3A --new $TRUST/$m"; done
  SEC=$(tcfg $P 4); TRN=$(tcfg $P 5); [ "$SEC" = - ] || C3A="$C3A --section '$SEC'"; [ "$TRN" = - ] || C3A="$C3A --transition '$TRN'"
  st g9c3-$P sh -c "python3 -I $B/fv_emit_gate_changelog.py --changelog $TRUST/ASPIS-TRUST-MAP-CHANGELOG.md --program $P --externals $O/$P/externals.tsv $C3A --label $P > $O/gates/ix-c3-$P.txt"
done
st t9 sh -c "python3 -I $B/fv_emit_gate_y1_teeth.py $O $TRUST/TRUST-MAPS.tsv > $O/gates/ix-teeth.txt"
st g10l sh -c "bash $B/fv_emit_gate_x_libwrites.sh $O > $O/gates/x-libwrites.txt"
st shared sh -c "python3 -I $B/fv_emit_shared.py $S $O $CV $CP > $O/shared.tsv"
for P in verifier pool; do   # against the worker's own final emission (the config's reference_raw), for attribution
  CF=$B/fv_emit_cfg_$P.json
  read NS REF < <(python3 -c "import json,sys;c=json.load(open(sys.argv[1]));print(c['ns'], c['reference_raw'])" $CF)
  st bodycmp-$P sh -c "python3 -I $B/fv_emit_bodycmp.py $O/$P/aeneas/raw/$NS $REF > $O/$P/compare-reference.tsv"
done
[ "${SKIP_CONSTEVAL:-0}" = 1 ] || st consteval python3 -I $B/fv_emit_consteval.py $S $O $CV $TG/charon   # needs the Charon target dir
grep -h '^gate ' $O/gates/*.txt > $O/gates.txt
# every gate this driver runs must have printed its line (a step that crashed prints none)
miss=""
while IFS='|' read -r pat cnt; do
  [ -z "$pat" ] && continue
  [ $(grep -cF "$pat" $O/gates.txt) -ge $cnt ] || miss="$miss [$pat x$cnt]"
done <<'EXP'
gate (R2IB-output-value):|1
gate (R2I-sites):|1
gate (R2I-RAC coverage):|1
gate (R2I-RAC teeth):|1
gate (R2I-CPI teeth):|1
gate (i) bodiless Aspis declarations:|2
gate (ii) every function with a body|2
gate (iii) reversed mutable iterator:|1
gate (iii') Rev over a mutable iterator|2
gate (iv) account write route:|1
gate (iv') core::cell / ptr / account mutation calls|2
gate (iv-c) cross-program call route pool:|1
gate (v) read before write and write order (sequence form, frozen reference):|2
gate (v-teeth)|1
gate (vi) boundary grammar:|1
gate (vii) target_os sites:|1
gate (viii) read after write, branch- and call-following:|1
gate (viii') account-sensitive read after call, with reasons:|1
gate (ix) verifier:|1
gate (ix) pool:|1
gate (ix-C rows) verifier:|1
gate (ix-C rows) pool:|1
gate (ix-E) verifier:|1
gate (ix-E) pool:|1
gate (ix-C2 externals) verifier:|1
gate (ix-C2 externals) pool:|1
gate (ix-C3 changelog) verifier:|1
gate (ix-C3 changelog) pool:|1
gate (ix-teeth)|1
gate (x) deposit lane decoder, with its self-test and the planted emission:|1
gate (x-lib) library writes (lane Y2), verifier and Pool:|1
gate (xi) borrow confinement verifier:|1
gate (xi) borrow confinement pool:|1
EXP
echo "gate (driver) every expected gate line present: $([ -z "$miss" ] && echo pass || echo "FAIL (missing:$miss)")" >> $O/gates.txt
st manifest python3 -I $B/fv_emit_manifest.py $S $O $CV $CP
du -sh $TG > $O/target-size.txt 2>&1
[ "${KEEP_TARGET:-0}" = 1 ] || rm -rf $TG
cat $O/steps.tsv; cat $O/gates.txt; cat $O/notes.txt
! grep -q ': FAIL' $O/gates.txt
