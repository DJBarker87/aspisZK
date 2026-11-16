#!/bin/bash
# Status: target not yet established. Lead (zk-73), 16 November 2026. Checks (a), (b), (c) of a client candidate on
# top of the merge d634ff96a62, run on the build host (not itself in a scope; every heavy step is its own fv_slot
# scope). The candidate tree must already exist: git archive <commit> crates programs tools Cargo.toml Cargo.lock |
# ssh host 'bash W/fv_frz_tree.sh lead/src-cand-<short> <commit>'.
#   (a) check_a_spans.py: every emitted item span of the merge emission has identical whole lines in the candidate;
#   (b) the five ELFs (measurement and deployable verifier, Pool, upload, registry) equal the merge's;
#   (c) a fresh X7 emission of the candidate with the trust root of record; all eight raw Lean files, both externals
#       and rows tables equal the merge run's, and its gate summary is the same set of lines.
# v2 (16 Nov): rows via rows_cmp.py with the allow file; stack report recorded as information.
# Usage: lead_cand_checks.sh <short commit>      Output: W/lead/candchecks-<short>/summary.txt (written as it goes)
set -u
W=/home/dombarker/project-offloads/future-version-20261111
C=$1; S=lead/src-cand-$C; L=cand-$C; OUT=$W/lead/candchecks-$C
REF=$W/lead/src-merge-d634ff96a62; RUN=$W/x7/runs/d634ff96a62; TRUST=$W/lead/trust-recheck-d634ff96a62/trust
# CMP_ONLY=<label of an existing run under W/x7/runs>: skip (a), (b) and the emission; only compare (a test of (c)).
if [ -n "${CMP_ONLY:-}" ]; then S=${CMP_TREE:-lead/src-merge-d634ff96a62}; L=$CMP_ONLY; OUT=$W/lead/candchecks-cmptest-$CMP_ONLY-$C; fi
# CMP_TREE=<tree under W> (with CMP_ONLY): the source tree of that run, for the rows comparison (v2).
test -d $W/$S || { echo "no tree $W/$S"; exit 2; }
test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT; SUM=$OUT/summary.txt
echo "Status: target not yet established. Candidate $(cat $W/$S/FROZEN_COMMIT), archive $(cat $W/$S/FROZEN_ARCHIVE_SHA256)" > $SUM
if [ -z "${CMP_ONLY:-}" ]; then
# (a)
# ALLOW=<tsv> passes the listed exceptions (exact line texts) to check (a)
FV_CAP_G=2 bash $W/fv_slot.sh LEAD-$L-checka-1 900 python3 -I $W/lead/check_a_spans.py ${ALLOW:+--allow $ALLOW} $REF $W/$S $OUT/check-a.tsv \
  $RUN/verifier/charon/out.llbc $RUN/pool/charon/out.llbc
ra=$?; cp $W/receipts/LEAD-$L-checka-1/stdout.log $OUT/check-a.txt
echo "(a) exit $ra: $(grep '^spans' $OUT/check-a.txt)" >> $SUM
# (b)
declare -A EXP=([meas]=6d0b85c5bb502d86264b6092a17b0e0114169a4159369ae8ef1b420b1abf5806
  [deploy]=ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9
  [pool]=ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e
  [upload]=9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874
  [registry]=7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab)
P37=37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt; P4h=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1; REG=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q
rb=0
for k in meas deploy pool upload registry; do
  A=LEAD-$L-$k-1
  case $k in
    meas)     FV_CAP_G=4 bash $W/fv_slot.sh $A 3600 bash $W/fv_frz_build.sh $A $S aspis $P37 $REG; so=$W/out/$A/so.sha256;;
    deploy)   FV_CAP_G=4 bash $W/fv_slot.sh $A 3600 bash $W/fv_frz_build.sh $A $S aspis $P4h $REG; so=$W/out/$A/so.sha256;;
    pool)     FV_CAP_G=4 bash $W/fv_slot.sh $A 3600 bash $W/fv_pool_build.sh $A $S; so=$W/out/$A/so.sha256;;
    upload)   FV_CAP_G=4 bash $W/fv_slot.sh $A 3600 bash $W/lead/lead_prog_build.sh $A $S aspis-upload; so=$W/lead/out/$A/so.sha256;;
    registry) FV_CAP_G=4 bash $W/fv_slot.sh $A 3600 bash $W/lead/lead_prog_build.sh $A $S aspis-registry; so=$W/lead/out/$A/so.sha256;;
  esac
  got=$(cut -d' ' -f1 $so 2>/dev/null | head -1)
  if [ "$got" = "${EXP[$k]}" ]; then echo "(b) $k $got equal" >> $SUM; else echo "(b) $k got '$got' expected ${EXP[$k]} DIFFERS" >> $SUM; rb=1; fi
done
rm -rf $W/target/sbf-frz-lead/src-cand-$C-* $W/target/sbf-pool-lead/src-cand-$C 2>/dev/null
echo "(b) exit $rb" >> $SUM
# (c)
env FV_TRUST_ROOT=$TRUST bash $W/x7/bin/fv_emit_candidate.sh $S $L --ref frz-3d700effcabe > $OUT/driver.log 2>&1
rd=$?
else ra=0; rb=0; rd=0; echo "CMP_ONLY test against run $L" >> $SUM; fi
M=$W/x7/runs/$L; rc=$rd
echo "(c) driver exit $rd (status $(cat $M.status 2>/dev/null))" >> $SUM
for f in verifier/aeneas/raw/AspisX1/{Funs,Types,FunsExternal_Template,TypesExternal_Template}.lean \
         pool/aeneas/raw/AspisX2/{Funs,Types,FunsExternal_Template,TypesExternal_Template}.lean \
         verifier/externals.tsv pool/externals.tsv; do
  a=$(sha256sum < $RUN/$f | cut -c1-64); b=$(sha256sum < $M/$f 2>/dev/null | cut -c1-64)
  if [ "$a" = "$b" ]; then echo "(c) $f equal $a" >> $SUM; else echo "(c) $f DIFFERS merge $a cand $b" >> $SUM; rc=1; fi
done
n() { sed -e "s#$W/x7/runs/[^/ ]*#RUN#g" -e "s#$W/lead/src-[^/ ]*#TREE#g" -e "s#$W/x7/bin#BIN#g" "$1" | LC_ALL=C sort; }
# rows (16 Nov, v2): rows.tsv carries each item's source_sha256, so a listed source line moves that row's hash. rows_cmp.py
# allows exactly that (hash recomputed from both trees), with plants; every other column and row must be equal.
for p in verifier pool; do
  python3 -I $W/lead/rows_cmp.py ${ALLOW:-$W/lead/allow/none.tsv} $REF $W/$S $RUN/$p/rows.tsv $M/$p/rows.tsv > $OUT/rows-cmp-$p.txt 2>&1
  r=$?; if [ $r -eq 0 ]; then echo "(c) $p rows: $(grep '^rows' $OUT/rows-cmp-$p.txt)" >> $SUM; else echo "(c) $p rows DIFFER (rows_cmp exit $r, rows-cmp-$p.txt)" >> $SUM; rc=1; fi
done
if cmp -s $RUN/stack-compare.tsv $M/stack-compare.tsv; then echo "(c) info: stack report equal to the merge run's" >> $SUM; else echo "(c) info: stack report differs from the merge run's (stack-compare.tsv; compiler diagnostics, compare with the ELFs of (b))" >> $SUM; cp $M/stack-compare.tsv $OUT/stack-compare.tsv; fi
if diff <(n $RUN/gates.txt) <(n $M/gates.txt) > $OUT/gates.diff; then echo "(c) gate summary: same set of lines as the merge run ($(grep -c ': pass' $M/gates.txt) pass lines)" >> $SUM; else echo "(c) gate summary DIFFERS (gates.diff)" >> $SUM; rc=1; fi
echo "(c) exit $rc" >> $SUM
echo "DONE a=$ra b=$rb c=$rc" >> $SUM
exit $(( ra || rb || rc ))
