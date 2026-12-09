#!/usr/bin/env bash
# pin-next landing run on the build host: (A) empty-directory replay + audit + axiom diff, (B) fresh-tree gates, in parallel.
set -uo pipefail
C=${1:?commit}; O=$HOME/project-offloads; R=$O/pnland-$C; TOOLS=$O/cone-repin-20261206/scripts
cd "$R"; mkdir -p tree; [ -f tree/README.md ] || tar -xzf landing-$C.tgz -C tree
log(){ echo "$(date -u +%H:%M:%S) $*" >> "$R/RUN.log"; }
gates(){
  mkdir -p gates; cp tree/build/proofs/release-20261208/landing_gates.sh gates/lg.sh 2>/dev/null || cp landing_gates.sh gates/lg.sh
  sed -i 's/daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085/31ad377c21a8e5451a241cd288657af06d7d555c79592ebf338cb05b43529cba/; s/c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3/449632ce/' gates/lg.sh
  ASPIS_TOOLS_BIN=$O/emission-gate-20261206/fresh-tools-run/build/bin CARGO_BUILD_JOBS=4 bash gates/lg.sh "$C" "$R/landing-$C.tgz" "$R/gates/work" > gates/gates.log 2>&1; echo "exit $?" >> gates/gates.log
  # v0 binaries must equal the adversarial-gate finals
  for p in "aspis_r1_cost_probe_program.so 66159f41b2627a97801a92c07a221c2f2a6649948c7e5ded1ee1fe88cc3932c1" "aspis_pool.so 7066b08864b7f9007debc0c9cef5956b9ef27e32d32d8e6c0a9470196d26fa98" "aspis_registry.so 5e128d77cfe82e82bc7d7a09b1ef8663a0060a8a073fa0c3e05eecda9661bd04" "aspis_upload.so 9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874"; do
    set -- $p; h=$(sha256sum gates/work/so-v0/$1 2>/dev/null | cut -d' ' -f1); [ "$h" = "$2" ] && echo "adv-binary $1 PASS" || echo "adv-binary $1 FAIL $h"; done >> gates/gates.log
  grep -oE "[0-9a-f]{64}  .*_bg.wasm|wasm[^ ]* [0-9a-f]{64}" gates/work/page.log | head -3 >> gates/gates.log
  log "gates done: $(grep -c ' PASS' gates/gates.log) PASS, $(grep -c ' FAIL' gates/gates.log) FAIL"; touch gates/DONE
}
replay(){
  [ -d stage ] || python3 stage_unified.py --tree tree --commit "$C" --env single --effective build/proofs/selection/SELECTION-PIN-NEXT.tsv --out stage > stage.log 2>&1 || { log "stage FAILED"; return 1; }
  log "staged: $(tail -1 stage.log)"; mkdir -p stage/objects
  BUILD_DIR="$R/stage" UNIT_PREFIX=pnland MAX_WORKERS=5 DISK_FLOOR_GIB=60 /usr/bin/time -v python3 "$TOOLS/replay_walk_pin3.py" > stage/walk.outer.log 2>&1
  log "replay: $(grep -hE 'status|total' stage/SUMMARY.txt | tr '\n' ' ')"
  python3 make_pn_audit.py tree audit > audit.gen.log 2>&1 && bash run_release_audit.sh "$R/stage" "$R/audit" > audit.log 2>&1
  log "audit: $(awk -F'\t' 'NR>1 && $2!=0' audit/AUDITS.tsv | wc -l) nonzero exits, $(grep -c True audit/AUDITS.tsv) sorryAx files"
  python3 axdiff.py "$O/release-replay-09914f3f685/relaudit/out" audit/out > AXIOM-DIFF.tsv 2> axdiff.log; log "axdiff: $(tail -1 axdiff.log)"; touch REPLAY-AUDIT.DONE
}
log start; gates & replay; wait; log end; touch ALL.DONE
