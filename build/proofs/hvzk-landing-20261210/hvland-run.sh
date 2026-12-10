#!/usr/bin/env bash
# HVZK landing run on the build host: one empty-directory replay of SELECTION-HVZK-20261210.tsv, then the axiom audit
# and its comparison with the pin-next audits.
# usage: hvland-run.sh <commit> <deadline-epoch-utc>
# Expected time: all of it in the Lean compiles of the replay (about 10,280 modules, the 9 Dec run took 2:49:44 at 5
# workers with the page gates running next to it; this run has no gates and 6 workers). Proof generation and Rust
# compilation are not part of this run. Every compile is its own systemd --user scope (MemoryHigh=6G MemoryMax=8G
# MemorySwapMax=0 TasksMax=256, set by replay_walk_pin3.py); 6 x 8 GiB = 48 GiB of the 62 GiB host, nothing else heavy.
set -uo pipefail
C=${1:?commit}; DEADLINE=${2:?deadline epoch}; O=$HOME/project-offloads; R=$O/hvland-$C; TOOLS=$O/cone-repin-20261206/scripts
cd "$R"; mkdir -p tree; [ -f tree/README.md ] || tar -xzf landing-$C.tgz -C tree
log(){ echo "$(date -u +%H:%M:%S) $*" >> "$R/RUN.log"; }
SEL=build/proofs/selection/SELECTION-HVZK-20261210.tsv
sampler(){ while [ ! -f "$R/ALL.DONE" ]; do
    echo "$(date -u +%H:%M:%S) avail_mb=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) swap_used_mb=$(awk '/SwapTotal/{t=$2}/SwapFree/{f=$2}END{print int((t-f)/1024)}' /proc/meminfo) disk_free_gib=$(df -BG --output=avail "$R" | tail -1 | tr -dc 0-9) lean=$(pgrep -c -x lean) load=$(cut -d' ' -f1 /proc/loadavg)" >> "$R/sample.log"; sleep 30; done; }
watchdog(){ while [ ! -f "$R/ALL.DONE" ]; do
    if [ "$(date -u +%s)" -ge "$DEADLINE" ]; then log "DEADLINE reached: sending TERM to the walker $(cat "$R/walker.pid" 2>/dev/null)"; kill -TERM "$(cat "$R/walker.pid")" 2>/dev/null; break; fi; sleep 20; done; }
log start
sampler & watchdog &
[ -d stage ] || python3 tree/build/proofs/release-20261208/stage_unified.py --tree tree --commit "$C" --env single --effective $SEL --out stage > stage.log 2>&1 || { log "stage FAILED"; touch ALL.DONE; exit 1; }
log "staged: $(tail -1 stage.log)"; mkdir -p stage/objects
find stage/objects -type f | head -1 | grep -q . && { log "ERROR object dir not empty"; touch ALL.DONE; exit 1; }
BUILD_DIR="$R/stage" UNIT_PREFIX=hvland MAX_WORKERS=6 DISK_FLOOR_GIB=55 /usr/bin/time -v python3 "$TOOLS/replay_walk_pin3.py" > stage/walk.outer.log 2>&1 &
echo $! > walker.pid; wait $!
log "replay: $(grep -hE 'status|total' stage/SUMMARY.txt | tr '\n' ' ')"
# axiom audit
python3 tree/build/proofs/hvzk-landing-20261210/scripts/make_hvzk_audit.py tree audit > audit.gen.log 2>&1 && bash tree/build/proofs/release-20261208/run_release_audit.sh "$R/stage" "$R/audit" > audit.log 2>&1
# axioms printed by the end-to-end and sequence-invariant modules themselves, taken from the replay stdout
mkdir -p audit/out
python3 - <<'PY' >> RUN.log 2>&1
import csv, glob, os, pathlib
R = pathlib.Path(".")
rows = {r["module"]: r for r in csv.DictReader(open("tree/build/proofs/selection/SELECTION-HVZK-20261210.tsv"), delimiter="\t")}
want = {m for m, r in rows.items() if r["tip_path"].startswith(("proofs/end-to-end/", "proofs/sequence-invariants/"))}
n = 0
for rc in sorted(glob.glob("stage/receipts/hvland-*")):
    try:
        argv = open(rc + "/argv.txt").read()
    except OSError:
        continue
    for m in want:
        if "/" + m.replace(".", "/") + ".olean" in argv:
            if open(rc + "/exit").read().strip() == "0":
                pathlib.Path("audit/out/MOD_" + m + ".out").write_text(open(rc + "/stdout.log", errors="replace").read()); n += 1
print("module-embedded axiom outputs:", n)
PY
log "audit: $(awk -F'\t' 'NR>1 && $2!=0' audit/AUDITS.tsv | wc -l) nonzero exits, $(grep -c True audit/AUDITS.tsv) sorryAx files"
python3 tree/build/proofs/pin-next-20261209/axdiff.py tree/build/proofs/pin-next-20261209/audits/out audit/out > AXIOM-DIFF.tsv 2> axdiff.log; log "axdiff: $(tail -2 axdiff.log | tr '\n' ' ')"
touch REPLAY-AUDIT.DONE ALL.DONE; log end
