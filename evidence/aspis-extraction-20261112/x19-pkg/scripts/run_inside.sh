#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
# Run ONLY through fv_slot.sh. Usage: run_inside.sh W OUT
# OUT and scratch OUT-work must be fresh directories under W/x19.
set -eu
W=$1; OUT=$2; S=$(cd "$(dirname "$0")" && pwd)
case "$OUT" in "$W"/x19/*) ;; *) echo 'output must be under W/x19'; exit 2;; esac
[ ! -e "$OUT" ] && [ ! -e "$OUT-work" ] || exit 2
mkdir "$OUT-work"
sha256sum "$S"/* > "$OUT-work/scripts.sha256"
finish() {
 rc=$?
 echo "$rc" > "$OUT-work/driver.exit"
 if [ -d "$OUT" ]; then
  (cd "$OUT" && find . -type f ! -name final.sha256 -print0 | sort -z | xargs -0 sha256sum) > "$OUT/final.sha256"
 fi
 sha256sum -c "$OUT-work/scripts.sha256" > "$OUT-work/scripts-check.txt" || exit 2
 exit "$rc"
}
trap finish EXIT
python3 "$S/rule2.py" "$W" "$OUT-work/rule2"
bash "$S/rule2.sh" "$OUT-work/rule2"
# Must retain both registrations, including their distinct full Lean names.
for NS in AspisX1 AspisX2; do
 grep -F "TYPE-REG solana_pubkey::Pubkey some ($NS.solana_pubkey.Pubkey)" "$OUT-work/rule2/JointProbe.log"
 grep -F "FUN-REG solana_pubkey::{solana_pubkey::Pubkey}::new_from_array some ($NS.solana_pubkey.Pubkey.new_from_array)" "$OUT-work/rule2/JointProbe.log"
done
python3 "$S/dump.py" "$W" "$OUT-work/dump"
bash "$S/dump.sh" "$OUT-work/dump"
python3 "$S/package.py" "$W" "$OUT" "$OUT-work/dump"
python3 "$S/smoke.py" "$OUT"
bash "$S/native.sh" "$OUT"
# Recompute against the same separately elaborated type audit after native runs.
python3 - "$W" "$OUT" "$OUT-work/dump" "$S" <<'PY'
import pathlib,sys
sys.path.insert(0,sys.argv[4])
import package
w,out,dump=map(pathlib.Path,sys.argv[1:4])
data,inputs=package.load(w,dump); shared,_=package.decide(data)
print(package.gates(data,shared,out))
assert all(package.sha(pathlib.Path(p).read_bytes())==h for p,h in inputs.items())
with (out/'final.sha256').open('w') as f:
 for p in sorted(out.rglob('*')):
  if p.is_file() and p.name!='final.sha256': f.write(package.sha(p.read_bytes())+'  '+str(p.relative_to(out))+'\n')
PY
