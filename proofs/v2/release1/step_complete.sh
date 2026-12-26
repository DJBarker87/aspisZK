#!/usr/bin/env bash
# Compiles the completeness chain docs/v2-128/complete/*.lean (RetryBound and FreshComplete were compiled in
# complete10 by clientproof10/check.sh from the same files) in package fix11 over the unified cone objects,
# then checks the axioms of AuditComplete11.  Run in the directory of clientproof10/check.sh.
source "$(dirname "$0")/common.sh"
[[ -f axioms-unify10.tsv && -d complete10/lib ]]
mkdir -p fix11/src fix11/lib fix11/logs
echo 'name = "fix11"' > fix11/lakefile.toml
: > fix11/modules.txt
for f in "$V2"/complete/*.lean; do
  m=$(basename "$f" .lean)
  case $m in RetryBound|FreshComplete) continue ;; esac
  cp "$f" "fix11/src/$m.lean"
  echo "$m" >> fix11/modules.txt
done
wc -l fix11/modules.txt
IMP=""
for p in complete10 link10 proof10 proof9 proof8 proof6 proof5 proof4 proof3 proof client local join10 arith10 main_cone10 pin5_vref10 vref10 pin5_above10 bal10 pin5_below10 main_clean10 ext10; do
  IMP="$IMP:$PWD/$p/lib"
done
IMP="${IMP#:}:$PIN5_BASE/lib:$PWD/cone_lib"
python3 -B "$V2/release1/build_modules.py" fix11 "$IMP:$LP_TAIL" fix11/modules.txt --workers 1
python3 -B "$V2/complete/audit_complete11.py" fix11/logs/AuditComplete11.log axioms-unify10.tsv fix11/axioms-audit11.tsv
diff fix11/axioms-audit11.tsv "$V2/complete/axioms-audit11.tsv" > fix11/axioms-audit11.diff || echo "AuditComplete11 table differs from the committed complete/axioms-audit11.tsv (see fix11/axioms-audit11.diff)"
