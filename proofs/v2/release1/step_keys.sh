#!/usr/bin/env bash
# Compiles docs/v2-128/keysproof/*.lean (the wallet key-release proofs) in package keys12 over the unified cone
# objects, then checks the printed axioms.  Run in the directory of clientproof10/check.sh, after unify_build.
source "$(dirname "$0")/common.sh"
[[ -f axioms-unify10.tsv && -d proof10/lib ]]
mkdir -p keys12/src/keysproof keys12/lib keys12/logs
echo 'name = "keys12"' > keys12/lakefile.toml
: > keys12/modules.txt
for m in KeyTreeModel KeyTreePrf KeyTreeBound PrivacyTree RealWalletTree; do
  cp "$V2/keysproof/$m.lean" "keys12/src/keysproof/$m.lean"
  echo "keysproof.$m" >> keys12/modules.txt
done
IMP=""
for p in complete10 link10 proof10 proof9 proof8 proof6 proof5 proof4 proof3 proof client local join10 arith10 main_cone10 pin5_vref10 vref10 pin5_above10 bal10 pin5_below10 main_clean10 ext10; do
  IMP="$IMP:$PWD/$p/lib"
done
IMP="${IMP#:}:$PIN5_BASE/lib:$PWD/cone_lib"
python3 -B "$V2/release1/build_modules.py" keys12 "$IMP:$LP_TAIL" keys12/modules.txt --workers 1
python3 -B "$V2/keysproof/audit_keys.py" keys12/logs keys12/axioms-keys.tsv axioms-unify10.tsv
