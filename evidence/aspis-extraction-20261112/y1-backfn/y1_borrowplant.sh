#!/bin/bash
# Y1, plant of gate (xi) borrow confinement: a copy of the 80a44547ef4 tree with one mutable borrow of an account's data
# inside the checkpoint handler body, outside every boundary (`let _ = checkpoint.try_borrow_mut_data()?;` after
# pair_forest.rs:3523, `let checkpoint = &accounts[FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX];`), emitted with the
# consolidated driver's own runner and Pool config (fv_emit_run.py, fv_emit_cfg_pool.json in W/y1/final-bin), its own
# cargo target directory (deleted after), then gate (xi) on the planted LLBC alone. Runs INSIDE one fv_slot.sh scope;
# writes only under W/y1/final/plants. Usage: y1_borrowplant.sh
set -u
W=/home/dombarker/project-offloads/future-version-20261111; B=$W/y1/final-bin; P=$W/y1/final/plants
T=$P/src-80a44547ef4-borrowplant; O=$P/borrowplant-80a44547ef4; TG=$W/y1/final/target/borrowplant-80a44547ef4
test ! -e $T && test ! -e $O || { echo "exists"; exit 2; }
mkdir -p $P $O; cp -a $W/y1/final/src-80a44547ef4 $T
F=$T/programs/aspis-pool/src/pair_forest.rs
L=$(sed -n 3523p $F); [ "$L" = "    let checkpoint = &accounts[FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX];" ] || { echo "line 3523 is not the expected text: $L"; exit 3; }
sed -i '3523a\    let _ = checkpoint.try_borrow_mut_data()?;' $F
diff -u $W/y1/final/src-80a44547ef4/programs/aspis-pool/src/pair_forest.rs $F > $O/plant.diff
sha256sum $F $B/fv_emit_run.py $B/fv_emit_cfg_pool.json $B/fv_emit_gate_borrow.py > $O/inputs.sha256
python3 -I $B/fv_emit_run.py $B/fv_emit_cfg_pool.json $T $O/pool $TG > $O/emit.log 2>&1; echo "emit exit $?"
rm -rf $TG
sha256sum $O/pool/charon/out.llbc >> $O/inputs.sha256
python3 -I $B/fv_emit_gate_borrow.py $O/pool/charon/out.llbc $B/fv_emit_cfg_pool.json $T --label planted-pool > $O/borrow-planted.txt 2>&1
grep -E '^MUTABLE|^gate' $O/borrow-planted.txt
cat $O/plant.diff
