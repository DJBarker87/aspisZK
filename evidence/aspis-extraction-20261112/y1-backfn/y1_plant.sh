#!/bin/bash
# Y1: emit the planted crate y1_plant/ with the program emissions' tool pair (Charon 454586e9, Aeneas 0d21a9ec,
# the binaries and hashes of fv_emit_run.py), one Charon run and one Aeneas -abort-on-error run per planted entry
# function, in two forms:
#   crate  Charon on y1_plant_lib itself (--mir built), --start-from crate::<fn>
#   dep    Charon on y1_plant_root with --include y1_plant_lib (the library read from optimized MIR, as the Aspis
#          library crates are read in the program emissions), --start-from crate::r_<fn>
# Charon flags as fv_emit_run.py (--preset aeneas --mir built --sysroot default, the Option/Result/ok_or includes;
# cargo --offline --release --lib; nightly-2026-09-17; overflow checks off; RUSTFLAGS -Zthreads=1). Aeneas flags as
# fv_emit_run.py (-diagnose-translation -sequential -no-progress-bar -abort-on-error -backend lean -split-files).
# Runs INSIDE one fv_slot.sh scope. Writes only under <out dir>. A tool record; nothing here is a proof.
# Usage: y1_plant.sh <plant source dir> <out dir> [<entries file name in the source dir, default entries.txt>]
set -u
SRC=$1; O=$2; EN=${3:-entries.txt}
BIN=/home/dombarker/project-offloads/codex-pc-prov-p4x-20261110/PCWH_T004_out/bin
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
cp -r $SRC $O/src
( cd $BIN && sha256sum charon charon-driver aeneas ) > $O/tools.sha256
cat > $O/tools.expected <<EOT
57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851  charon
6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845  charon-driver
230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91  aeneas
EOT
cmp -s $O/tools.sha256 $O/tools.expected || { echo "tool hash mismatch"; cat $O/tools.sha256; exit 3; }
( cd $O/src && find lib root $( [ -d $O/src/opaque ] && echo opaque ) -type f | sort | xargs sha256sum ) > $O/src.sha256
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_NET_OFFLINE=true \
  RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1' CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false RAYON_NUM_THREADS=1
unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS CHARON_TOOLCHAIN_IS_IN_PATH
printf 'form\tfunction\tcharon_exit\taeneas_exit\taeneas_errors\tfuns_sha256\n' > $O/exits.tsv
for form in crate dep; do
  if [ $form = crate ]; then M=$O/src/lib/Cargo.toml; else M=$O/src/root/Cargo.toml; fi
  while read -r fn; do
    [ -n "$fn" ] || continue
    D=$O/$form/$fn; mkdir -p $D
    if [ $form = crate ]; then S="--start-from crate::$fn"; I=""; else S="--start-from crate::r_$fn"; I="--include y1_plant_lib"; fi
    CARGO_TARGET_DIR=$O/target-$form $BIN/charon cargo --preset aeneas --mir built --sysroot default \
      --include core::option::Option --include core::result::Result --include core::option::_::ok_or $S $I \
      --dest-file $D/out.llbc -- --manifest-path $M --offline --release --lib > $D/charon.log 2>&1
    crc=$?
    arc=-; nerr=-; fs=-
    if [ $crc -eq 0 ] && [ -f $D/out.llbc ]; then
      ( cd $D && $BIN/aeneas -diagnose-translation -sequential -no-progress-bar -abort-on-error -backend lean \
          -namespace Y1P -dest $D/raw -subdir Y1P -split-files $D/out.llbc ) > $D/aeneas.log 2>&1
      arc=$?; nerr=$(grep -c '\[Error\]' $D/aeneas.log)
      [ -f $D/raw/Y1P/Funs.lean ] && fs=$(sha256sum $D/raw/Y1P/Funs.lean | cut -d' ' -f1)
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' $form $fn $crc $arc $nerr $fs >> $O/exits.tsv
  done < $O/src/$EN
done
rm -rf $O/target-crate $O/target-dep
cat $O/exits.tsv
