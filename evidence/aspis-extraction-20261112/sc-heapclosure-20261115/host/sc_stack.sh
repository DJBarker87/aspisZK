#!/bin/bash
# Stream C lane sc-heapclosure (tool record, nothing proved). Runs INSIDE one fv_slot.sh scope. Frame sizes of the three
# Pool builds from their linked, unstripped ELFs (cargo-build-sbf target directories of the lanes that built the
# released ELFs; read only, copied here), with llvm-objdump of platform-tools v1.52. First checks which strip step turns the unstripped ELF into the
# released ELF byte for byte (llvm-objcopy --strip-all / --strip-unneeded).
# Usage: sc_stack.sh <label>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; D=$W/sc-heapclosure; B=$D/bin; E=$D/elf
O=$D/runs/$1; test ! -e $O || { echo "exists: $O"; exit 2; }; mkdir -p $O
T=/home/dombarker/.cache/solana/v1.52/platform-tools/llvm/bin
declare -A SRC=([frozen]=$W/target/sbf-pool-src-frz-a [rejected]=$W/r2f/target/sbf-pool-r2f-pool-1 [head]=$W/r2f/target/sbf-pool-r2f-43f80fd9d67-pool-1)
for l in frozen rejected head; do
  U=${SRC[$l]}/sbpf-solana-solana/release/aspis_pool.so
  cp $U $O/$l-unstripped.so
  sha256sum $O/$l-unstripped.so $E/$l.so >> $O/hashes.txt
  for m in strip-all strip-unneeded; do $T/llvm-objcopy --$m $O/$l-unstripped.so $O/$l-$m.so && echo "$l $m $(sha256sum < $O/$l-$m.so | cut -d' ' -f1)" >> $O/strip-check.txt; rm -f $O/$l-$m.so; done
  python3 -I $B/sc_stack.py $T/llvm-objdump $O/$l-unstripped.so $O/frames-$l.tsv create_initialize aspis_pool > $O/frames-$l.out 2>&1; echo "$l frames exit $?"
done
