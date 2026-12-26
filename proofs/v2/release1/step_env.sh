#!/usr/bin/env bash
# Checks the inputs of the replay and records the source revision and the dependency fingerprints.
source "$(dirname "$0")/common.sh"
[[ -z $(git -C "$REPO" status --porcelain) ]] || { echo "REPO is not a clean checkout" >&2; exit 1; }
git -C "$REPO" rev-parse HEAD | tee "$WORK/source-revision.txt"
lean --version | tee "$WORK/lean-version.txt"
grep -q 'version 4.36.0-rc2' "$WORK/lean-version.txt"
grep -q 'b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a' "$WORK/lean-version.txt"
# the raw Aeneas translations: all twelve files against the pin record
(cd "$RAW" && while read -r sha path; do
   part=$(basename "$(dirname "$path")"); file=$(basename "$path")
   echo "$sha  $part/$file"
 done < "$V2/pin18/pin18-raw-lean.sha256" | sha256sum -c -)
# dependency packages that are read, not rebuilt: record what they contain
{
  echo "bchlink_lib_modules	$(find "$BCHLINK_LIB" -name '*.olean' | wc -l)"
  echo "bchlink_lib_names_sha256	$(cd "$BCHLINK_LIB" && find . -name '*.olean' | sort | sha256sum | cut -d' ' -f1)"
  echo "aeneas_lean_head	$(git -C "$AENEAS_LEAN" rev-parse HEAD 2>/dev/null || echo unknown)"
  echo "aeneas_lean_oleans	$(find "$AENEAS_LEAN/.lake/build/lib/lean" -name '*.olean' | wc -l)"
  for p in "$AENEAS_LEAN"/.lake/packages/*; do
    echo "package_$(basename "$p")	$(find "$p/.lake/build/lib/lean" -name '*.olean' 2>/dev/null | wc -l)"
  done
  echo "nproc	$(nproc)"
  echo "mem_total_kib	$(awk '/MemTotal/{print $2}' /proc/meminfo)"
} | tee "$WORK/dependencies.tsv"
systemd-run --user --scope -q -p MemoryMax=1G -p MemorySwapMax=0 true
