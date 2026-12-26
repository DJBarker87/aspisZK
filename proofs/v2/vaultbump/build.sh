#!/usr/bin/env bash
# In a fresh sibling of the prepared PIN-6 workspace, with src6, src6n and harness copies.
set -euo pipefail
p=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
echo "2c2b7611172d706a5e64b58918baec9a5bcc8efc647e6ef083734774173dd0fe  $p/sbf_build.sh" | sha256sum -c -
for tree in src6 src6n harness; do
    python3 -B "$here/candidate.py" "$tree" >"$tree.sha256"
    cmp src6.sha256 "$tree.sha256"
done
# Keep outputs, including any generated program keys. Reuse the isolated target.
sed -e 's/; rm -rf .*; mkdir -p/; mkdir -p/' -e '/^rm /d' -e 's/-j 3/-j 2/' \
    -e 's/-f "%e/-f "%x %e/' "$p/sbf_build.sh" >sbf.sh
bash sbf.sh . src6 candidate pool
bash sbf.sh . src6n candidate verifier fat 1 2
cp out/candidate/{pool,verifier}/*.so elf/
