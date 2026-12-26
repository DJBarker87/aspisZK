#!/usr/bin/env bash
# Supply a prepared PIN-6 workspace and the repository's pin20 directory.
set -euo pipefail
p=$(realpath "$1")
r13=$(realpath "$2")
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "$(dirname "$p")/vaultbump.XXXXXXXX")
cd "$work"
mkdir elf logs evidence client
cp -a --reflink=auto "$p"/{src6,src6n,harness,harness-target,cache6} .
cp "$p"/elf-aux/{bad_ret_verifier,spl_noop}.so elf/
cp -a "$p/res/rec/neg/f5h-neg-cache" evidence/
cp -a "$p/res/N/matrix-cache" matrix-cache
bash "$here/build.sh" "$p"
cmp src6.sha256 "$here/src6.sha256"
for suite in standard matrix sweep; do
    bash "$here/suites.sh" "$p" "$suite"
done
(
    cd "$p/client9"
    rsync -aR --exclude='*keypair*' --exclude='*.json' --exclude='*.env*' --exclude='*rpc*' \
        Cargo.{toml,lock} crates programs xtask history/probes/poseidon-pair-probe/program \
        v2-browser-wallet v2-wallet-service docs/v2-128/{hardening,cli-wallet} \
        demo-solflare-browser/vendor "$work/client/"
)
cp -a --reflink=auto "$p/client9/target" client/
bash "$here/client.sh" "$r13"
bash "$here/units.sh"
python3 -B "$here/collect.py" .
python3 -B "$here/check.py" receipts
