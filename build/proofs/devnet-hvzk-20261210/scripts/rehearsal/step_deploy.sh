#!/usr/bin/env bash
# Rehearsal of the devnet program steps on the local validator with LOCAL keys:
# (a) the real-id Pool and verifier (loaded at genesis): hashes, verifier made immutable;
# (b) the exact devnet commands on throwaway ids: deploy Pool and verifier with --max-len = ELF size, verifier --final,
#     dump hashes, then `program close` of the throwaway Pool with its rent to the authority (as for the old devnet Pool).
set -uo pipefail
source "$(dirname "$0")/env.sh"; cd "$W"
S="solana -u $LOCAL"; A=keys/authority.json; AUTH=$(solana-keygen pubkey $A)
for k in authority:50 payer:100 governance:1 funding:100 user:20 user2:20; do $S airdrop ${k#*:} "$(solana-keygen pubkey keys/${k%%:*}.json)" >/dev/null; done
echo "rent 0 / 365376 / 901184 (devnet 2,575 lamports per byte):"; $S rent 0 | head -1; $S rent 365376 | head -1; $S rent 901184 | head -1
echo "--- (a) real ids"
$S program show $POOL; $S program show $VERIFIER
$S program dump $POOL logs/dump_pool.so >/dev/null; $S program dump $VERIFIER logs/dump_verifier.so >/dev/null; sha256sum logs/dump_pool.so logs/dump_verifier.so
$S program set-upgrade-authority $VERIFIER --final --upgrade-authority $A --keypair $A 2>&1 | tail -2
$S program show $VERIFIER | grep -E "Authority|Data Length"
echo "--- (b) throwaway ids, devnet command shapes"
TP=$(solana-keygen pubkey keys/tp_pool.json); TV=$(solana-keygen pubkey keys/tp_verifier.json)
echo "authority before: $($S balance $AUTH --lamports)"
$S program deploy $SO/aspis_pool.so --program-id keys/tp_pool.json --keypair $A --upgrade-authority $A --max-len 365376 --use-rpc 2>&1 | tail -2; echo "deploy pool exit ${PIPESTATUS[0]}"
echo "authority after pool deploy: $($S balance $AUTH --lamports)"
$S program deploy $SO/aspis_r1_cost_probe_program.so --program-id keys/tp_verifier.json --keypair $A --upgrade-authority $A --max-len 901184 --use-rpc 2>&1 | tail -2; echo "deploy verifier exit ${PIPESTATUS[0]}"
echo "authority after verifier deploy: $($S balance $AUTH --lamports)"
$S program set-upgrade-authority $TV --final --upgrade-authority $A --keypair $A 2>&1 | tail -1
$S program show $TP; $S program show $TV
$S program dump $TP logs/dump_tp.so >/dev/null; $S program dump $TV logs/dump_tv.so >/dev/null; sha256sum logs/dump_tp.so logs/dump_tv.so
B0=$($S balance $AUTH --lamports | cut -d" " -f1)
$S program close $TP --bypass-warning --recipient $AUTH --authority $A --keypair $A 2>&1 | tail -3; echo "close exit ${PIPESTATUS[0]}"
B1=$($S balance $AUTH --lamports | cut -d" " -f1); echo "close recovered lamports: $((B1-B0))"
$S program show $TP 2>&1 | tail -2
