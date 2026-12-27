#!/usr/bin/env python3
"""Generate a fresh SPL mint Ed25519 keypair whose Pool vault authority PDA has a chosen bump.

Usage:
  grind_mint_bump241.py POOL_PROGRAM_ID [--target-bump 241] [--keypair-json FILE] [--seed-out FILE]

Never prints private key bytes; writes output files with 0600 permissions.
"""
import argparse
import json
import os
import time
from pathlib import Path
from solders.keypair import Keypair
from solders.pubkey import Pubkey

MASTER_SEED = b"aspis-pair-forest-master-v1"
AUTH_SEED = b"aspis-pool-vault-authority-v1"


def write_secret(path: Path, data: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("pool_program")
    ap.add_argument("--target-bump", type=int, default=241)
    ap.add_argument("--keypair-json", type=Path, default=None)
    ap.add_argument("--seed-out", type=Path, default=None)
    args = ap.parse_args()

    pool = Pubkey.from_string(args.pool_program)
    target = args.target_bump
    t0 = time.monotonic()
    trials = 0
    while True:
        trials += 1
        seed = os.urandom(32)
        kp = Keypair.from_seed(seed)
        mint = kp.pubkey()
        master, master_bump = Pubkey.find_program_address([MASTER_SEED, bytes(mint)], pool)
        auth, auth_bump = Pubkey.find_program_address([AUTH_SEED, bytes(master)], pool)
        if auth_bump == target:
            elapsed = round(time.monotonic() - t0, 3)
            if args.keypair_json is not None:
                write_secret(args.keypair_json, (json.dumps(list(bytes(kp))) + "\n").encode())
            if args.seed_out is not None:
                write_secret(args.seed_out, seed)
            print(json.dumps({
                "pool_program": str(pool),
                "mint": str(mint),
                "master": str(master),
                "master_bump": master_bump,
                "vault_authority": str(auth),
                "vault_authority_bump": auth_bump,
                "trials": trials,
                "elapsed_s": elapsed,
            }, indent=2))
            return


if __name__ == "__main__":
    main()
