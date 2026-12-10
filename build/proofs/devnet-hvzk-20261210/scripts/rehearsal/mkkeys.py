#!/usr/bin/env python3
"""Fresh LOCAL test keys (never printed): 32-byte seeds in run/private/*.key and CLI keypair JSON in keys/*.json. Usage: mkkeys.py WORKDIR"""
import json, os, pathlib, sys
from solders.keypair import Keypair
W = pathlib.Path(sys.argv[1])
(W / "keys").mkdir(mode=0o700, exist_ok=True)
(W / "run/private").mkdir(mode=0o700, parents=True, exist_ok=True)
(W / "state").mkdir(exist_ok=True)
pub = {}
for name in ("authority", "payer", "governance", "funding", "payout", "user", "user2", "fresh1", "fresh2", "tp_pool", "tp_verifier"):
    seed = os.urandom(32); kp = Keypair.from_seed(seed)
    for p, data in ((W / "run/private" / f"{name}.key", seed), (W / "keys" / f"{name}.json", json.dumps(list(bytes(kp))).encode())):
        fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "wb") as f: f.write(data)
    pub[name] = str(kp.pubkey())
(W / "state/test_pubkeys2.json").write_text(json.dumps(pub, indent=1))
print("keys made:", ", ".join(pub))
