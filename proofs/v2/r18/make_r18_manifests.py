#!/usr/bin/env python3
"""Write proofs/v2/r18/r18-sources.sha256 and r18-removed.txt, and refresh the cli-wallet and
crates/aspis-pay rows of proofs/v2/relocate/main-files.sha256 (every other row must already match).

Usage: make_r18_manifests.py REPO_ROOT
"""
import hashlib, sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()
r18 = root / "proofs/v2/r18"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

rows = []
for line in (root / "proofs/v2/r17/r17-sources.sha256").read_text().splitlines():
    if line.strip() and " docs/v2-128/cli-wallet/" not in line:
        h, rel = line.split(maxsplit=1)
        assert sha(root / rel) == h, f"R17 non-CLI file changed: {rel}"
        rows.append((rel, h))
files = ["cli-wallet/Cargo.toml", "cli-wallet/Cargo.lock", "cli-wallet/src/main.rs",
         "crates/aspis-pay/Cargo.toml", "crates/aspis-pay/Cargo.lock", "crates/aspis-pay/packaging/stage.py"]
for sub in ("src", "examples"):
    files += sorted(p.relative_to(root).as_posix() for p in (root / "crates/aspis-pay" / sub).rglob("*.rs"))
rows += [(f, sha(root / f)) for f in files]
(r18 / "r18-sources.sha256").write_text("".join(f"{h}  {rel}\n" for rel, h in rows))
removed = ["cli-wallet/src/store.rs"]
for f in removed:
    assert not (root / f).exists()
(r18 / "r18-removed.txt").write_text("".join(f + "\n" for f in removed))

# main-files.sha256: same roots as pin_check_main.sh
ROOTS = ["Cargo.toml", "Cargo.lock", "crates", "programs", "v2-browser-wallet", "v2-wallet-service", "cli-wallet",
         "tools/litesvm-rpc", "indexer", "demo-solflare-browser/vendor"]
mf = root / "proofs/v2/relocate/main-files.sha256"
old = {}
for ln in mf.read_text().splitlines():
    h, f = ln.split(maxsplit=1)
    old[f] = h
def files(sub):  # same enumeration as pin_check_main.sh
    p = root / sub
    return [p] if p.is_file() else [q for q in p.rglob("*") if q.is_file() and not q.is_symlink() and "/target/" not in q.as_posix()]
new = {f.relative_to(root).as_posix(): sha(f) for s in ROOTS for f in files(s)}
changed = sorted(f for f in set(old) | set(new) if old.get(f) != new.get(f))
assert all(f.startswith(("cli-wallet/", "crates/aspis-pay/")) for f in changed), [f for f in changed if not f.startswith(("cli-wallet/", "crates/aspis-pay/"))][:10]
mf.write_text("".join(f"{new[f]}  {f}\n" for f in sorted(new)))
print(f"r18-sources: {len(rows)} files; main-files: {len(changed)} rows changed (cli-wallet/, crates/aspis-pay/ only)")
