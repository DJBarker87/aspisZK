"""Apply after pin20/v2_wallet13.py in a disposable R13 source tree."""
from pathlib import Path
import sys
from candidate import apply, checked, once

root = Path(sys.argv[1])
files = {
    "v2-wallet-service/src/bin/keeper_v2.rs": "5a0b428009822648574a81c79f4b23e3a99c044610df9aa687e64cdac2768f13",
    "v2-browser-wallet/demo_server_v2.py": "23b9c618259828ea022bb1aec491ee47333b927d201a417741ab90861de93c5b",
    "v2-browser-wallet/src/bin/wallet_v2.rs": "6c55248136abac8314f46d70696d9ea137903a95382db2dc7b7fb834d82ee287",
    "docs/v2-128/cli-wallet/src/main.rs": "bef40797dbf6f579d3eb253caf8ee8d882204c57f36d835de149b78aff7aa89b",
}
changes = {}
for name, digest in files.items():
    path = root / name
    s = checked(path, digest)
    if name.endswith("keeper_v2.rs"):
        s = once(s, "let m = PoolV1PairForestMasterV1 {\n            bump,",
                 "let m = PoolV1PairForestMasterV1 {\n            bump,\n            vault_authority_bump: 0,")
        s = once(s, "h.update([master.initialized_lane_mask]);",
                 "h.update([master.initialized_lane_mask, master.vault_authority_bump]);")
        s = once(s, "w24-master-static:sha256:v1", "w24-master-static:sha256:v2")
        s = once(s, "pinned `V2-PIN-5` width-24 Pool (`ASM8` v4", "candidate width-24 Pool (`ASM8` v5")
    else:
        field = "m" if name.endswith(".py") else "mraw"
        s = once(s, field + "[4] != 4", field + "[4] != 5")
        s = once(s, "ASM8 v4 master", "ASM8 v5 master")
    changes[path] = s
apply(root)
for path, s in changes.items():
    path.write_text(s)
