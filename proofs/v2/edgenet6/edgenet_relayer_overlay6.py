#!/usr/bin/env python3
"""V2-PIN-6-EDGENET (not the proven pin): relayer_v2 for upgradeable programs on Edgenet.

usage: edgenet_relayer_overlay6.py TREE_ROOT      (patches v2-wallet-service/src/bin/relayer_v2.rs)

1. Registry V1 and Entry V1 address derivation in the terminal instruction (the pools select the
   Registry V1 branch; browserdevnet/relayer_registry_v1.py makes the same two replacements for the
   V2-PIN-5 relayer, whose pinned hash it asserts; the client R12 relayer differs, so this script
   asserts the old text instead).
2. edgenet3/edgenet_relayer_overlay.py: simulated return data when Edgenet's finalised metadata
   has none.
"""
import subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
root = Path(sys.argv[1])
subprocess.run([sys.executable, "-I", str(HERE.parent / "edgenet3/edgenet_relayer_overlay.py"), str(root)], check=True)
p = root / "v2-wallet-service/src/bin/relayer_v2.rs"
t = p.read_text()
OLD = """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_v2_address("""
NEW = """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_address("""
assert t.count(OLD) == 1
p.write_text(t.replace(OLD, NEW))
print("relayer_v2.rs: Registry V1 / Entry V1 address derivation applied")
