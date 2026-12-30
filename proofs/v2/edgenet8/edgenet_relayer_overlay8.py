#!/usr/bin/env python3
"""V2-PIN-8-EDGENET (not the proven pin): client R16 relayer_v2 for upgradeable programs on Edgenet.

usage: edgenet_relayer_overlay8.py TREE_ROOT      (patches v2-wallet-service/src/bin/relayer_v2.rs)

Two changes, each old text asserted:
  1. Registry V1 and Entry V1 address derivation in the terminal instruction (the pools select the
     Registry V1 branch because programs remain upgradeable);
  2. When fetch_meta is true in send_v1_tx_inner, simulate the wire bytes with simulateTransaction
     immediately before sendTransaction and fall back to the simulated returnData when Edgenet's
     transaction metadata omits returnData.
"""
import sys
from pathlib import Path

p = Path(sys.argv[1]) / "v2-wallet-service/src/bin/relayer_v2.rs"
t = p.read_text()


def rep(old: str, new: str) -> None:
    global t
    assert t.count(old) == 1, f"expected one occurrence of {old[:70]!r}, found {t.count(old)}"
    t = t.replace(old, new)


rep(
    """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_v2_address(""",
    """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_address(""",
)

rep(
    """    let payer_pk = pk_of(signers[0]);
    let mut sig = String::new();
    for attempt in 0..2 {""",
    """    let payer_pk = pk_of(signers[0]);
    let mut sig = String::new();
    let mut sim_ret: Option<Vec<u8>> = None;
    for attempt in 0..2 {""",
)

rep(
    """        let encoded = STANDARD.encode(&wire);
        match rpc_call(
            endpoint,
            "sendTransaction",""",
    """        let encoded = STANDARD.encode(&wire);
        // EDGENET variant: transaction metadata omits returnData, so keep the simulated one.
        if fetch_meta {
            sim_ret = rpc_call(
                endpoint,
                "simulateTransaction",
                json!([encoded, {"encoding": "base64", "sigVerify": false, "commitment": "processed"}]),
            )
            .ok()
            .and_then(|v| {
                v["value"]["returnData"]["data"][0]
                    .as_str()
                    .and_then(|b64| STANDARD.decode(b64).ok())
            });
        }
        match rpc_call(
            endpoint,
            "sendTransaction",""",
)

rep(
    """                let ret = tx["meta"]["returnData"]["data"][0]
                    .as_str()
                    .and_then(|b64| STANDARD.decode(b64).ok());
                return Ok((sig, cu, ret, slot));""",
    """                let ret = tx["meta"]["returnData"]["data"][0]
                    .as_str()
                    .and_then(|b64| STANDARD.decode(b64).ok())
                    .or(sim_ret);
                return Ok((sig, cu, ret, slot));""",
)

p.write_text(t)
print("relayer_v2.rs: Registry V1 / Entry V1 + simulated returnData fallback applied")
