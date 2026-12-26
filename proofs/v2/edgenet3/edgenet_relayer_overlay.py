#!/usr/bin/env python3
"""V2-PIN-5-EDGENET (not the proven pin): relayer_v2 on an RPC whose getTransaction metadata
has no returnData (Edgenet).

usage: edgenet_relayer_overlay.py TREE_ROOT      (TREE_ROOT from wallet/prepare_v2_wallet.sh)

In v2-wallet-service/src/bin/relayer_v2.rs, send_v1_tx reads the ASR24V01 return data of the
settlement transaction from the finalised transaction metadata.  This overlay simulates the
same wire bytes with simulateTransaction immediately before sendTransaction and uses the
simulated return data when the finalised metadata has none, as the EDGENET2 runner did for
its own return-data check.  Each old text must occur exactly once.
"""
import sys
from pathlib import Path

p = Path(sys.argv[1]) / "v2-wallet-service/src/bin/relayer_v2.rs"
t = p.read_text()


def rep(old, new):
    global t
    assert t.count(old) == 1, f"expected one occurrence of {old[:60]!r}, found {t.count(old)}"
    t = t.replace(old, new)


rep('''    let encoded = STANDARD.encode(&wire);
    let sig = rpc_call(
        endpoint,
        "sendTransaction",''', '''    let encoded = STANDARD.encode(&wire);
    // EDGENET variant: finalised metadata carries no returnData, so keep the simulated one.
    let sim_ret: Option<Vec<u8>> = if finalize {
        rpc_call(
            endpoint,
            "simulateTransaction",
            json!([encoded, {"encoding": "base64", "sigVerify": false, "commitment": "processed"}]),
        )
        .ok()
        .and_then(|v| {
            v["value"]["returnData"]["data"][0]
                .as_str()
                .and_then(|b64| STANDARD.decode(b64).ok())
        })
    } else {
        None
    };
    let sig = rpc_call(
        endpoint,
        "sendTransaction",''')
rep('''                    .and_then(|b64| STANDARD.decode(b64).ok());
                return Ok((sig, cu, ret));''', '''                    .and_then(|b64| STANDARD.decode(b64).ok());
                let ret = ret.or(sim_ret);
                return Ok((sig, cu, ret));''')
p.write_text(t)
print("patched", p.name)
