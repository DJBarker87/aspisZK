#!/usr/bin/env python3
"""V2-PIN-8-EDGENET (not the proven pin): relayer variant used only for the negative runs.

usage: edgenet_negative_relayer_overlay8.py TREE_ROOT      (patches relayer_v2.rs; TREE_ROOT is a copy)

Two changes, each old text asserted:
  1. sendTransaction in send_v1_tx_inner uses skipPreflight = true, so that a transaction the Pool
     rejects is recorded on chain (signature, compute units, error) instead of being refused by the
     RPC node's simulation;
  2. the program ID of the carrier instruction is taken from the environment variable
     ASPIS_NEG_CARRIER when it is set (otherwise the compiled constant), so one binary can place a
     different program in the carrier position.
The binary built from this tree is never used for the payment runs.
"""
import sys
from pathlib import Path

p = Path(sys.argv[1]) / "v2-wallet-service/src/bin/relayer_v2.rs"
t = p.read_text()
old1 = '''        match rpc_call(
            endpoint,
            "sendTransaction",
            json!([encoded, {"encoding":"base64","skipPreflight":false,"preflightCommitment":"confirmed","maxRetries":5}]),
        )'''
assert t.count(old1) == 1, t.count(old1)
t = t.replace(old1, old1.replace('"skipPreflight":false', '"skipPreflight":true'))
old2 = "program_id: Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM),"
test_at = t.index("#[cfg(test)]\nmod tests {")
first = t.index(old2)
assert first < test_at, "first occurrence must be outside the tests"
assert t[:test_at].count(old2) == 1
t = t[:first] + "program_id: neg_carrier_program()," + t[first + len(old2):]
t += '''
/// Negative-run variant: carrier program taken from ASPIS_NEG_CARRIER when set.
fn neg_carrier_program() -> Pubkey {
    std::env::var("ASPIS_NEG_CARRIER")
        .ok()
        .and_then(|s| <Pubkey as std::str::FromStr>::from_str(&s).ok())
        .unwrap_or_else(|| Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM))
}
'''
p.write_text(t)
print("patched", p.name)
