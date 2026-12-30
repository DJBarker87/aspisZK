#!/usr/bin/env python3
"""V2-PIN-8-EDGENET (not the proven pin): make client R16 cli_wallet_v2 work on an RPC without
getProgramAccounts (Edgenet answers -32601 "Method not found").

usage: edgenet_cli_overlay8.py CLI_MAIN_RS      (patched in place; repository file untouched)

Replacements (each old text must occur exactly once, otherwise the script refuses):
  1. lane snapshot: getProgramAccounts(dataSize, memcmp master) -> getMultipleAccounts over the
     eight lane PDAs (same rows, same context slot);
  2. spent set: the bulk nullifier-marker scan is replaced by (a) the stored spent set and
     (b) the nullifier of every successful ASQ2 request found in the transactions being
     scanned.  A settlement transaction that finalised without error created exactly that
     marker, so the derived set equals the marker set for the scanned history (including for
     watch-only aspisfvk2 nullifier spend detection);
  3. verify_settlement_24 asks the RPC trait for the marker account bulk scan; the CLI
     implementation now answers from one getAccountInfo of the expected marker PDA (kept in
     a new `marker_hint` field set just before the call, using `self.commitment()`).  This
     reveals one marker address to the RPC, which the bulk scan was designed to avoid; it is
     an Edgenet-only trade.
"""
import sys
from pathlib import Path

p = Path(sys.argv[1])
t = p.read_text()


def rep(old: str, new: str) -> None:
    global t
    assert t.count(old) == 1, f"expected exactly one occurrence of: {old[:70]!r} (found {t.count(old)})"
    t = t.replace(old, new)


# --- 0. CliRpc gets a marker hint -------------------------------------------------------------
rep(
    """struct CliRpc {
    endpoint: String,
    genesis_verified: bool,
    confirmed_reads: bool,
    cached_accounts: BTreeMap<(Pubkey, Pubkey), Vec<u8>>,
}""",
    """struct CliRpc {
    endpoint: String,
    genesis_verified: bool,
    confirmed_reads: bool,
    cached_accounts: BTreeMap<(Pubkey, Pubkey), Vec<u8>>,
    marker_hint: Option<Pubkey>,
}""",
)
rep(
    """        Self {
            endpoint,
            genesis_verified: false,
            confirmed_reads: false,
            cached_accounts: BTreeMap::new(),
        }""",
    """        Self {
            endpoint,
            genesis_verified: false,
            confirmed_reads: false,
            cached_accounts: BTreeMap::new(),
            marker_hint: None,
        }""",
)

# --- 3. read_program_accounts: single getAccountInfo of the hinted marker ---------------------
old_start = """        let commit = self.commitment();
        let v = self.call(
            "getProgramAccounts",
            json!([
                program.to_string(),
                {
                    "encoding": "base64",
                    "commitment": commit,
                    "filters": [
                        {"dataSize": data_size},"""
i = t.index(old_start)
j = t.index("        Ok(out)\n    }\n", i) + len("        Ok(out)\n    }\n")
assert t[i:j].count("getProgramAccounts") == 2
new_body = '''        let _ = (memcmp_offset, memcmp_b58);
        let Some(hint) = self.marker_hint else {
            return Err("getProgramAccounts is not available on this RPC".into());
        };
        if data_size != NULLIFIER_MARKER_24_BYTES as u64 {
            return Err("only the nullifier-marker query is emulated".into());
        }
        let commit = self.commitment();
        let v = self.call(
            "getAccountInfo",
            json!([hint.to_string(), {"encoding": "base64", "commitment": commit}]),
        )?;
        let mut out = Vec::new();
        if !v["value"].is_null() && v["value"]["owner"].as_str() == Some(&program.to_string()) {
            let b64 = v["value"]["data"][0].as_str().ok_or("data")?;
            out.push((hint, STANDARD.decode(b64).map_err(|e| e.to_string())?));
        }
        Ok(out)
    }
'''
t = t[:i] + new_body + t[j:]

# --- 1. lane snapshot --------------------------------------------------------------------------
lane_old_start = "    let lanes_res = rpc.call(\n        \"getProgramAccounts\","
i = t.index(lane_old_start)
j = t.index("    )?;\n", i) + len("    )?;\n")
assert t[i:j].count("LANE_ACCOUNT_24_BYTES") == 1
lane_new = '''    let lane_keys: Vec<String> = (0..8u8)
        .map(|i| {
            pool_v1_pair_forest_lane_address(&d.pool, &master, i)
                .map(|x| x.0.to_string())
                .map_err(|_| "lane PDA".to_string())
        })
        .collect::<Result<_, _>>()?;
    let gma = rpc.call(
        "getMultipleAccounts",
        json!([lane_keys, {"encoding": "base64", "commitment": "finalized"}]),
    )?;
    let lane_rows: Vec<Value> = gma["value"]
        .as_array()
        .ok_or("lanes value")?
        .iter()
        .zip(lane_keys.iter())
        .filter(|(a, _)| !a.is_null())
        .map(|(a, k)| json!({"pubkey": k, "account": a}))
        .collect();
    let lanes_res = json!({"context": gma["context"].clone(), "value": lane_rows});
'''
t = t[:i] + lane_new + t[j:]

# --- 2. spent set ------------------------------------------------------------------------------
mk_start = "    let markers_res = rpc.call(\n        \"getProgramAccounts\","
i = t.index(mk_start)
j = t.index("    )?;\n", i) + len("    )?;\n")
assert t[i:j].count("NULLIFIER_MARKER_24_BYTES") == 1
mk_new = '''    let markers_res = json!({"value": []});
'''
t = t[:i] + mk_new + t[j:]
rep(
    "    let mut spent: BTreeSet<[u8; DIGEST24_BYTES]> = BTreeSet::new();\n",
    '''    let mut spent: BTreeSet<[u8; DIGEST24_BYTES]> = BTreeSet::new();
    if let Some(prev) = store["spent_nullifiers"].as_array() {
        for s in prev {
            if let Some(h) = s.as_str() {
                spent.insert(unhex_fixed(h)?);
            }
        }
    }
''',
)
rep(
    "                if req.pool != d.pool.to_bytes() {\n                    return Err(\"terminal pool mismatch\".into());\n                }\n",
    "                if req.pool != d.pool.to_bytes() {\n                    return Err(\"terminal pool mismatch\".into());\n                }\n"
    "                spent.insert(encode_digest24_canonical(&req.payment.nullifier()));\n",
)

# --- 3b. marker hint before settlement verification -------------------------------------------
rep(
    """    let settlement = loop {
        let res = verify_settlement_24(
            &cfg,
            &prepared.request,
            &mut DestinationViaRelayer {""",
    """    rpc.marker_hint = Some(
        pool_v1_pair_forest_nullifier_marker_24_address(
            &pool,
            &aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0,
            &encode_digest24_canonical(&prepared.request.payment.nullifier()),
        )
        .map_err(|_| "marker address".to_string())?
        .0,
    );
    let settlement = loop {
        let res = verify_settlement_24(
            &cfg,
            &prepared.request,
            &mut DestinationViaRelayer {""",
)
p.write_text(t)
print("patched", p.name)
