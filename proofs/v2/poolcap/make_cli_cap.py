#!/usr/bin/env python3
"""POOLCAP client patch for the V2 CLI wallet (`docs/v2-128/cli-wallet/src/main.rs`, client R17).

usage: make_cli_cap.py MAIN_RS [--check]

`cmd_deposit` (1) reads the pool's deposit-limits account and the vault before building the
deposit, refuses with a plain message when the Pool would reject it (paused, above the single
limit, above the total cap; `deposit_limits_refusal_v1` in the Pool crate), and (2) appends the
limits PDA as the last account of `AS2D`, read-only. The wallet must be built against the POOLCAP
Pool crate.
"""
from pathlib import Path
import sys

p = Path(sys.argv[1])
t = p.read_text()
OLD = """    let dep_ix = Instruction {
        program_id: d.pool,
        accounts,
        data: ix_data,
    };
    let ixs = vec![cu_limit_ix(STRICT_CU_LIMIT), dep_ix];"""
NEW = """    // POOLCAP: the deposit-limits PDA is the last AS2D account; check the limits first so that a
    // refused deposit costs nothing and says why.
    let limits_pk = aspis_pool::deposit_limits::pool_v24_deposit_limits_address(&d.pool, &master).0;
    let mut accounts = accounts;
    {
        let lim = rpc.call(
            "getAccountInfo",
            json!([limits_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
        )?;
        let limits_data: Option<Vec<u8>> = match &lim["value"] {
            v if v.is_null() => None,
            v if v["owner"].as_str() == Some(&d.pool.to_string()) => Some(
                STANDARD
                    .decode(v["data"][0].as_str().ok_or("limits data")?)
                    .map_err(|e| e.to_string())?,
            ),
            v if v["owner"].as_str() == Some("11111111111111111111111111111111") => None,
            _ => return Err("deposit-limits account has an unexpected owner".into()),
        };
        if limits_data.as_ref().map_or(false, |b| !b.is_empty()) {
            let vault = rpc.call(
                "getAccountInfo",
                json!([vault_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
            )?;
            let vv = &vault["value"];
            let spendable = if d.is_native_sol() {
                let lamports = vv["lamports"].as_u64().ok_or("vault lamports")?;
                let rent0 = rpc.call("getMinimumBalanceForRentExemption", json!([0]))?
                    .as_u64()
                    .ok_or("rent")?;
                lamports.saturating_sub(rent0)
            } else {
                let b = STANDARD
                    .decode(vv["data"][0].as_str().ok_or("vault data")?)
                    .map_err(|e| e.to_string())?;
                u64::from_le_bytes(b.get(64..72).ok_or("vault data")?.try_into().unwrap())
            };
            let base = u64::from(amount) * d.unit;
            if let Some(why) = aspis_pool::deposit_limits::deposit_limits_refusal_v1(
                limits_data.as_deref(),
                base,
                spendable,
            ) {
                return Err(format!("deposit not sent: {why}"));
            }
        }
    }
    accounts.push(AccountMeta::new_readonly(limits_pk, false));
    let dep_ix = Instruction {
        program_id: d.pool,
        accounts,
        data: ix_data,
    };
    let ixs = vec![cu_limit_ix(STRICT_CU_LIMIT), dep_ix];"""
assert t.count(OLD) == 1, "anchor"
if "--check" in sys.argv:
    print("anchor applies")
else:
    p.write_text(t.replace(OLD, NEW))
    print("patched", p)
