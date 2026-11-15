#!/usr/bin/env python3
"""F2 (tool record, not a proof): insert F2's spec dump into a tree's own tools/r1-cost-probe/src/bin/one_tx_worst.rs
(the block of one_tx_worst.vs-17ac974ab2e.diff), before the run closure's pre-state snapshot. Nothing else changes.
Fails if the anchor is not found exactly once. usage: f2_patch_worst.py <one_tx_worst.rs>"""
import sys
p = sys.argv[1]
t = open(p).read()
anchor = '''            let pre: Snapshot = watched.iter().map(|k| (*k, svm.get_account(&addr(k)))).collect();
            let ixs = [ComputeBudgetInstruction::set_compute_unit_limit(cu_limit), ComputeBudgetInstruction::request_heap_frame(256 * 1024), instruction.clone()];'''
assert t.count(anchor) == 1, 'anchor not found exactly once'
block = '''            if let (Ok(dir), true) = (env::var("F2_SPEC_DIR"), cu_limit == 1_400_000) {
                let variant = match marker_prefund { None => "marker-absent", Some(1) => "marker-one-lamport", Some(_) => "marker-full-rent" };
                let name = format!("{}-N{}-seed{}-{}-{}", if spec.withdrawal { "withdrawal" } else { "transfer" }, spec.leaves, spec.seed, spec.mode, variant);
                let mut keys: Vec<Address> = vec![];
                for k in accounts.iter().map(|(k, _)| addr(k)).chain(metas.iter().map(|m| m.pubkey)) {
                    if !keys.contains(&k) { keys.push(k); }
                }
                let mut accts = vec![];
                for k in &keys {
                    if let Some(a) = svm.get_account(k) {
                        if a.executable { continue; }
                        let hexd: String = a.data.iter().map(|b| format!("{b:02x}")).collect();
                        accts.push(json!({"key": base58(k), "lamports": a.lamports, "owner": base58(&a.owner), "executable": false, "data_hex": hexd}));
                    }
                }
                let ixd: String = instruction.data.iter().map(|b| format!("{b:02x}")).collect();
                let spec_json = json!({
                    "name": name,
                    "source": {"origin": format!("one_tx_worst (F2 spec dump) at {}", env::var("ASPIS_SOURCE_REVISION").unwrap_or_default()), "scenario": format!("{}:{}:{}:{}", if spec.withdrawal { "withdrawal" } else { "transfer" }, spec.leaves, spec.seed, spec.mode), "variant": variant, "ids": {"pool": pool_id_s, "verifier": verifier_id_s}, "recorded_error": null},
                    "pool_program": pool_id_s, "payer": base58(&addr(&payer_key)), "slot": slot,
                    "instruction": {"accounts": metas.iter().map(|m| json!({"key": base58(&m.pubkey), "is_signer": m.is_signer, "is_writable": m.is_writable})).collect::<Vec<_>>(), "data_hex": ixd},
                    "accounts": accts,
                    "programs": [{"key": verifier_id_s, "elf": env::var("F2_VERIFIER_ELF_PATH").unwrap_or_default()}],
                    "heap_frame": 262144,
                    "verifier": {"program": verifier_id_s},
                });
                let p = Path::new(&dir).join(format!("{name}.spec.json"));
                if !p.exists() {
                    fs::write(&p, serde_json::to_string_pretty(&spec_json)? + "\\n")?;
                }
            }
'''
t = t.replace(anchor, block + anchor)
open(p, 'w').write(t)
print('patched', p)
