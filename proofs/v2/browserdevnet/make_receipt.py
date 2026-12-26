#!/usr/bin/env python3
"""Merge the per-phase result files of devnet_browser_run.py, the sweep log and the fee audit into
browserdevnet_receipt.json, and print the Markdown tables used by BROWSERDEVNET.md.

Usage: make_receipt.py <results_dir> <receipt_out.json>
"""
import json, pathlib, sys

R = pathlib.Path(sys.argv[1]); OUT = pathlib.Path(sys.argv[2])
EX = "https://explorer.solana.com/tx/{}?cluster=devnet"
order = ["sol37", "sol0", "rescan", "spl37", "spl0", "drain_sol", "drain_spl", "scan_spl"]
order = [n for n in order if (R / f"{n}.json").exists()]
phases = {n: json.loads((R / f"{n}.json").read_text()) for n in order}
rows = []
for n in order:
    for o in phases[n]["ops"]:
        s = o.get("main_signature")
        rows.append({
            "phase": n, "op": o["op"], "asset": o["asset"], "fee_units": o["fee"], "amount": o["amount_ui"],
            "kind": "deposit AS2D" if o["op"].startswith("shield") else ("private transfer ASQ2" if "transfer" in o["op"] else "withdrawal ASQ2"),
            "main_signature": s, "explorer": EX.format(s) if s else None, "slot": (o.get("main_tx") or {}).get("slot"),
            "cu": (o.get("main_tx") or {}).get("cu"), "browser_proof_seconds": o.get("proof_seconds"),
            "step_seconds": o.get("step_seconds"), "click_seconds": o.get("click_seconds"),
            "prover_threads": o.get("prover_threads"), "prover_mode": o.get("prover_mode"),
            "receipt_signature_count": len(o.get("receipt_signatures", [])),
            "staging_signatures": [x["signature"] for x in o.get("receipt_signatures", [])[1:]],
            "error": o.get("error"),
        })
receipt = {"cluster": "devnet", "rows": rows, "audits": {n: phases[n]["audits"] for n in order}}
for extra in ("sweep", "fee_audit"):
    f = R / f"{extra}.json"
    if f.exists(): receipt[extra] = json.loads(f.read_text())
OUT.write_text(json.dumps(receipt, indent=2) + "\n")
print("| Phase | Operation | Fee (units) | Amount | CU (RPC) | Browser proof (s) | Step (s) | Signature |")
print("|---|---|---:|---:|---:|---:|---:|---|")
for r in rows:
    print(f"| {r['phase']} | {r['op']} | {r['fee_units'] if r['fee_units'] is not None else '-'} | {r['amount']} | {r['cu']:,} | "
          f"{'%.2f' % r['browser_proof_seconds'] if r['browser_proof_seconds'] else '-'} | {'%.1f' % r['step_seconds']} | [`{r['main_signature']}`]({r['explorer']}) |")
