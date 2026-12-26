#!/usr/bin/env python3
"""Return the throwaway keys' lamports and SPL token-account rent to the devnet payer after a
browser-acceptance run, and print the reconciliation inputs. Only throwaway keys created by
devnet_prepare.py are swept; the pools, vaults and notes are not touched.

Usage: devnet_sweep6.py <rpc_url> <run_dir> <devnet_payer_keyfile>
"""
import base64, json, pathlib, struct, sys, time, urllib.request
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import transfer, TransferParams
from solders.transaction import Transaction

RPC, RUN, PAYER_FILE = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
TOKEN = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")

def rpc(method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    with urllib.request.urlopen(urllib.request.Request(RPC, body, {"Content-Type": "application/json"}), timeout=90) as r:
        v = json.load(r)
    if "error" in v: raise RuntimeError(f"{method}: {v['error']}")
    return v["result"]

def send(ixs, signers, payer):
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "finalized"}])["value"]["blockhash"])
    tx = Transaction(signers, Message(ixs, payer.pubkey()), bh)
    sig = rpc("sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}])
    for _ in range(120):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            assert st["err"] is None, st
            return sig
        time.sleep(1.0)
    raise RuntimeError("not finalized " + sig)

def bal(pk): return rpc("getBalance", [str(pk), {"commitment": "finalized"}])["value"]

def main():
    (RUN / "results").mkdir(exist_ok=True)
    dn = Keypair.from_bytes(bytes(json.loads(PAYER_FILE.read_text())))
    kd = RUN / "keys"
    keys = {n: Keypair.from_seed((kd / f"{n}.key").read_bytes()) for n in ("payer", "funding", "user", "keeper", "payout", "fresh1", "fresh2", "splowner") if (kd / f"{n}.key").exists()}
    accts = json.loads((RUN / "spl_accounts.json").read_text())
    owners = {"source": "user", "payout": "payout", "dest1": "splowner", "dest2": "splowner"}
    log = {"start_devnet_payer": bal(dn.pubkey()), "balances_before": {n: bal(k.pubkey()) for n, k in keys.items()}, "txs": []}
    # burn remaining tokens and close the four token accounts, rent to the devnet payer
    for tag, acct in accts.items():
        info = rpc("getAccountInfo", [acct, {"encoding": "jsonParsed", "commitment": "finalized"}])["value"]
        if info is None: continue
        amount = int(info["data"]["parsed"]["info"]["tokenAmount"]["amount"]); owner = keys[owners[tag]]
        mint = Pubkey.from_string(info["data"]["parsed"]["info"]["mint"]); a = Pubkey.from_string(acct)
        ixs = []
        if amount:
            ixs.append(Instruction(TOKEN, bytes([8]) + struct.pack("<Q", amount), [AccountMeta(a, False, True), AccountMeta(mint, False, True), AccountMeta(owner.pubkey(), True, False)]))
        ixs.append(Instruction(TOKEN, bytes([9]), [AccountMeta(a, False, True), AccountMeta(dn.pubkey(), False, True), AccountMeta(owner.pubkey(), True, False)]))
        sig = send(ixs, [dn, owner], dn); log["txs"].append({"kind": f"burn+close {tag}", "burned_raw": amount, "signature": sig}); print("closed", tag, amount, sig, flush=True)
    for n, k in keys.items():
        b = bal(k.pubkey())
        if b > 5000:
            sig = send([transfer(TransferParams(from_pubkey=k.pubkey(), to_pubkey=dn.pubkey(), lamports=b - 5000))], [k], k)
            log["txs"].append({"kind": f"sweep {n}", "lamports": b - 5000, "signature": sig}); print("swept", n, b - 5000, sig, flush=True)
    log["balances_after"] = {n: bal(k.pubkey()) for n, k in keys.items()}
    log["end_devnet_payer"] = bal(dn.pubkey())
    (RUN / "results" / "sweep.json").write_text(json.dumps(log, indent=2))
    print(json.dumps({k: log[k] for k in ("start_devnet_payer", "end_devnet_payer")}))
main()
