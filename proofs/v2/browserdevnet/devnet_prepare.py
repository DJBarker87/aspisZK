#!/usr/bin/env python3
"""Prepare a devnet browser-acceptance run against the live V2-PIN-5 pools (DEVNET5.md).

Generates throwaway keys, funds them from the devnet payer through the throttled loopback RPC, creates
the SPL token accounts the SPL pool needs, and writes the two demo.json records the
demo server reads. The devnet payer file is read only to sign funding transfers and mints.

Usage: devnet_prepare.py <rpc_url> <run_dir> <devnet_payer_keyfile>
"""
import base64, json, os, pathlib, struct, sys, time, urllib.request
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import transfer, TransferParams, create_account, CreateAccountParams
from solders.transaction import Transaction

RPC, RUN, PAYER_FILE = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
POOL = Pubkey.from_string("E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e")
REGISTRY = "9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP"
VERIFIER = "GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp"
UPLOAD = "DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y"
SPL_MINT = Pubkey.from_string("EQHwpRHhEw16V2BVHvnTXHFKcYyPzJEr5dcyJKgxMkuF")
TOKEN = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
SYS = Pubkey.from_string("11111111111111111111111111111111")
NATIVE_MINT = Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0")
NATIVE_PROG = Pubkey.from_bytes(b"aspis-pool-native-sol-program-v1")
EXPECT = {  # DEVNET5.md section 1
    "sol_master": "3t9v6MfmtD2f5PQw3C2MzxKPUtd5reKB4z3omKAQC2s4", "sol_vault": "F4xcySdkfrvvmC9iKnKSAEKmDCF6jcWKsFG2q3HiFeYG",
    "spl_master": "Hx3fbS6VxZkBVDAM8C9mwAX12HdUfAjSzxvh62p7mfnk", "spl_vault": "4MtNB7N8sYzER8F4MmMEDEqkG47znE1KQzpNgX6Nxwx6",
}
FUND = {"payer": 800_000_000, "funding": 1_200_000_000, "user": 1_200_000_000}

def rpc(method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    with urllib.request.urlopen(urllib.request.Request(RPC, body, {"Content-Type": "application/json"}), timeout=90) as r:
        v = json.load(r)
    if "error" in v:
        raise RuntimeError(f"{method}: {v['error']}")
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

def write_secret(path, data):
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)

def pda(seeds):
    return Pubkey.find_program_address(seeds, POOL)[0]

def main():
    payer = Keypair.from_bytes(bytes(json.loads(PAYER_FILE.read_text())))
    priv = RUN / "keys"
    keys = {}
    for name in ("payer", "funding", "user", "payout", "fresh1", "fresh2", "splowner"):
        f = priv / f"{name}.key"
        if f.exists():
            seed = f.read_bytes()
        else:
            seed = os.urandom(32); write_secret(f, seed)
        keys[name] = Keypair.from_seed(seed)
    if not (priv / "test-provider.enabled").exists():
        write_secret(priv / "test-provider.enabled", base64.urlsafe_b64encode(os.urandom(18)).rstrip(b"="))
    before = rpc("getBalance", [str(payer.pubkey()), {"commitment": "finalized"}])["value"]
    print("devnet payer lamports before:", before, flush=True)

    # derived pool addresses, checked against DEVNET5.md
    out = {}
    for tag, mint in (("sol", NATIVE_MINT), ("spl", SPL_MINT)):
        master = pda([b"aspis-pair-forest-master-v1", bytes(mint)])
        assert str(master) == EXPECT[f"{tag}_master"], (tag, master)
        vault = pda([b"aspis-pool-native-vault-v1" if tag == "sol" else b"aspis-pool-vault-token-v1", bytes(master)])
        assert str(vault) == EXPECT[f"{tag}_vault"], (tag, vault)
        lanes = [str(pda([b"aspis-pair-forest-lane-v1", bytes(master), bytes([i])])) for i in range(8)]
        out[tag] = dict(master=str(master), vault=str(vault), lanes=lanes)
    genesis = rpc("getGenesisHash", [])
    assert genesis == "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG", genesis

    # fund throwaway keys
    for name, lam in FUND.items():
        have = rpc("getBalance", [str(keys[name].pubkey()), {"commitment": "finalized"}])["value"]
        if have < lam // 2:
            sig = send([transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=keys[name].pubkey(), lamports=lam))], [payer], payer)
            print("funded", name, lam, sig, flush=True)

    # SPL token accounts (fresh keypairs, like setup_v2): user source, payout, dest1, dest2
    state_f = RUN / "spl_accounts.json"
    if state_f.exists():
        accts = json.loads(state_f.read_text())
    else:
        rent = rpc("getMinimumBalanceForRentExemption", [165])
        accts = {}
        for tag, owner, amount in (("source", keys["user"], 5_000_000), ("payout", keys["payout"], 0),
                                    ("dest1", keys["splowner"], 0), ("dest2", keys["splowner"], 0)):
            kp = Keypair()
            ixs = [create_account(CreateAccountParams(from_pubkey=payer.pubkey(), to_pubkey=kp.pubkey(), lamports=rent, space=165, owner=TOKEN)),
                   Instruction(TOKEN, bytes([18]) + bytes(owner.pubkey()), [AccountMeta(kp.pubkey(), False, True), AccountMeta(SPL_MINT, False, False)])]
            if amount:
                ixs.append(Instruction(TOKEN, bytes([7]) + struct.pack("<Q", amount),
                                       [AccountMeta(SPL_MINT, False, True), AccountMeta(kp.pubkey(), False, True), AccountMeta(payer.pubkey(), True, False)]))
            sig = send(ixs, [payer, kp], payer)
            accts[tag] = str(kp.pubkey()); print("token account", tag, accts[tag], sig, flush=True)
            write_secret(priv / f"tokacct-{tag}.key", kp.secret())
        state_f.write_text(json.dumps(accts, indent=2))

    for tag in ("sol", "spl"):
        d = dict(pool=str(POOL), pool_account=out[tag]["master"], vault=out[tag]["vault"], lanes=out[tag]["lanes"],
                 registry=REGISTRY, verifier=VERIFIER, upload=UPLOAD, domain="55" * 32, genesis_hash=genesis)
        if tag == "sol":
            d.update(mint=str(NATIVE_MINT), token_program=str(NATIVE_PROG), asset_id=1, unit=1_000_000,
                     display=dict(symbol="SOL", per=1000, unit=1_000_000, decimals=3))
        else:
            d.update(mint=str(SPL_MINT), token_program=str(TOKEN), asset_id=77, unit=1000,
                     display=dict(symbol="SPL", per=1000, unit=1000, decimals=3),
                     source_token_account=accts["source"], payout_token_account=accts["payout"],
                     dest1_token_account=accts["dest1"], dest2_token_account=accts["dest2"])
        pub = RUN / tag / "public"; pub.mkdir(parents=True, exist_ok=True)
        (pub / "demo.json").write_text(json.dumps(d, indent=2) + "\n")
        priv_run = RUN / tag / "private"; priv_run.mkdir(mode=0o700, parents=True, exist_ok=True)
        for kf in priv.iterdir():
            if kf.suffix == ".key" or kf.name == "test-provider.enabled":
                write_secret(priv_run / kf.name, kf.read_bytes())
    pub = {n: str(k.pubkey()) for n, k in keys.items()}
    (RUN / "pubkeys.json").write_text(json.dumps(pub, indent=2))
    print("prepare done; payer lamports after:", rpc("getBalance", [str(payer.pubkey()), {"commitment": "finalized"}])["value"], flush=True)

main()
