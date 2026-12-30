#!/usr/bin/env python3
"""Write and verify canonical `security` Program Metadata for the all-ML-DSA-44 Edgenet deployment.

Signs every transaction as a Solana SIMD-0759 v2 transaction with a typed ML-DSA-44
signature from the on-chain upgrade authority via `pq_ops send-raw`. Never prints or
records private keys, RPC URLs, or contact values.

Usage:
  write_metadata_pq2.py WORK_DIR PQ_OPS_BIN RPC_URL_FILE PAYER_KEY EDGENET8_META_DIR PMETA_PKG_DIR OUT_JSON [--simulate-only] [--only NAME]
"""
import base64
import hashlib
import json
import struct
import subprocess
import sys
import time
import urllib.request
import zlib
from pathlib import Path

PROGRAM_METADATA = "ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S"
SYSTEM_PROGRAM = "11111111111111111111111111111111"
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

PROGRAMS = [
    {
        "program": "verifier",
        "program_id": "34euTDcLJi8dYAHvsoEGv8qKX9EyTXCddkGiwzw21fVe",
        "programdata": "3zLuj1xr1vuo6Bg4EG9deFrUWeT3SSuujDq1DJhddrks",
        "elf_bytes": 984848,
        "elf_sha256": "c15a22d799a2b9dd256446cb89589413dc451529ecc6db23619d2782f46ed888",
    },
    {
        "program": "pool",
        "program_id": "4JYA7zX155msKZiXa9M66cZTdCREQJaxWUwNfBvd8dUs",
        "programdata": "6oRti3EthbGx9cTzdRrXrooUy9ZdK51aL99j1k7RE289",
        "elf_bytes": 313712,
        "elf_sha256": "ebdaf5bd62fb1a5484d83b513b4190b00dd7dc67837b50ed616300d3748e253b",
    },
    {
        "program": "registry",
        "program_id": "68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU",
        "programdata": "Bgt3LX1Fvq3wgnndWKS3Xzzfox9hjQG9TPLmKtBUciXS",
        "elf_bytes": 179312,
        "elf_sha256": "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328",
    },
    {
        "program": "upload",
        "program_id": "HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo",
        "programdata": "FqodtVb3zDYCzy6AAjLVa4U43VjRf4t189hQABsUVtru",
        "elf_bytes": 19512,
        "elf_sha256": "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f",
    },
    {
        "program": "carrier",
        "program_id": "BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1",
        "programdata": "Cxt9LR3SrxKEGzCtYEwS9jjVY4Jj1J2xDHp4Q6MAcDET",
        "elf_bytes": 15408,
        "elf_sha256": "36fc201be75f111077449c2b9e49928e01e0c44bf4612963992bc0634875953b",
    },
]


def b58e(raw: bytes) -> str:
    n = int.from_bytes(raw, "big")
    out = []
    while n > 0:
        n, r = divmod(n, 58)
        out.append(B58[r])
    lead = 0
    for b in raw:
        if b == 0:
            lead += 1
        else:
            break
    return "1" * lead + "".join(reversed(out))


def b58d(s: str) -> bytes:
    n = 0
    for c in s:
        n = n * 58 + B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw


def rpc_call(url: str, method: str, params=None):
    for attempt in range(6):
        try:
            req = urllib.request.Request(
                url,
                json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode(),
                {"Content-Type": "application/json"},
            )
            with urllib.request.urlopen(req, timeout=60) as r:
                val = json.load(r)
            if "error" in val:
                raise RuntimeError(json.dumps(val["error"]))
            return val["result"]
        except RuntimeError:
            raise
        except Exception:
            time.sleep(1 + attempt)
    raise RuntimeError(f"rpc failed: {method}")


def sdk_prepare(pmeta_pkg_dir: Path, program_id: str, json_path: Path):
    """Use @solana-program/program-metadata to derive the canonical PDA and encode Initialize."""
    script = """
import { webcrypto } from 'node:crypto';
if (!globalThis.crypto) globalThis.crypto = webcrypto;
import fs from 'node:fs';
import { pathToFileURL } from 'node:url';
const {
  findCanonicalPda,
  getInitializeInstructionDataEncoder,
  packDirectData,
  Compression,
  Encoding,
  Format,
  getAccountSize,
} = await import(pathToFileURL(process.argv[1]).href);
const program = process.argv[2];
const content = fs.readFileSync(process.argv[3], 'utf8');
const [metadata, bump] = await findCanonicalPda({ program, seed: 'security' });
const packed = packDirectData({ content, compression: Compression.Zlib, encoding: Encoding.Utf8 });
const acctSize = Number(getAccountSize(packed.data.length));
const ixData = getInitializeInstructionDataEncoder().encode({
  seed: 'security',
  encoding: packed.encoding,
  compression: packed.compression,
  format: Format.Json,
  dataSource: packed.dataSource,
  data: packed.data,
});
console.log(JSON.stringify({
  metadata,
  bump,
  acct_size: acctSize,
  packed_len: packed.data.length,
  ix_data_hex: Buffer.from(ixData).toString('hex'),
}));
"""
    index_mjs = str((pmeta_pkg_dir / "dist/src/index.mjs").resolve())
    proc = subprocess.run(
        ["node", "--input-type=module", "-e", script, "--", index_mjs, program_id, str(json_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout.strip())


def sdk_verify_readback(pmeta_pkg_dir: Path, raw_b64: str, expected_json_path: Path):
    """Decode an on-chain metadata account using @solana-program/program-metadata and compare to source JSON."""
    script = """
import fs from 'node:fs';
import { pathToFileURL } from 'node:url';
const {
  getMetadataDecoder,
  unpackDirectData,
} = await import(pathToFileURL(process.argv[1]).href);
const raw = Buffer.from(process.argv[2], 'base64');
const expected = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
const dec = getMetadataDecoder().decode(raw);
const content = unpackDirectData({
  compression: dec.compression,
  encoding: dec.encoding,
  data: dec.data,
});
const parsed = JSON.parse(content);
const exactMatch = JSON.stringify(parsed) === JSON.stringify(expected);
console.log(JSON.stringify({
  program: dec.program,
  authority: dec.authority,
  mutable: dec.mutable,
  canonical: dec.canonical,
  seed: dec.seed,
  encoding: dec.encoding,
  compression: dec.compression,
  format: dec.format,
  dataSource: dec.dataSource,
  dataLength: dec.dataLength,
  exact_match: exactMatch,
}));
"""
    index_mjs = str((pmeta_pkg_dir / "dist/src/index.mjs").resolve())
    proc = subprocess.run(
        ["node", "--input-type=module", "-e", script, "--", index_mjs, raw_b64, str(expected_json_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout.strip())


def audit_v2_wire(url: str, sig: str):
    """Verify finalized transaction wire bytes: v2 (0x82), 1 ML-DSA-44 signer (0x01), 0 Ed25519 signers."""
    tx = rpc_call(
        url,
        "getTransaction",
        [sig, {"encoding": "base64", "commitment": "finalized", "maxSupportedTransactionVersion": 2}],
    )
    raw = base64.b64decode(tx["transaction"][0])
    assert raw[0] == 0x82, f"expected v2 0x82, got {raw[0]:#x}"
    num_req = raw[1]
    assert num_req == 1, f"expected 1 signer, got {num_req}"
    sig_bytes = 3734
    sig_off = len(raw) - sig_bytes
    scheme = raw[sig_off]
    assert scheme == 0x01, f"expected ML-DSA-44 scheme 0x01, got {scheme:#x}"
    return {
        "tx_version": tx["version"],
        "wire_bytes": len(raw),
        "message_bytes": sig_off,
        "num_signers": num_req,
        "signer_scheme": "ML-DSA-44",
        "signer_scheme_byte": scheme,
        "ed25519_signers": 0,
    }


def check_programdata(url: str, programdata: str, expected_auth: str, expected_len: int, expected_sha: str):
    info = rpc_call(url, "getAccountInfo", [programdata, {"encoding": "base64", "commitment": "finalized"}])
    val = info["value"]
    assert val is not None, f"missing ProgramData {programdata}"
    raw = base64.b64decode(val["data"][0])
    assert raw[0:4] == struct.pack("<I", 3), "not ProgramData"
    assert raw[12] == 1, "upgrade authority is None"
    auth = b58e(raw[13:45])
    assert auth == expected_auth, f"upgrade authority mismatch: {auth} != {expected_auth}"
    elf = raw[45 : 45 + expected_len]
    sha = hashlib.sha256(elf).hexdigest()
    assert sha == expected_sha, f"ELF SHA-256 mismatch: {sha} != {expected_sha}"
    return sha


def main():
    args = sys.argv[1:]
    simulate_only = "--simulate-only" in args
    args = [a for a in args if a != "--simulate-only"]
    only_name = None
    if "--only" in args:
        idx = args.index("--only")
        only_name = args[idx + 1]
        args = args[:idx] + args[idx + 2 :]

    work_dir = Path(args[0]).resolve()
    pq_ops = Path(args[1]).resolve()
    rpc_file = Path(args[2]).resolve()
    payer_key = Path(args[3]).resolve()
    ed8_meta_dir = Path(args[4]).resolve()
    pmeta_pkg_dir = Path(args[5]).resolve()
    out_json = Path(args[6]).resolve()

    url = rpc_file.read_text().strip()
    payer = subprocess.run(
        [str(pq_ops), "pubkey", str(payer_key)],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()

    targets = [p for p in PROGRAMS if only_name is None or p["program"] == only_name]
    rows = []
    for entry in targets:
        name = entry["program"]
        prog_id = entry["program_id"]
        progdata = entry["programdata"]
        src_json_path = ed8_meta_dir / f"{name}.json"
        src_obj = json.loads(src_json_path.read_text())

        pre_sha = check_programdata(url, progdata, payer, entry["elf_bytes"], entry["elf_sha256"])
        prep = sdk_prepare(pmeta_pkg_dir, prog_id, src_json_path)
        meta_pda = prep["metadata"]
        acct_size = prep["acct_size"]
        rent = rpc_call(url, "getMinimumBalanceForRentExemption", [acct_size])

        existing = rpc_call(url, "getAccountInfo", [meta_pda, {"encoding": "base64", "commitment": "finalized"}])["value"]
        existing_lamports = 0 if existing is None else existing["lamports"]
        spec_path = work_dir / f"meta_spec_{name}.json"
        res_path = work_dir / f"meta_res_{name}.json"

        if existing is not None and existing["owner"] == PROGRAM_METADATA:
            if not res_path.exists():
                raise RuntimeError(f"metadata account already exists for {name} without local tx receipt: {meta_pda}")
            res = json.loads(res_path.read_text())
            if res.get("err") is not None:
                raise RuntimeError(f"existing receipt for {name} has error: {res['err']}")
        else:
            ixs = []
            missing_rent = rent - existing_lamports
            if missing_rent > 0:
                transfer_data = struct.pack("<IQ", 2, missing_rent)
                ixs.append({
                    "program": SYSTEM_PROGRAM,
                    "accounts": [[payer, True, True], [meta_pda, False, True]],
                    "data_hex": transfer_data.hex(),
                })
            ixs.append({
                "program": PROGRAM_METADATA,
                "accounts": [
                    [meta_pda, False, True],
                    [payer, True, False],
                    [prog_id, False, False],
                    [progdata, False, False],
                    [SYSTEM_PROGRAM, False, False],
                ],
                "data_hex": prep["ix_data_hex"],
            })

            spec_path.write_text(json.dumps({
                "instructions": ixs,
                "cu_limit": 200_000,
                "skip_preflight": False,
                "simulate_only": simulate_only,
            }))

            proc = subprocess.run(
                [str(pq_ops), "send-raw", str(rpc_file), str(payer_key), str(spec_path), str(res_path)],
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0:
                print(f"[{name}] pq_ops FAILED rc={proc.returncode}: {proc.stderr.strip()}", flush=True)
                rows.append({
                    "program": name,
                    "program_id": prog_id,
                    "metadata_account": meta_pda,
                    "status": "error",
                    "stderr": proc.stderr.strip(),
                })
                out_json.write_text(json.dumps(rows, indent=2) + "\n")
                sys.exit(1)

            res = json.loads(res_path.read_text())
            if simulate_only:
                print(
                    f"[{name}] SIMULATED err={res['err']} cu={res['cu']} wire={res['wire_bytes']}B logs={res['logs']}",
                    flush=True,
                )
                rows.append({
                    "program": name,
                    "program_id": prog_id,
                    "metadata_account": meta_pda,
                    "simulated": True,
                    "err": res["err"],
                    "cu": res["cu"],
                    "wire_bytes": res["wire_bytes"],
                    "logs": res["logs"],
                })
                if res["err"] is not None:
                    out_json.write_text(json.dumps(rows, indent=2) + "\n")
                    sys.exit(1)
                continue

            if res["err"] is not None:
                print(f"[{name}] ON-CHAIN ERR: {res['err']} logs={res['logs']}", flush=True)
                rows.append({
                    "program": name,
                    "program_id": prog_id,
                    "metadata_account": meta_pda,
                    "signature": res["signature"],
                    "err": res["err"],
                    "logs": res["logs"],
                })
                out_json.write_text(json.dumps(rows, indent=2) + "\n")
                sys.exit(1)

        wire_audit = audit_v2_wire(url, res["signature"])

        acct = rpc_call(url, "getAccountInfo", [meta_pda, {"encoding": "base64", "commitment": "finalized"}])["value"]
        assert acct is not None, f"metadata account missing after finalize: {meta_pda}"
        assert acct["owner"] == PROGRAM_METADATA, f"unexpected owner: {acct['owner']}"
        raw_b64 = acct["data"][0]
        raw = base64.b64decode(raw_b64)
        assert len(raw) == acct_size, f"size mismatch: {len(raw)} != {acct_size}"
        assert acct["lamports"] == rent, f"rent mismatch: {acct['lamports']} != {rent}"
        assert raw[0] == 2, f"disc != 2: {raw[0]}"
        assert b58e(raw[1:33]) == prog_id
        assert raw[33:65] == b"\0" * 32, f"canonical metadata authority must be None (zeros), got {raw[33:65].hex()}"
        assert raw[65] == 1 and raw[66] == 1
        assert raw[67:83] == b"security" + b"\0" * 8
        assert (raw[83], raw[84], raw[85], raw[86]) == (1, 2, 1, 0)
        data_len = struct.unpack("<I", raw[87:91])[0]
        assert data_len == prep["packed_len"]
        decompressed = zlib.decompress(raw[96 : 96 + data_len]).decode("utf-8")
        decoded_obj = json.loads(decompressed)
        assert decoded_obj == src_obj, f"decoded JSON mismatch for {name}"

        sdk_rb = sdk_verify_readback(pmeta_pkg_dir, raw_b64, src_json_path)
        assert sdk_rb["exact_match"] is True, f"SDK readback mismatch for {name}"

        post_sha = check_programdata(url, progdata, payer, entry["elf_bytes"], entry["elf_sha256"])
        assert post_sha == pre_sha

        contacts_sha256 = hashlib.sha256(
            json.dumps(decoded_obj["contacts"], sort_keys=True).encode("utf-8")
        ).hexdigest()

        row = {
            "program": name,
            "program_id": prog_id,
            "programdata": progdata,
            "upgrade_authority": payer,
            "upgrade_authority_scheme": "ML-DSA-44",
            "name": decoded_obj["name"],
            "metadata_account": meta_pda,
            "metadata_bump": prep["bump"],
            "canonical": True,
            "mutable": True,
            "seed": "security",
            "encoding": "Utf8",
            "compression": "Zlib",
            "format": "Json",
            "data_source": "Direct",
            "data_bytes": len(raw),
            "compressed_payload_bytes": data_len,
            "rent_lamports": acct["lamports"],
            "source_code": decoded_obj["source_code"],
            "project_url": decoded_obj["project_url"],
            "policy": decoded_obj["policy"],
            "preferred_languages": decoded_obj["preferred_languages"],
            "contacts_matches_edgenet8": True,
            "contacts_sha256": contacts_sha256,
            "sdk_readback_matches": True,
            "elf_sha256_unchanged": True,
            "signature": res["signature"],
            "tx_version": wire_audit["tx_version"],
            "signer_scheme": wire_audit["signer_scheme"],
            "ed25519_signers": wire_audit["ed25519_signers"],
            "wire_bytes": wire_audit["wire_bytes"],
            "message_bytes": wire_audit["message_bytes"],
            "cu": res["cu"],
            "fee_lamports": res["fee"],
            "slot": res["slot"],
        }
        rows.append(row)
        print(
            f"[{name}] OK meta={meta_pda} size={len(raw)}B rent={acct['lamports']} "
            f"tx={res['signature'][:16]}... slot={res['slot']} cu={res['cu']} wire={wire_audit['wire_bytes']}B",
            flush=True,
        )

    out_json.write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
