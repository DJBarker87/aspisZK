"""Read all four devnet programs and the withdrawal registry at one finalised slot."""
import base64
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

LOADER = "BPFLoaderUpgradeab1e11111111111111111111111"
PROGRAMS = {
    "aspis_pool": "FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t",
    "aspis_r1_cost_probe_program": "ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq",
    "aspis_registry": "9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q",
    "aspis_upload": "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5",
}


def address(raw):
    n = int.from_bytes(raw, "big")
    text = ""
    while n:
        n, i = divmod(n, 58)
        text = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"[i] + text
    return "1" * (len(raw) - len(raw.lstrip(b"\0"))) + text


def accounts(keys):
    request = dict(jsonrpc="2.0", id=1, method="getMultipleAccounts",
                   params=[keys, dict(encoding="base64", commitment="finalized")])
    response = json.loads(subprocess.check_output([
        "curl", "-fsS", "--max-time", "60", "https://api.devnet.solana.com",
        "-H", "Content-Type: application/json", "-d", json.dumps(request)]))
    if "error" in response:
        raise SystemExit(response["error"])
    result = response["result"]
    return result["context"]["slot"], dict(zip(keys, result["value"], strict=True))


def read(rows, key, owner, prefix, executable=False):
    row = rows[key]
    if not row or row["owner"] != owner or row["executable"] != executable:
        raise SystemExit(f"Unexpected account {key}")
    data = base64.b64decode(row["data"][0], validate=True)
    if not data.startswith(prefix):
        raise SystemExit(f"Unexpected format for {key}")
    return data


def program_data(rows, key):
    return address(read(rows, key, LOADER, b"\x02\0\0\0", True)[4:])


def main():
    keys = list(PROGRAMS.values())
    _, initial = accounts(keys)
    pointers = [program_data(initial, key) for key in keys]
    receipt = json.loads(Path("review/devnet.json").read_text())
    # Registry, verifier entry and pool master in the archived withdrawal.
    tx = receipt["transaction"]["message"]["accountKeys"]
    registry, entry, master = tx[13], tx[16], tx[15]
    slot, rows = accounts(keys + pointers + [registry, entry, master])
    report = dict(utc=datetime.now(timezone.utc).isoformat(timespec="seconds"), slot=slot, programs={})
    mismatches = []
    snapshot = json.loads(Path("review/authorities.json").read_text())
    for (name, key), pointer in zip(PROGRAMS.items(), pointers):
        if program_data(rows, key) != pointer:
            raise SystemExit(f"ProgramData changed for {key}")
        data = read(rows, pointer, LOADER, b"\x03\0\0\0")
        if data[12] not in (0, 1) or data[45:49] != b"\x7fELF":
            raise SystemExit(f"Invalid ProgramData for {key}")
        digest = hashlib.sha256(data[45:]).hexdigest()
        if name == "aspis_registry":
            # The immutable registry predates the current v0 build.
            record = Path("build/proofs/frozen-pin/pin/PIN-RECORD.md").read_text()
            matches = f"Registry (`aspis_registry.so`): `{digest}`" in record
        else:
            script = "build-programs.sh" if name == "aspis_upload" else "build-programs-devnet.sh"
            matches = f"{digest}  {name}.so" in Path("build/programs", script).read_text().splitlines()
        if not matches:
            mismatches.append(name + " build hash")
        report["programs"][name] = dict(program=key, programData=pointer,
            deployed=int.from_bytes(data[4:12], "little"),
            upgradeAuthority=address(data[13:45]) if data[12] else None, sha256=digest)
    read(rows, master, keys[0], b"ASM8")
    reg = read(rows, registry, keys[2], b"ASR2\x03")
    item = read(rows, entry, keys[2], b"ASE2\x03")
    if (len(reg) != 256 or len(item) != 320 or address(reg[8:40]) != master
            or item[8:40] != reg[8:40] or address(item[40:72]) != keys[1]
            or address(item[168:200]) != pointers[1]
            or item[200:232].hex() != report["programs"]["aspis_r1_cost_probe_program"]["sha256"]
            or bool(reg[5] & 2) != (reg[40:72] == bytes(32))):
        raise SystemExit("Unexpected registry or verifier entry")
    report["registry"] = dict(account=registry, pool=master, entry=entry,
                            authority=None if reg[5] & 2 else address(reg[40:72]))
    for name, details in report["programs"].items():
        if details != snapshot["programs"][name]:
            mismatches.append(name + " deployment")
    if report["registry"] != snapshot["registry"]:
        mismatches.append("registry account")
    print(json.dumps(report, indent=2))
    if mismatches:
        raise SystemExit("Changed: " + ", ".join(mismatches))


if __name__ == "__main__":
    main()
