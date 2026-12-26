"""Check the recorded key derivations and boundary draws in the Lean kernel."""
import argparse
from hashlib import sha256
from pathlib import Path
import struct
from record import base, blocks, literal


def calls():
    buf = (base / "extract6/withdrawal.roq").read_bytes()
    pos = 4
    end = pos + int.from_bytes(buf[:4], "little")
    entries = []
    while pos < end:
        size, = struct.unpack_from("<I", buf, pos)
        pos += 4
        key = buf[pos:pos+size]
        pos += size
        if sha256(key).digest() != buf[pos:pos+32]:
            raise ValueError(f"digest at call {len(entries)}")
        entries.append(key)
        pos += 32
    if pos != end or len(entries) != 14006:
        raise ValueError("record length")
    return entries


def source():
    entries = calls()
    out = ["""import Blocks8
namespace V2.Prover8
open V2.ProverRefine2 V2.Sound.RO.Exchange
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000"""]
    fixed = {"bind": 2, "maskSeed": 5, "expandStart": 6, "expandEnd": 2674,
             "saltBind": 2676, "noiseSeed": 2677, "helperSeed": 2679,
             "noiseStart": 2680, "noiseEnd": 10925}
    for j, col in enumerate(("d", "h1", "h2")):
        seed = 10926+j*1025
        fixed.update({col+"Seed": seed, col+"Start": seed+1, col+"End": seed+1024})
    for name, i in fixed.items():
        key = entries[i]
        chunks = [literal(key[k:k+64]) for k in range(0,len(key),64)]
        out.append(f"def {name}Key8 : Bytes := List.flatten [" + ",\n  ".join(chunks) + "]")
        blocks(out, name, key, name+"Key8")
    return "\n\n".join(out) + "\nend V2.Prover8\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    data = source()
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("input source differs")
    else:
        args.output.write_text(data)
