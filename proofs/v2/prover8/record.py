"""Generate Lean constants and digest checks for the recorded statement."""
import argparse
import runpy
import struct
from hashlib import sha256
from pathlib import Path

base = Path(__file__).resolve().parents[1]
fixture = base / "b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.statement.bin"


sha = runpy.run_path(str(base / 'prover-refine2/simd-diff/gen_cases.py'))


def literal(data):
    return "[" + ",".join(str(b) for b in data) + "]"


def blocks(out, name, data, inp):
    padded = data + b"\x80" + bytes((55-len(data)) % 64) + struct.pack(">Q", len(data)*8)
    state = sha["IV"]
    n = len(padded) // 64
    out.append(f"private def {name}S0 := initial")
    for i in range(n):
        block = padded[64*i:64*i+64]
        state = sha["compress"](state, block)
        out.append(f"""private def {name}B{i} : Bytes := {literal(block)}
private def {name}S{i+1} : State := #{literal(state)}
private theorem {name}Step{i} : compress {name}S{i} {name}B{i} = {name}S{i+1} := by
  decide +kernel""")
    if struct.pack(">8I", *state) != sha256(data).digest():
        raise ValueError(name)
    bs = " ++ (".join(f"{name}B{i}" for i in range(n)) + " ++ []" + ")" * (n-1)
    out.append(f"""def {name}Bytes : Bytes := {literal(sha256(data).digest())}
theorem {name}_hash : Sha256.hashBytes ({inp}) = {name}Bytes := by
  let bs := {bs}
  have chain : process initial {n} bs = {name}S{n} := by
    unfold bs""")
    out.extend(f"    refine block_step (b := {name}B{i}) (n := {n-1-i}) rfl {name}Step{i} ?_"
               for i in range(n))
    out.append(f"""    rfl
  have pad : Sha256.padMessage ({inp}) = bs := by unfold bs; decide +kernel
  exact (finish (n := {n}) pad (by unfold bs; decide +kernel) chain).trans
    (show output {name}S{n} = {name}Bytes by decide +kernel)
#print axioms {name}_hash""")


def source():
    msg = fixture.read_bytes()
    if sha256(msg).hexdigest() != "b547173079cf496291d996b6fc7d08e73d9c7561e7d32b709783d9b7f3d4b4dd":
        raise ValueError("unexpected statement")
    chunks = [literal(msg[i:i+64]) for i in range(0, len(msg), 64)]
    out = ["""import Blocks8
namespace V2.Prover8
open V2.ProverRefine2 V2.Sound.RO V2.Sound.RO.Exchange
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def recorded : Bytes := List.flatten [
  """ + ",\n  ".join(chunks) + "]"]
    for name, domain in [("public", ""), ("maskNonce","mask-nonce"),
                         ("leafSeed","leaf-seed"), ("fieldEntropy","field-entropy")]:
        prefix = b"UNPROVED:V2:F5W24:fixture-" + domain.encode() if domain else b""
        data = prefix + bytes([1])*32 + msg + bytes([2]) if domain else msg
        inp = f"{literal(prefix)} ++ List.replicate 32 1 ++ recorded ++ [2]" if domain else "recorded"
        blocks(out, name, data, inp)
    return "\n\n".join(out) + "\nend V2.Prover8\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = source()
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("recorded source differs")
    else:
        args.output.write_text(data)
