"""Translate the public entry snapshot into Lean. Run after compose4/stage.py."""
from pathlib import Path
import json
import re
import sys
from hashlib import sha256

if not __debug__:
    raise SystemExit("Assertions required")
here = Path(__file__).resolve().parent
e = Path(sys.argv[2]) if len(sys.argv) == 3 else here / "evidence"
src = Path(sys.argv[1])
dst = src / "compose5"
dst.mkdir(exist_ok=True)
for f in here.glob("*.lean"):
    (dst / f.name).write_bytes(f.read_bytes())
for line in (e / "SHA256SUMS").read_text().splitlines():
    h, f = line.split()
    assert sha256((e / f).read_bytes()).hexdigest() == h
r = json.loads((e / "trace.json").read_text())
pre, post = (r["pool"][phase]["accounts"] for phase in ["pre","post"])
assert len(pre) == 19 and len({a["key"] for a in pre}) == 19
def blob(key):
    b = (e / "bytes" / key).read_bytes()
    assert sha256(b).hexdigest() == key
    return b

def read(a):
    b = blob(a["sha256"])
    assert len(b) == a["length"]
    return b

def literal(b):
    return f'Array.make {len(b)}#usize [' + ','.join(f'{v}#u8' for v in b) + ']'

def existing(name, b):
    file = "compose4/PoolData.lean" if name == "midVault" else "f10/Bytes.lean"
    text = (src / file).read_text().split("def " + name + " ", 1)[1].split("]",1)[0]
    assert bytes(map(int, re.findall(r"(\d+)#u8", text))) == b, name

keys = {0:"pk_master",11:"pk_mint",12:"pk_vault",13:"pk_dest",14:"pk_authority",15:"pk_token",16:"pk_payout"}
for i, name in keys.items():
    existing(name, bytes.fromhex(pre[i]["key"]))
token = {12:"vault",13:"dest",16:"payout"}
for i,n in token.items():
    existing("before_"+n,read(pre[i]))
    existing("after_"+n,read(post[i]))
existing("midVault",read(r["recipient"]["post"]["accounts"][0]))
existing("request",blob(r["verifier"]["pre"]["instruction"]))
ret = blob(r["verifier"]["post"]["return_sha256"])
existing("response",ret)
assert read(pre[10]) == ret[40:] + (here.parent/"b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin").read_bytes()
header = """import compose5.Delta
import fwd8.Fixture8
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open V2.Refine V2.Refine.Fwd8
theorem proofSize : withdrawal37.val.length = 65372 := by
  rw [← bytes_length,withdrawal_bytes,withdrawal_size]

def staged : Array U8 66220#usize :=
  Array.from (response.val.drop 40 ++ withdrawal37.val)
    (by rw [List.length_append,List.length_drop,response.property,proofSize]; rfl)

abbrev Slot := Fin 19
"""
out = [header]
names = {pre[i]["key"]:name for i,name in keys.items()}
def pubkey(x):
    if x not in names:
        names[x] = "address" + str(len(names))
        out.append(f'def {names[x]} := {literal(bytes.fromhex(x))}')
    return names[x]
pid = pubkey(r["pool"]["pre"]["program"])
out.append(f'def program := {pid}')
fields = {"address":"B32", "owner":"B32", "rentEpoch":"U64", "amount":"U64",
          "signer":"Bool", "writable":"Bool", "executable":"Bool", "contents":"Slice U8"}
rows = []
for i,a in enumerate(pre):
    assert a["index"] == i
    b = read(a)
    if i == 10:
        value = "staged"
    elif i in token:
        value = "before_"+token[i]
    else:
        value = f"data{i}"
        if i == 3:
            assert not any(b[144:])
            out.append(f'def {value} : Array U8 5184#usize := Array.from (({literal(b[:144])}).val ++ List.replicate 5040 0#u8) (by rw [List.length_append,Array.property,List.length_replicate]; rfl)')
        elif len(b) > 128:
            chunks = []
            for off in range(0,len(b),128):
                name = f"{value}_{off}"
                out.append(f"def {name} := {literal(b[off:off+128])}")
                chunks.append(name+".val")
            out.append(f"def {value} : Array U8 {len(b)}#usize := Array.from ("+
                       " ++ ".join(chunks)+") (by simp only [List.length_append,Array.property]; rfl)")
        else:
            out.append(f'def {value} : Array U8 {len(b)}#usize := {literal(b)}')
    rows.append([pubkey(a["key"]),pubkey(a["owner"]),str(a["rent_epoch"])+"#u64",
                 str(a["lamports"])+"#u64",*(str(a[k]).lower() for k in ("signer","writable","executable")),
                 value+".to_slice"])
for j,(field,typ) in enumerate(fields.items()):
    out.append(f'def {field} (i : Slot) : {typ} :=\n  match i.val with')
    for i,row in enumerate(rows):
        pat = str(i) if i < 18 else "_"
        out.append(f'  | {pat} => {row[j]}')
out.append("end V2.Compose.Step3.Capture")
(dst / "Snapshot.lean").write_text("\n".join(out)+"\n")

# Ten applications of the one-word lemma per digest. Reduce only the
# four literal bytes and the effect of a single bounded list update.
def decode(name, data, target, b):
    assert len(b) == 40
    lines = [f"theorem {name} : decode_digest24_canonical {data} = .ok (.Ok {target}) := by",
             "  unfold decode_digest24_canonical AspisV2Pool.aspis_core.field.M31.ZERO"]
    words = [0] * 10
    for i in range(10):
        cell = b[4*i:4*i+4]
        words[i] = int.from_bytes(cell,"little")
        assert words[i] < 2**31-1
        state = ",".join(f"{x}#u32" for x in words)
        args = " ".join(f"{x}#u8" for x in cell)
        lines.extend([f"  let out{i} := Array.make 10#usize [{state}]",
                      f"  refine readWord {i+1}#usize out{i} {words[i]}#u32 {args}",
                      "    (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl ?_"])
    lines.extend(["  exact readDone _ out9", f"#print axioms {name}"])
    return "\n".join(lines)

serial = read(post[4])[8:]
live = read(pre[3])[104:144]
assert live == read(pre[2])[88:128]
decoding = """import compose5.Decode
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool.aspis_statement.poseidon24 V2.Funds10.Sample
"""
(dst / "Words.lean").write_text(decoding + "\ndef rootBytes := " + literal(live) + "\n\n" +
    decode("readSerial", "serialBytes", "nf", serial) + "\n\n" +
    decode("readRoot", "rootBytes", "lane.tree.root", live) + "\nend V2.Compose.Step3.Capture\n")

# The marker seed uses four blocks of seven bytes. Each block produces
# eight 7-bit digits in descending order of significance.
digest = sha256(b"aspis-marker-seed-24"+bytes.fromhex(pre[0]["key"])+serial).digest()
lines = [decoding.replace("compose5.Decode","compose5.Pack"),
         "open AspisV2Pool.nullifier", "def seedDigest := " + literal(digest),
         "theorem packed : pack_pool_v1_pair_forest_marker_seed_v1 seedDigest = .ok markerSeed := by",
         "  unfold pack_pool_v1_pair_forest_marker_seed_v1"]
seed = bytearray(32)
for chunk in range(4):
    part = digest[7*chunk:7*chunk+7]
    word = int.from_bytes(part,"big")
    load, emit = [], []
    for i, byte in enumerate(part):
        nxt = int.from_bytes(part[:i+1],"big")
        load.append(f"    refine loadStep {i+1}#usize {byte}#u8 {nxt}#u64 (by decide) (by decide) rfl rfl rfl ?_")
    for j in range(8):
        shift = 7*(7-j)
        digit = (word >> shift) & 127
        seed[chunk*8+j] = digit
        emit.extend([f"    let s{j} := {literal(seed)}",
                     f"    refine emitStep {j+1}#usize {7-j}#usize {shift}#usize {shift}#u32 {digit}#u8 s{j}",
                     "      (by decide) (by decide) rfl rfl rfl (by apply UScalar.val_eq_imp; simp) rfl rfl ?_"])
    lines.extend([f"  let block{chunk} := {literal(seed)}",
                  f"  refine blockStep {chunk+1}#usize {word}#u64 block{chunk} (by decide) rfl ?_ ?_ ?_",
                  "  · " + load[0].strip(), *load[1:], "    exact endLoad _ _ _",
                  "  · " + emit[0].strip(), *emit[1:], "    exact endEmit _ _ _"])
assert seed == blob(r["marker"]["pre"]["instruction"])[44:76]
lines.extend(["  exact endPack _ block3","#print axioms packed","end V2.Compose.Step3.Capture"])
(dst / "Seed.lean").write_text("\n".join(lines)+"\n")
