"""Instantiate both decoders on all three records in the captured withdrawal."""
from pathlib import Path
import json
import sys

base = Path(sys.argv[1])
trace = json.loads((base / "trace.json").read_bytes())
def record(i):
    a = trace["pool"]["pre"]["accounts"][i]
    return (base / "bytes" / a["sha256"]).read_bytes()

def literal(xs):
    return f"(Array.make {len(xs)}#usize [" + ",".join(f"{x}#u8" for x in xs) + "])"

m, reg, ent = (record(i) for i in (0,7,8))
data = {"m": m, "reg": reg, "ent": ent, "mint": m[104:136], "token": m[136:168], "dom": m[176:208]}
for i in (8,40,72,120,152,184,216):
    data[f"r{i}"] = reg[i:i+32]
for i in (8,40,72,104,136,168,200,232,280):
    data[f"e{i}"] = ent[i:i+32]
lines = ["""import Witness7
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
open Aeneas Aeneas.Std
namespace V2.Compose.Codec.Pin7.Observed
def seqs := Array.make 8#usize [1#u64,1#u64,2#u64,1#u64,1#u64,1#u64,1#u64,1#u64]
"""]
for field, raw in data.items():
    lines.append(f"def {field} := {literal(raw)}")
for side, ns in [("Pool", "AspisV2Pool"), ("Verifier", "AspisV2")]:
    lines.extend([f"namespace {side}Side", f"open {ns} {ns}.aspis_statement.pool_v1.pair_forest_accounts",
                  f"open {ns}.aspis_statement.pool_v1.verifier_registry", """
def master : PoolV1PairForestMasterV1 :=
  ⟨254#u8,254#u8,⟨r8,mint,token,77#u32,dom⟩,⟨3#u8,r120,r40,r72⟩,255#u8,true,2#u64,seqs⟩
def registryRow : VerifierRegistryV2 :=
  ⟨2#u8,255#u8,r8,r40,r72,1#u64,1#u64,r120,r152,r184,255#u8,r216⟩
def entryRow : VerifierRegistryEntryV2 :=
  ⟨.Active,2#u8,254#u8,e8,e40,e72,e104,e136,e168,255#u8,e200,e232,0#u64,18446744073709551615#u64,e280⟩
"""])
    for label, decoder, image, result, rules in [
            ("Master", "pool_v1_pair_forest_master_v1", "m", "master",
             f"{side}.count8, {side}.formatOK, {side}.policyOffset"),
            ("Registry", "verifier_registry_v2", "reg", "registryRow", ""),
            ("Entry", "verifier_registry_entry_v2", "ent", "entryRow", "")]:
        lines.append(f"""theorem read{label} : decode_{decoder} {image}.to_slice =
    .ok (.Ok {result}) := by
  runCodec [{rules}]
#print axioms read{label}
""")
    lines.append(f"end {side}Side")
lines.append("end V2.Compose.Codec.Pin7.Observed\n")
Path(sys.argv[2]).write_text("\n".join(lines))
