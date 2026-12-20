"""Reify the ordered digest requests of the strict V2 host translation."""
from hashlib import sha256
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
source = (root / "AspisV2/Funs.lean").read_bytes()
assert sha256(source).hexdigest() == "d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1"
inst = "aspis_coredigestDigest32Inst"
prefix = "aspis_r1_cost_probe.f5w24_"
decls = dict(re.findall(r"^def (\S+)(.*?)(?=\n\n)", source.decode(), re.M | re.S))
functions = {k: v for k,v in decls.items() if k.startswith(prefix) and inst in v}
# The two Digest32 methods each have one hashv followed by to_bytes.
# The only other direct caller belongs to the pool adapter.
all_defs = dict(re.findall(r"^def\s+(\S+)(.*?)(?=\n\n)", source.decode(), re.M | re.S))
methods = {"SolanaDigest.Insts.Aspis_coreDigestDigest32." + op for op in ("digest", "digest_into")}
direct = {k for k,v in all_defs.items() if "solana_sha256_hasher.hashv" in v}
assert direct == methods | {"r1_pool_adapter_w24.sol_hash"}
for k in methods:
    assert all_defs[k].endswith("let h ← solana_sha256_hasher.hashv parts\n  solana_hash.Hash.to_bytes h")
assert len(functions) == 48
assert sum(v.count(inst+".digest") for v in functions.values()) == 44
assert {k for k,v in all_defs.items() if k.startswith(prefix) and inst+".digest" in v} <= functions.keys()
# Every use of the dictionary is a method, a recursive translation of
# another function, or the constant error mapper of a Result.map_err.
for v in functions.values():
    program = v.split("  := do\n")[1]
    for match in re.finditer(inst, program):
        if program[match.end():].startswith(".digest"):
            continue
        caller = program[:match.start()].split()[-1].lstrip("(")
        if caller not in functions:
            assert ".closure" in caller and ".Insts." in caller
            error = all_defs[caller + ".call_once"].split("  := do\n")[1].strip()
            assert error in {"ok aspis_r1_cost_probe.verifier.Error." + kind
                             for kind in ("Allocation", "Semantic")}

names = {k: k.split('.', 2)[2].replace('.', '_') for k in functions}
pattern = r"\b(" + '|'.join(map(re.escape, functions)) + r")\b(?!\.)"
imports = ["Erase"]
groups = {}
for k,v in functions.items():
    name = names[k]
    sig,body = v.split("  := do\n")
    sig = sig.replace("{H : Type _} ("+inst+" : aspis_core.digest.Digest32 H)", "")
    sig = re.sub(r"\bH\b", "SolanaDigest", sig)
    sig = sig.replace("\n  Result ", "\n  Plan ")
    args = ' '.join(re.findall(r"\((\S+) :\s",sig.split("\n  Plan ")[0]))
    deps = list(dict.fromkeys(re.findall(pattern,body)))
    assert all(list(functions).index(d)<list(functions).index(k) for d in deps)
    expected = body.count(inst+'.digest')
    body = re.sub(pattern,lambda m: names[m[0]],body)
    body = body.replace(inst+'.digest_into','askInto').replace(inst+'.digest','askDigest')
    assert body.count("askInto ") + body.count("askDigest ") == expected
    body = body.replace(inst+')','sha)')
    body = re.sub(r"(?<=\s)"+inst+r"\b", "",body)
    body = body.replace("\n  loop\n","\n  Plan.repeatLoop\n")
    if body.startswith('  loop\n'):
        body = '  Plan.repeatLoop\n'+body[7:]
    body = re.sub(r"(?<![.\w])ok\b", "pure", body)
    body = body.replace("let pts :=", "let pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize :=")
    simps = ['erase_seq','erase_local','erase_pure','erase_loop','erase_if','erase_into','erase_ask',
             'Aeneas.Std.uncurry'] + ['back_'+names[d] for d in deps]
    extra = ""
    if len(groups) >= 3:
        simps += ['erase_uncurry','erase_tuple','erase_option','erase_result','erase_branch']
        extra = "  expandBranches\n"
    if len(groups) >= 9:
        simps += ['branch_bind','Aeneas.Std.bind_assoc']
    if name == 'read_rows_loop_body':
        simps += ['erase_dite','eq_rec_constant']
    finish = '  <;> rfl'
    if extra:
        finish = """  all_goals expandBranches
  all_goals try simp only [Option.casesOn,core.result.Result.casesOn,core.ops.control_flow.ControlFlow.casesOn]
  all_goals rfl"""
    if name == 'batch_leaf_into_f5':
        extra = '  generalize tree.val = u\n  rcases u with _ | _ | u <;> expandBranches <;>\n'
    src = f"""
def {name}{sig}  := do
{body}

theorem back_{name}{sig.split(' :'+chr(10)+'  Plan ')[0].rstrip()} :
    ({name} {args}).erase = {k} sha {args} := by
  unfold {name} {k}
{extra}  simp only [{','.join(simps)}]
{finish}

#print axioms back_{name}
"""
    group = "Observe"+str(len(groups)+1)
    groups[group] = name
    (root / (group+".lean")).write_text(f"""import {imports[-1]}{chr(10)+'import Branches' if len(groups)==4 else chr(10)+'import BranchBind' if len(groups)==10 else chr(10)+'import RowCase' if len(groups)==30 else ''}
namespace V2.Refine.Observed
open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
{src}
end
end V2.Refine.Observed
""")
    imports.append(group)
assert list(groups.values())[-1] == "verify_unobserved_with_slices"
print("Checked 48 definitions and 44 digest expressions.")
