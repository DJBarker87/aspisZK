"""Stage changed proof sources on a hash-checked main_cone10/src, with no objects."""
from hashlib import sha256
from pathlib import Path
import json
from codec_port import decode_asset, encode_magic
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Enable assertions")
p = Path(__file__).resolve().parent
v = p.parent
reference, joint, dst = map(Path, sys.argv[1:])
dst.mkdir()


def check(base, name):
    result = {}
    for line in (p / name).read_text().splitlines():
        want, path = line.split()
        source = base / path
        assert source.is_file() and sha256(source.read_bytes()).hexdigest() == want, path
        result[path] = source.read_text()
    return result


def sub(s, old, new, n=1):
    assert s.count(old) == n, (old, s.count(old))
    return s.replace(old, new)


def section(s, a, b, fn):
    i = s.index(a)
    j = s.index(b, i)
    return s[:i] + fn(s[i:j]) + s[j:]


def emit(name, text):
    f = dst / name
    f.parent.mkdir(exist_ok=True, parents=True)
    assert not f.exists()
    f.write_text(text)


inputs = check(reference, "cone-inputs.sha256")
for path, source in check(joint, "joint.sha256").items():
    emit(path, source)
emit("Vault7.lean", (p / "proofs/Vault7.lean").read_text())
genesis = "f10/Genesis.lean"
emit(genesis, sub(inputs[genesis], "bump := pl.master_bump", """bump := pl.master_bump
      vault_authority_bump := pl.vault_authority_bump"""))
readback = "f10/Readback.lean"
s = inputs[readback]
for args in ("key identity amount plan", "key identity amount plan slice start t"):
    s = sub(s, "{" + args + "}", "{" + args + " stored}")
for name in ("a", "slice"):
    expr = "plan_legacy_deposit_transfer_from_identity_v1 p key identity " + name + " amount"
    s = sub(s, expr, expr + " stored")
s = sub(s, "  takeCall h pair2 ha\n  obtain ⟨auth,_⟩ := pair2", "  tryValue h auth ha")
emit(readback, s)

ops = "funds11/PoolOpsRef.lean"
emit(ops, decode_asset(inputs[ops]))
history = "funds11/OrderedHistory.lean"
s = "import Vault7\n" + inputs[history]
s = section(s, "private theorem plan_legacy_withdrawal_amount_only", "def planUnitScale",
            lambda t: sub(t, "{hints : Option vault.VaultBumpHintsV1}", "{hints : Option vault.VaultBumpHintsV1} {stored : U8}"))
s = sub(s, "part destination amount hints plan}", "part destination amount hints plan stored}")
for name in ("accounts", "part"):
    args = f"program_id pool identity {name} destination amount hints"
    s = sub(s, args + " =", args + " stored =")
s = encode_magic(s)
s = sub(s, "{ bump := plan.master_bump", """{ bump := plan.master_bump
        vault_authority_bump := plan.vault_authority_bump""")
for label in ("require_initialized_empty_vault_copy_v1_sound", "require_initialized_empty_vault_sound",
              "plan_vault_initialization_sound"):
    s = sub(s, "private theorem " + label + "\n", "private theorem " + label + " {auth : PK}\n")
for args in ("p pool mintKey vaultAI vaultCopy", "p pool mintKey vaultAI", "p pool mintAI.key vaultAI vaultCopy",
             "p plan.expected_master assetMint vaultAI"):
    n = 2 if args == "p pool mintKey vaultAI" else 1
    s = sub(s, args + " =", args + (" plan.vault_authority =" if "plan." in args else " auth ="), n)
s = sub(s, "private theorem initialize_vault_account_create\n", "private theorem initialize_vault_account_create {auth authBump}\n")
s = sub(s, "    (h : processor.initialize_vault_account", """    (hAuth : vault.pool_v1_vault_authority_address p pool = .ok (auth,authBump))
    (h : processor.initialize_vault_account""")
s = sub(s, "sysAI .CreateAndInitialize =", "sysAI .CreateAndInitialize auth =")
s = sub(s, "    obtain ⟨⟨auth, authBump⟩, hAuth, h⟩ := bind_ok_inv h\n", "")
s = sub(s, "sysAI plan.vault_prep =", "sysAI plan.vault_prep plan.vault_authority =")
s = sub(s, "hM hMi hVa hTo hMKey hInitVault", "hM hMi hVa hTo hMKey (V2.Pin7.init_authority hPlan).2.1 hInitVault")
for start, end in [("private theorem plan_init_accounts_24_extract", "private theorem genesis_lane_images_24_extract"),
                   ("private theorem plan_initialize_accounts_24_master_and_vault", "private theorem finalize_initialize_w24_extract")]:
    def extra(t):
        for condition in ("↓reduceIte", "Bool.false_eq_true, ↓reduceIte"):
            suffix = " ⊢" if "master_and_vault" in start else ""
            anchor = f"    simp only [{condition}] at hPlan{suffix}\n"
            t = sub(t, anchor, anchor + "    obtain ⟨⟨_,_⟩, _, hPlan⟩ := bind_ok_inv hPlan\n" if condition.startswith("Bool")
                    else anchor + "    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan\n")
        return t
    s = section(s, start, end, extra)
emit(history, s)

# The public trace fixes the new snapshot and the three records on both sides.
with tempfile.TemporaryDirectory(dir=dst) as tmp:
    tmp = Path(tmp)
    trace = tmp / "record"
    subprocess.run([sys.executable, "-B", p / "snapshot.py", trace], check=True, stdout=sys.stderr)
    for file in ("compose4/PoolData.lean", "f10/Bytes.lean"):
        (tmp / file).parent.mkdir()
        (tmp / file).write_text(inputs[file])
    subprocess.run([sys.executable, "-B", v / "compose5/generate.py", tmp, trace], check=True)
    emit("compose5/Snapshot.lean", (tmp / "compose5/Snapshot.lean").read_text())
    data = json.loads((trace / "trace.json").read_bytes())["pool"]["pre"]["accounts"]
    arrays = {}
    for i, name in [(0,"m"), (7,"reg"), (8,"ent")]:
        arrays[name] = (trace / "bytes" / data[i]["sha256"]).read_bytes()
    arrays.update(k=arrays["m"][8:40], r216=arrays["reg"][216:248], e200=arrays["ent"][200:232])
    lines = inputs["compose6/Bytes6.lean"].splitlines()
    for n, raw in arrays.items():
        i, = [i for i, line in enumerate(lines) if line.startswith(f"def {n} := ")]
        lines[i] = f"def {n} := (Array.make {len(raw)}#usize [" + ",".join(f"{x}#u8" for x in raw) + "])"
    emit("compose6/Bytes6.lean", "\n".join(lines) + "\n")
for file in ("compose5/Identity.lean", "compose5/Registry.lean", "compose6/PValues.lean", "compose6/VValues.lean"):
    emit(file, sub(inputs[file], "⟨254#u8,⟨", "⟨254#u8,254#u8,⟨"))
mint = "compose5/Mint.lean"
s = sub(inputs[mint], "2#usize [POOL_V1_VAULT_AUTHORITY_SEED,pk_master.to_slice]",
        "3#usize [POOL_V1_VAULT_AUTHORITY_SEED,pk_master.to_slice,bump 254#u8]")
s = sub(s, """authority : solana_pubkey.Pubkey.find_program_address authSeeds (pk s program) =
    .ok ((a 14).key,254#u8)""", "authority : derived s h 14 authSeeds")
s = sub(s, "true hints =", "true hints 254#u8 =")
s = sub(s, "unfold authSeeds at find", "unfold derived authSeeds bump at find")
s = sub(s, "withdrawal_vault_authority_v1 pool_v1_vault_authority_address", "withdrawal_vault_authority_v1 stored_vault_authority")
s = sub(s, "bind_ok,find,Aeneas.Std.uncurry", "bind_ok,find,try_branch_ok")
emit(mint, s)
plan = "compose5/Plan.lean"
emit(plan, sub(inputs[plan], " hints = .ok", " hints 254#u8 = .ok", 3))
custody = "compose5/Custody.lean"
emit(custody, sub(inputs[custody], "simp only [is_withdrawal_24,", "simp only [show master.vault_authority_bump = 254#u8 from rfl,is_withdrawal_24,"))
for name in ("jointwit", "closeout7"):
    for file in (v / name).glob("*.lean"):
        emit(name + "/" + file.name, file.read_text())
for f in sorted(dst.rglob("*.lean")):
    print(sha256(f.read_bytes()).hexdigest(), "", f.relative_to(dst))
