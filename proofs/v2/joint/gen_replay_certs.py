"""Generate bounded Poseidon2-24 Lean certificates for the real PIN-4 linked chain fixtures
matching D1Replay.offers 0 (transfer 1000 -> 600 + 363 + 37) and D1Replay.offers 1
(withdrawal 363 -> 250 + 76 + 37) at git commit 04c6181ea224057e652a7abdb7fd77b83e4b8309.

Uses @poseidonBlockNat_steps2 from d1inst.Cells (standard axioms only, no native_decide).
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2_ROOT = HERE.parent
CHAIN_COMMIT = "04c6181ea224057e652a7abdb7fd77b83e4b8309"

sys.path.insert(0, str(V2_ROOT / "d1inst"))
from capture import external, constants, P  # noqa: E402

FULL, PARTIAL, _, _ = constants()


def rounds(z, m):
    z = external([(v + (m[i] if i < len(m) else 0)) % P for i, v in enumerate(z)])
    yield z[:]
    for j in range(0, 8, 2):
        if j == 4:
            for i, k in enumerate(PARTIAL):
                z[0] = pow(z[0] + k, 5, P)
                total = sum(z)
                z = [(total + (-2 if u == 0 else 2 ** (u - 1)) * v) % P for u, v in enumerate(z)]
                if i % 2:
                    yield z[:]
        for c in FULL[j : j + 2]:
            z = external([pow(a + k, 5, P) for a, k in zip(z, c)])
        yield z[:]


def git_json(fn: str) -> dict:
    raw = subprocess.check_output(
        ["git", "show", f"{CHAIN_COMMIT}:docs/v2-128/pin4/chain-fixtures/{fn}"],
        cwd=HERE,
    )
    return json.loads(raw)


def pub_arr(name: str) -> list[int]:
    txt = (V2_ROOT / "d1replay" / "Public.lean").read_text()
    m = re.search(rf"def {name}Arr : Array Nat := #\[([^\]]+)\]", txt)
    assert m, f"Missing {name}Arr"
    return [int(x.strip()) for x in m.group(1).split(",")]


HEADER = """
noncomputable section
namespace V2Model.B3.Together.Replay
open V2.Redirect V2.Sound V2.Redirect2 V2.ZK.P15 V2Model.FG
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24
open V2Model.D1Inst.Chain (dig start tag initial reads step low ownerMsg depositMsg headMsg tailMsg note serial salt packed)
open V2Model.D1Inst (poseidonBlockNat_steps2)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
"""

END = "\nend V2Model.B3.Together.Replay\n"


def emit_block(name: str, init_expr: str, state: list[int], msg: list[int]) -> tuple[str, list[int]]:
    steps = list(rounds(state, msg))
    assert len(steps) == 16
    out = steps[-1]
    lines = [
        f"def {name} : List ℕ := {out}",
        f"theorem {name}Cert : poseidonBlockNat {init_expr} {msg} = {name} :=",
        f"  @poseidonBlockNat_steps2 {init_expr} {msg}",
    ]
    for st in steps[:-1]:
        lines.append(f"    {st}")
    lines.append(f"    {name}")
    lines.append("    " + " ".join(["(Eq.refl _)"] * 16))
    return "\n".join(lines) + "\n", out


def emit_nc(name: str, l_expr: str, l: list[int], r_expr: str, r: list[int]) -> tuple[str, list[int]]:
    init_state = list(l[:10]) + list(r[:10]) + [0, 0, 0, 0x41531005]
    steps = list(rounds(init_state, [0] * 14))
    assert len(steps) == 16
    out = steps[-1]
    init_expr = f"(ncTag {l_expr} {r_expr})"
    lines = [
        f"def {name} : List ℕ := {out[:10]}",
        f"def {name}Full : List ℕ := {out}",
        f"theorem {name}Cert : poseidonBlockNat {init_expr} [0,0,0,0,0,0,0,0,0,0,0,0,0,0] = {name}Full :=",
        f"  @poseidonBlockNat_steps2 {init_expr} [0,0,0,0,0,0,0,0,0,0,0,0,0,0]",
    ]
    for st in steps[:-1]:
        lines.append(f"    {st}")
    lines.append(f"    {name}Full")
    lines.append("    " + " ".join(["(Eq.refl _)"] * 16))
    lines.append(
        f"theorem {name}Eq : modelPoseidon24Ops.nodeCompress (dig {l_expr}) (dig {r_expr}) = dig {name} :="
    )
    lines.append(f"  ncStep _ _ {name}Cert |>.trans (funext (by decide : ∀ i : Fin 10, dig {name}Full i = dig {name} i))")
    return "\n".join(lines) + "\n", out[:10]


def main() -> None:
    cs = git_json("chain_summary.json")
    s1 = git_json("step1_deposit_A.json")
    s2 = git_json("step2_transfer_A_to_R_C1.json")
    s3 = git_json("step3_withdrawal_C1_to_C2.json")

    sk = cs["accounts"]["account_1_nullifier_key"]["limbs_m31"]
    pk_exp = cs["accounts"]["account_1_owner_key"]["limbs_m31"]
    pk2 = cs["accounts"]["account_2_owner_key"]["limbs_m31"]
    data: dict[str, list[int]] = {"sk": sk, "pk2": pk2}

    # --- ReplayStep1.lean: pk, dep, cmA ---
    buf = "import d1inst.Cells\n" + HEADER
    buf += """
def ncTag (l r : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin 24 =>
    if i.val < 10 then l.getD i.val 0
    else if i.val < 20 then r.getD (i.val - 10) 0
    else if i.val = 23 then 0x41531005
    else 0)

private theorem ncInitial (l r : List ℕ) :
    StateMatches (fun i =>
      if hi : i < 10 then dig l ⟨i, hi⟩
      else if hi2 : i < 20 then dig r ⟨i - 10, by omega⟩
      else if i = 23 then (0x41531005 : M)
      else 0) (ncTag l r) := by
  suffices ∀ i : Fin 24,
      (if hi : i.val < 10 then dig l ⟨i.val, hi⟩
       else if hi2 : i.val < 20 then dig r ⟨i.val - 10, by omega⟩
       else if i.val = 23 then (0x41531005 : M)
       else 0) = (((ncTag l r).getD i.val 0 : ℕ) : M) by
    exact fun i hi => this ⟨i, hi⟩
  intro i
  fin_cases i <;> simp [ncTag, dig] <;> rfl

theorem ncStep (l r : List ℕ) {t : List ℕ}
    (u : poseidonBlockNat (ncTag l r) [0,0,0,0,0,0,0,0,0,0,0,0,0,0] = t) :
    modelPoseidon24Ops.nodeCompress (dig l) (dig r) = dig t := by
  have hzero : reads (fun _ => 0) [0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
    intro i; fin_cases i <;> rfl
  exact low (step (fun _ => 0) (ncInitial l r) hzero u)
"""
    buf += f"def sk : List ℕ := {sk}\ndef pk2 : List ℕ := {pk2}\n"
    txt, data["pk"] = emit_block("pk", "(tag 0x41530001 10)", [0]*14 + [0x41530001, 10] + [0]*8, sk)
    assert data["pk"][:10] == pk_exp
    buf += txt
    txt, data["dep"] = emit_block("dep", "(tag 0x41530006 2)", [0]*14 + [0x41530006, 2] + [0]*8, [0, 0])
    assert data["dep"][:10] == s1["opened_note_A"]["salt"]["limbs_m31"]
    buf += txt
    buf += """theorem pkEq : owner (dig sk) = dig pk :=
  low (step (ownerMsg (dig sk)) (initial _ _) (by decide) pkCert)
theorem depEq : v2FaerieSaltSpec.depositSalt 0 0 = dig dep :=
  low (step (depositMsg 0 0) (initial _ _) (by decide) depCert)
"""
    txt, data["cmAMid"] = emit_block("cmAMid", "(tag 0x41530003 22)", [0]*14 + [0x41530003, 22] + [0]*8, data["pk"][:10] + data["dep"][:4])
    buf += txt
    txt, data["cmA"] = emit_block("cmA", "cmAMid", data["cmAMid"], data["dep"][4:10] + [1000, 77])
    assert data["cmA"][:10] == s1["opened_note_A"]["commitment"]["limbs_m31"]
    buf += txt
    buf += """theorem cmAEq : modelPoseidon24Ops.noteCommitment (dig pk) ((1000 : ℕ) : M) 77 (dig dep) = dig cmA :=
  note _ _ 1000 (by decide) (by decide) cmAMidCert cmACert
#print axioms pkEq
#print axioms depEq
#print axioms cmAEq
"""
    (HERE / "ReplayStep1.lean").write_text(buf + END)

    # --- ReplayStep2.lean: nfA, chg1, rec1, cmR, cmC1 ---
    buf = "import joint.ReplayStep1\n" + HEADER
    txt, data["nfAMid"] = emit_block("nfAMid", "(tag 0x41530002 20)", [0]*14 + [0x41530002, 20] + [0]*8, sk + data["dep"][:4])
    buf += txt
    txt, data["nfA"] = emit_block("nfA", "nfAMid", data["nfAMid"], data["dep"][4:10])
    assert data["nfA"][:10] == s2["nullifier"]["limbs_m31"]
    buf += txt
    buf += """theorem nfAState : StateMatches (nullifierFinalState (dig sk) (dig dep)) nfA :=
  serial _ _ (by decide) (by decide) nfAMidCert nfACert
theorem nfAEq : modelPoseidon24Ops.nullifierHash (dig sk) (dig dep) = dig nfA := low nfAState
"""
    for idx, (label, exp_key) in enumerate((("chg1", "change_salt"), ("rec1", "recipient_salt"))):
        txt, out = emit_block(label + "Out", "nfA", data["nfA"], [0x41530007 + idx])
        buf += txt
        packed = out[10:14] + out[:6]
        assert packed == s2["derived_salts"][exp_key]["limbs_m31"]
        data[label] = packed
        rb = "false" if idx == 0 else "true"
        buf += f"""def {label} : List ℕ := {packed}
theorem {label}Eq : FG.d1 {rb} (dig sk) (dig dep) = dig {label} := by
  have eq := salt {rb} nfAState (by decide) {label}OutCert
  exact eq.trans (funext (by decide : ∀ i, packed {label}Out i = dig {label} i))
"""
    for name, owner_name, val, salt_name, exp in (
        ("cmR", "pk2", 600, "rec1", s2["opened_output_note_R"]["commitment"]["limbs_m31"]),
        ("cmC1", "pk", 363, "chg1", s2["opened_output_note_C1"]["commitment"]["limbs_m31"]),
    ):
        txt, data[name + "Mid"] = emit_block(name + "Mid", "(tag 0x41530003 22)", [0]*14 + [0x41530003, 22] + [0]*8, data[owner_name][:10] + data[salt_name][:4])
        buf += txt
        txt, data[name] = emit_block(name, name + "Mid", data[name + "Mid"], data[salt_name][4:10] + [val, 77])
        assert data[name][:10] == exp
        buf += txt
        buf += f"""theorem {name}Eq : modelPoseidon24Ops.noteCommitment (dig {owner_name}) (({val} : ℕ) : M) 77 (dig {salt_name}) = dig {name} :=
  note _ _ {val} (by decide) (by decide) {name}MidCert {name}Cert
"""
    buf += "#print axioms nfAEq\n#print axioms chg1Eq\n#print axioms rec1Eq\n#print axioms cmREq\n#print axioms cmC1Eq\n"
    (HERE / "ReplayStep2.lean").write_text(buf + END)

    # --- ReplayStep3.lean: nfB, chg2, cmC2 ---
    buf = "import joint.ReplayStep2\n" + HEADER
    txt, data["nfBMid"] = emit_block("nfBMid", "(tag 0x41530002 20)", [0]*14 + [0x41530002, 20] + [0]*8, sk + data["chg1"][:4])
    buf += txt
    txt, data["nfB"] = emit_block("nfB", "nfBMid", data["nfBMid"], data["chg1"][4:10])
    assert data["nfB"][:10] == s3["nullifier"]["limbs_m31"]
    buf += txt
    buf += """theorem nfBState : StateMatches (nullifierFinalState (dig sk) (dig chg1)) nfB :=
  serial _ _ (by decide) (by decide) nfBMidCert nfBCert
theorem nfBEq : modelPoseidon24Ops.nullifierHash (dig sk) (dig chg1) = dig nfB := low nfBState
"""
    txt, out = emit_block("chg2Out", "nfB", data["nfB"], [0x41530007])
    buf += txt
    packed = out[10:14] + out[:6]
    assert packed == s3["derived_salts"]["change_salt"]["limbs_m31"]
    data["chg2"] = packed
    buf += f"""def chg2 : List ℕ := {packed}
theorem chg2Eq : FG.d1 false (dig sk) (dig chg1) = dig chg2 := by
  have eq := salt false nfBState (by decide) chg2OutCert
  exact eq.trans (funext (by decide : ∀ i, packed chg2Out i = dig chg2 i))
"""
    txt, data["cmC2Mid"] = emit_block("cmC2Mid", "(tag 0x41530003 22)", [0]*14 + [0x41530003, 22] + [0]*8, data["pk"][:10] + data["chg2"][:4])
    buf += txt
    txt, data["cmC2"] = emit_block("cmC2", "cmC2Mid", data["cmC2Mid"], data["chg2"][4:10] + [76, 77])
    assert data["cmC2"][:10] == s3["opened_output_note_C2"]["commitment"]["limbs_m31"]
    buf += txt
    buf += """theorem cmC2Eq : modelPoseidon24Ops.noteCommitment (dig pk) ((76 : ℕ) : M) 77 (dig chg2) = dig cmC2 :=
  note _ _ 76 (by decide) (by decide) cmC2MidCert cmC2Cert
#print axioms nfBEq
#print axioms chg2Eq
#print axioms cmC2Eq
"""
    (HERE / "ReplayStep3.lean").write_text(buf + END)

    # --- ReplayMerkle0/1: empty nodes 0..20 and pair leaves ---
    zero = [0] * 10
    data["zero"] = zero
    buf = "import joint.ReplayStep3\n" + HEADER + f"def zero : List ℕ := {zero}\n"
    for i in range(1, 11):
        prev = "zero" if i == 1 else f"emp{i-1}"
        txt, data[f"emp{i}"] = emit_nc(f"emp{i}", prev, data[prev], prev, data[prev])
        buf += txt
    (HERE / "ReplayEmpty0.lean").write_text(buf + END)

    buf = "import joint.ReplayEmpty0\n" + HEADER
    for i in range(11, 21):
        txt, data[f"emp{i}"] = emit_nc(f"emp{i}", f"emp{i-1}", data[f"emp{i-1}"], f"emp{i-1}", data[f"emp{i-1}"])
        buf += txt
    # Pair leaves
    txt, data["plA"] = emit_nc("plA", "cmA", data["cmA"], "zero", zero)
    assert data["plA"] == s1["opened_note_A"]["pair_leaf_digest"]["limbs_m31"]
    buf += txt
    txt, data["plT"] = emit_nc("plT", "cmR", data["cmR"], "cmC1", data["cmC1"])
    assert data["plT"] == s2["output_pair_leaf_digest"]["limbs_m31"]
    buf += txt
    txt, data["plW"] = emit_nc("plW", "cmC2", data["cmC2"], "zero", zero)
    assert data["plW"] == s3["output_pair_leaf_digest"]["limbs_m31"]
    buf += txt
    (HERE / "ReplayEmpty1.lean").write_text(buf + END)

    # --- ReplayPathA0/1: fold plA up lane 0 (20 levels) + 3 forest levels -> transferAnchor ---
    r0 = [x["limbs_m31"] for x in s1["settled_state"]["checkpoint_0_lane_roots"]]
    r1 = [x["limbs_m31"] for x in s2["settled_state"]["checkpoint_1_lane_roots"]]
    tf0 = pub_arr("transferFront0")
    ta1_exp = pub_arr("transferAfter1")
    data["tf0"] = tf0
    for i in range(8):
        data[f"r0_{i}"] = r0[i]
        data[f"r1_{i}"] = r1[i]

    buf = "import joint.ReplayEmpty1\n" + HEADER
    prev = "plA"
    for i in range(1, 11):
        emp = "zero" if i == 1 else f"emp{i-1}"
        txt, data[f"pa{i}"] = emit_nc(f"pa{i}", prev, data[prev], emp, data[emp])
        buf += txt
        prev = f"pa{i}"
    (HERE / "ReplayPathA0.lean").write_text(buf + END)

    buf = "import joint.ReplayPathA0\n" + HEADER
    for i in range(11, 21):
        emp = f"emp{i-1}"
        txt, data[f"pa{i}"] = emit_nc(f"pa{i}", prev, data[prev], emp, data[emp])
        buf += txt
        prev = f"pa{i}"
    assert data["pa20"] == r0[0], "lane0 root mismatch"
    for i in range(1, 8):
        buf += f"def r0_{i} : List ℕ := {r0[i]}\n"
    txt, data["r0_01"] = emit_nc("r0_01", "pa20", data["pa20"], "r0_1", r0[1])
    buf += txt
    txt, data["r0_23"] = emit_nc("r0_23", "r0_2", r0[2], "r0_3", r0[3])
    buf += txt
    txt, data["r0_03"] = emit_nc("r0_03", "r0_01", data["r0_01"], "r0_23", data["r0_23"])
    buf += txt
    txt, data["r0_45"] = emit_nc("r0_45", "r0_4", r0[4], "r0_5", r0[5])
    buf += txt
    txt, data["r0_67"] = emit_nc("r0_67", "r0_6", r0[6], "r0_7", r0[7])
    buf += txt
    txt, data["r0_47"] = emit_nc("r0_47", "r0_45", data["r0_45"], "r0_67", data["r0_67"])
    buf += txt
    txt, data["r0_root"] = emit_nc("r0_root", "r0_03", data["r0_03"], "r0_47", data["r0_47"])
    assert data["r0_root"] == s2["anchor_root"]["limbs_m31"], "r0_root mismatch"
    buf += txt
    (HERE / "ReplayPathA1.lean").write_text(buf + END)

    # --- ReplayPathC0/1: fold plT with tf0 up lane 2 + 3 forest levels -> withdrawalAnchor ---
    buf = "import joint.ReplayPathA1\n" + HEADER
    buf += f"def tf0 : List ℕ := {tf0}\n"
    txt, data["pc1"] = emit_nc("pc1", "tf0", tf0, "plT", data["plT"])
    assert data["pc1"] == ta1_exp, "ta1 mismatch"
    buf += txt
    prev = "pc1"
    for i in range(2, 11):
        emp = f"emp{i-1}"
        txt, data[f"pc{i}"] = emit_nc(f"pc{i}", prev, data[prev], emp, data[emp])
        buf += txt
        prev = f"pc{i}"
    (HERE / "ReplayPathC0.lean").write_text(buf + END)

    buf = "import joint.ReplayPathC0\n" + HEADER
    for i in range(11, 21):
        emp = f"emp{i-1}"
        txt, data[f"pc{i}"] = emit_nc(f"pc{i}", prev, data[prev], emp, data[emp])
        buf += txt
        prev = f"pc{i}"
    assert data["pc20"] == r1[2], "lane2 root mismatch"
    for i in (0, 1, 3, 4, 5, 6, 7):
        buf += f"def r1_{i} : List ℕ := {r1[i]}\n"
    txt, data["r1_01"] = emit_nc("r1_01", "r1_0", r1[0], "r1_1", r1[1])
    buf += txt
    txt, data["r1_23"] = emit_nc("r1_23", "pc20", data["pc20"], "r1_3", r1[3])
    buf += txt
    txt, data["r1_03"] = emit_nc("r1_03", "r1_01", data["r1_01"], "r1_23", data["r1_23"])
    buf += txt
    txt, data["r1_45"] = emit_nc("r1_45", "r1_4", r1[4], "r1_5", r1[5])
    buf += txt
    txt, data["r1_67"] = emit_nc("r1_67", "r1_6", r1[6], "r1_7", r1[7])
    buf += txt
    txt, data["r1_47"] = emit_nc("r1_47", "r1_45", data["r1_45"], "r1_67", data["r1_67"])
    buf += txt
    txt, data["r1_root"] = emit_nc("r1_root", "r1_03", data["r1_03"], "r1_47", data["r1_47"])
    assert data["r1_root"] == s3["anchor_root"]["limbs_m31"], "r1_root mismatch"
    buf += txt
    (HERE / "ReplayPathC1.lean").write_text(buf + END)

    print("Generated all 9 certificate modules successfully!")


if __name__ == "__main__":
    main()
