"""Extract the pinned certificate loop without rebuilding commitments or ranks."""
from hashlib import sha256
from pathlib import Path
import os
import sys

v2 = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(v2 / "port5b"))
import checkpoints

p = v2 / "prover-refine5"
expected = {f: h for h, f in (x.split() for x in (p / "compiled.sha256").read_text().splitlines())}
src = Path("src")
base = Path(os.environ["PIN5_BASE"]) / "src"


def read(name):
    file = name + ".lean"
    data = (checkpoints.generate((base / "AspisV2Prover/Funs.lean").read_text())
            if name == "Checkpoints6" else (p / file).read_text())
    if sha256(data.encode()).hexdigest() != expected[file]:
        raise ValueError(file)
    return data


for name in "Checkpoints6 CopyHelperRefine5 ErrorSurface5 AttemptRefine5 Prover4Base PublicBytesRefine".split():
    (src / (name + ".lean")).write_text(read(name))


def extract(name, start, end):
    data = read(name)
    a = data.index(start)
    return data[a:data.index(end, a + len(start))].rstrip() + "\n\n"


def wire(start, end):
    return extract("WireAssemblyPart1", start, end)


loop = ("import Prover4Base\n" +
        wire("import Priv3.Priv.P12.Wire", "attribute [local irreducible] fullMerkleLayer") +
        wire("private theorem quadF_ne_zero", "private theorem quintic_one_abs") +
        extract("HidingElimRefine", "theorem usize_range_next_lt'", "theorem result_ok_inj_hr") +
        extract("CommitC1C2Refine", "theorem usize_div_eq ", "private theorem sound_N_eq") +
        wire("theorem usize_add_wrap_eq", "private theorem usize_sub_wrap_eq") +
        wire("theorem vec_push_ok'", "theorem vec_index_mut_range_u8_ok") +
        wire("theorem usize_range_next_lt_w", "theorem arr_idx_w") +
        wire("private theorem basis_value_w", "private theorem openingBytes_len") +
        wire("def certSumcheckTrace", "/-- Remaining verifier equations") +
        "#print axioms cert_loop4_refines\nend\nend V2.ProverRefine4\n")
(src / "Loop8.lean").write_text(loop)

# Keep the symbolic withdrawal proof. Generate the parallel transfer case from
# the other branch of the same encoder, including its 40 byte recipient field.
sys.path.insert(0, str(v2 / "prover8"))
import encoding
import re

read("CommitFoldedAndOpenRefine")
common = encoding.source().replace("import BlockDomainRefine", "")
common = common.replace("private theorem array_index_mut_range_u8_ok",
    extract("BlockDomainRefine", "theorem slice_subslice_mut_ok", "theorem list_getElem_slice")
    + "private theorem array_index_mut_range_u8_ok")
transfer = encoding.writes(encoding.part(429,470))
transfer = re.sub(r'⟨a(\d), ha\1⟩', r'⟨a\1, ha\1, va\1⟩', transfer)
args = re.findall(r'hc\d+ := .*?\(Array.to_slice (.*?)\) \(by', transfer)
assert len(args) == 12
transfer = transfer.replace('p.delivery_digest), ?_⟩','p.delivery_digest), ?_, ?_⟩')
transfer = transfer.replace('    dsimp only\n    rw [hm0', '    · rw [hm0')
transfer += "    · simp only [" + ",\n          ".join(
    f"vs{i} {args[i]} (by decide)" for i in reversed(range(12))) + """,
          va2,va3,va4,va5,Array.repeat_val]
      rfl
"""
pay = encoding.payment().split('    obtain ⟨s0,')[0]
pay = pay[:pay.index('  let x8')] + """  let x8 := x7.take 164 ++ digestList p.recipient_commitment ++ x7.drop 204
""" + pay[pay.index('  let x10'):].replace("x9.", "x8.")
extra = (pay + transfer + encoding.statement()).replace('Withdrawal','PrivateTransfer')
extra = extra.replace("MAGIC_WITHDRAWAL_24","MAGIC_TRANSFER_24")
extra = extra.replace("statementList","transferList").replace("statement_exact","transfer_exact")
extra = extra.replace("payList","transferPay").replace("pay_exact","transfer_pay_exact")
(src / "Both8.lean").write_text(common.replace("#print axioms pay_exact",
    extra + "\n#print axioms transfer_exact\n#print axioms pay_exact"))

# Reuse the generic PROVER9 weight expressions and the table identity.
def opening(start, end):
    return extract("OpeningAndFoldRefine", start, end)


def rank(start, end):
    return extract("RankGuardsRefine", start, end)


weights = ("import Loop8\n" + rank("namespace V2.ProverRefine4", "/-! ## Rank Guards") +
    extract("SumcheckRefine", "def succCarry", "/-- **Headline `successor_point_f") +
    extract("SumcheckRefine", "def mleWeight", "/-- Multilinear extension") +
    opening("def iterDoubleF", "theorem double_x_f_refines") +
    opening("def s2InactiveBit", "/-- Combined kappa") +
    opening("def permVal", "\n\n") +
    opening("def dualRawWeightG", "/-- **Headline") +
    rank("theorem tauRowNat_eq_row", "theorem isActiveMask24_eq_not_inactive_all") +
    rank("private theorem iterDoubleF_eq_iterate", "/-! ### 3.") +
    "#print axioms rawWeightF_eq_concrete_W\nend\nend V2.ProverRefine4\n")
(src / "Weights8.lean").write_text(weights)

for name in ("MerkleTreeRefine", "CircleOrderAndSimd", "FastDomainRefine"):
    (src / (name + ".lean")).write_text(read(name))

header = wire("namespace V2.ProverRefine4", "attribute [local irreducible] fullMerkleLayer")
hints = ("import Loop8\nimport FastDomainRefine\n" + header +
    extract("SumcheckRefine", "private theorem m31_one_canon", "private theorem usize_range_next_lt") +
    extract("SumcheckRefine", "theorem m31_pow_refines", "/-! ### 2.") +
    wire("def ResultIsErrSpec", "private theorem usize_add_checked_ok") +
    wire("private theorem usize_mul_checked_ok", "theorem usize_add_wrap_eq") +
    wire("private theorem usize_eq_ok", "theorem fmt_ood_endpoints_bytes") +
    wire("private theorem fmt_geometry_bytes", "private theorem fmt_semantic_bytes") +
    wire("theorem arr_idx_w", "private theorem arr_idx_mut_w") +
    wire("theorem exchange_line_val", "/-! ### 6.") +
    "#print axioms geometry_row_refines\n#print axioms compute_geometry_hints_f5_refines\n"
    "end\nend V2.ProverRefine4\n")
(src / "Hints8.lean").write_text(hints)

# Make the inverse basis calculation available to the vector constructors.
basis = ("import Loop8\n" + header +
    wire("private theorem basis_value_w", "private theorem quinticBytes_eq_basis").replace(
        "private theorem basis_value_w", "theorem basis_value8") +
    "#print axioms basis_value8\nend\nend V2.ProverRefine4\n")
(src / "Basis8.lean").write_text(basis)

claims = ("import Loop8\n" + header +
    wire("private theorem basis_value_w", "private theorem openingBytes_len").replace(
        "private theorem decicBytes_eq_basis", "theorem bytes_basis8") +
    wire("theorem claims_bytes_g_refines", "/-- Pure 6-round") +
    "#print axioms bytes_basis8\n#print axioms claims_bytes_g_refines\nend\nend V2.ProverRefine4\n")
(src / "Claims8.lean").write_text(claims)

# The symbolic part of PROVER9's final_words.py does not need the fixture.
source9 = (v2 / "prover9/final_words.py").read_text()
extract9 = source9[source9.index("private theorem extract"):source9.index("theorem last_frame")]
codec = ("import Loop8\n" + header +
    wire("private theorem slice_index_range_u8_ok", "theorem usize_range_next_lt_w") +
    wire("private theorem u32_from_le_of_le32", "/-! ### 3.") +
    extract9.replace("private theorem extract", "theorem extract40") +
    "#print axioms extract40\n#print axioms field_g_refines\nend\nend V2.ProverRefine4\n")
(src / "Codec8.lean").write_text(codec)
