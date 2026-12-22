"""Port the symbolic COUPLING8 encoders to the joint PIN-5 imports."""
from pathlib import Path
import sys
import re

v2 = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(v2 / "prover8"))
import encoding

out = Path(sys.argv[1])
prior = v2 / "coupling8"
base = v2 / "prover-refine5"

def extract(name, start, end):
    data = (base / (name + ".lean")).read_text()
    i = data.index(start)
    return data[i:data.index(end, i+1)].rstrip()+"\n\n"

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
both = common.replace("#print axioms pay_exact",
    extra + "\n#print axioms transfer_exact\n#print axioms pay_exact")
both = both.replace("import PublicBytesRefine", "import ClientBound15").replace(
    "open V2.ProverRefine4", "").replace(" V2.ProverRefine3", "")
helpers = (extract("Prover4Base","theorem prod_bind_ok", "/-! ### 1.") +
    extract("Prover4Base","theorem usize_lt_pow_big", "theorem u64_val_lt") +
    encoding.part(30,55) + encoding.part(167,241) + encoding.part(373,417))
both = both.replace("def digestLoop",helpers+"\ndef digestLoop")
(out/"ClientBoth.lean").write_text(both)
last = "ClientBoth"
for m in ["Lists8","Trees8","Payment8","Builder8"]:
    s = (prior/(m+".lean")).read_text()
    s = "import "+last+"\n"+s[s.index("noncomputable section"):]
    s = s.replace("ProverRefine4 ", "")
    if m == "Builder8":
        s = s[:s.index("variable (D :")] + "#print axioms encoding\nend V2.Coupling.R3.Builder\n"
    last = "Client"+m
    (out/(last+".lean")).write_text(s)
