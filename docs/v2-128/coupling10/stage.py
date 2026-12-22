"""Extract only natural-number arithmetic from the frontier development."""
from pathlib import Path

src = (Path(__file__).resolve().parents[1] / "funds3/AppendInvariant24.lean").read_text()
pieces = [
    ("def carryOf ", "theorem carryOf_unique "),
    ("theorem testBit_iff_div_mod ", "theorem blockStart_succ_eq"),
    ("private theorem mod_pow_eq_all_ones", "theorem succ_testBit_lt_carry"),
    ("theorem succ_testBit_eq_carry ", "/-! ## 2."),
]
out = "import Wallet9\nnamespace V2.Coupling.R3.Prepare\nset_option autoImplicit false\n"
for a, b in pieces:
    out += src[src.index(a):src.index(b)].replace("private theorem carryOf_spec", "theorem carryOf_spec")
out += """
#print axioms carryOf_spec
#print axioms succ_testBit_eq_carry
#print axioms succ_testBit_gt_carry
end V2.Coupling.R3.Prepare
"""
with Path("src/Bits10.lean").open("x") as f:
    f.write(out)
