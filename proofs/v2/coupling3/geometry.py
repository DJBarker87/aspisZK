"""Lift the PROVER12 row and projection loops to arbitrary ordered lines."""
from pathlib import Path
from hashlib import sha256
import os

here = Path(__file__).resolve().parent
src = Path("src")
frozen = {r.split()[0]: r.split()[-1] for r in
          (here.parent / "prover12/runs.tsv").read_text().splitlines()[1:]}


def read(name):
    data = (Path(os.environ["PROVER_CACHE"]) / "src" / (name + ".lean")).read_bytes()
    assert sha256(data).hexdigest() == frozen[name]
    return data.decode().replace("namespace V2.Prover12.Geo", "namespace V2.Coupling.Geo")


g = read("Geometry12").replace("import Recorded12", "open V2.Prover12.Geo")
g = g[:g.index("attribute [local")] + """
variable (atLine : Fin 21 → Line₁) (queries : Array U32 21#usize)
def inverse := (List.ofFn fun i => rowAt (atLine i)).flatten

variable (ord : ∀ j, (Exchange.line (atLine j)).val =
  (queries.val[j.val]'(by rw [queries.property]; exact j.isLt)).val)
""" + g[g.index("def PartialRows"):]
g = g.replace("recorded.queries", "queries").replace("PartialRows 21", "PartialRows atLine 21")
g = g.replace("theorem rows", "include ord in\ntheorem rows")
g = g.replace("slice inverse", "slice (inverse atLine)").replace("PartialRows idx", "PartialRows atLine idx")
g = g.replace("PartialRows next", "PartialRows atLine next").replace("∧ Valid g", "∧ Valid atLine g")
g = g.replace("rw [b,Nat.add_zero,← inverse_eq]\n      unfold Wire.hintsAt\n      rw [indices]",
              "rw [b,Nat.add_zero]")
g = g.replace("theorem checked :", """include ord in
theorem checked (hintVec : Vec U8) (inv : bytes hintVec.val = inverse atLine) :""")
g = g[:g.index("  have len : (Vec.deref")] + """
  have data : bytes (Vec.deref hintVec).val = inverse atLine := by simpa [Vec.deref] using inv
  have len : (Vec.deref hintVec).val.length = 420 := by
    have size := congrArg List.length data
    rw [bytes,List.length_map,inverse,List.length_flatten,List.map_ofFn] at size
    simpa [Function.comp_def,row_len,List.ofFn_const] using size
""" + g[g.index("  obtain ⟨xs,rem"):]
g = g.replace("exact rows xs", "exact rows atLine queries ord xs").replace("end V2.Prover12.Geo", "end V2.Coupling.Geo")
(src / "GeneralGeometry.lean").write_text(g)

p = read("Projection12").replace("import Geometry12", "import GeneralGeometry\nimport Inversion9")
p = p[:p.index("abbrev w :=")]
p = p.replace("theorem projected_f5_loop_refines ", "variable (atLine : Fin 21 → Line₁)\n\ntheorem projected_f5_loop_refines")
p = p.replace("Valid geo", "Valid atLine geo").replace("projected_f5_loop_refines w", "projected_f5_loop_refines atLine w")
p = p.replace("theorem projected_f5_refines ", "theorem projected_f5_refines")
p += """#print axioms projected_f5_refines
end
end V2.Coupling.Geo
"""
(src / "GeneralProjection.lean").write_text(p)
