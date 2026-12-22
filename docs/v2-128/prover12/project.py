"""Adapt the existing projection induction to the prover translation."""
import argparse
from pathlib import Path


def generate(src):
    p = (src / "ProjectedRefine.lean").read_text()
    q = (src / "CheckedGeometry.lean").read_text()
    body = p[p.index("def CircleProjOK"):p.index("theorem source_rho_powers")]
    body = (body.replace("(x : Bytes) (lines : Fin 21 → Line₁)", "")
            .replace("GeoValues x lines geo", "Valid geo")
            .replace("projected_f5_loop_refines x lines", "projected_f5_loop_refines")
            .replace("OK lines w", "OK atLine w")
            .replace("hrowGeo⟩ := hgeo.2.2 idx", "hrowGeo,_,_⟩ := hgeo.2.2 idx hlt")
            .replace("⟨_, _, i", "⟨i")
            .replace("⟨_, _, lz", "⟨lz")
            .replace("hrowGeo.1 ", "hrowGeo ")
            .replace(" := scale ", " := V2.Prover8.Term.scale "))
    return """import Geometry12
namespace V2.Prover12.Geo
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run V2.Prover8.Witness
open V2.ProverRefine2 V2.ProverRefine4
open aspis_core.field aspis_core.field.quintic f5w24_one_tx f5w24_format
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev inc (i : Usize) := Usize.wrapping_add i 1#usize

theorem quarter_base : absM31 weights.QUARTER * 4 = (1 : M) := by
  unfold weights.QUARTER
  decide +kernel

""" + q[q.index("theorem vec_push_ok"):q.index("abbrev InvRow")] + \
        p[p.index("theorem quarter_canon"):p.index("theorem four_ne_f")] + \
        p[p.index("theorem quarter_f"):p.index("theorem four_ne_g")] + \
        p[p.index("theorem range_next_lt"):p.index("theorem powers_f_loop_refines")] + body + """
abbrev w := V2.Prover9.weights recorded rho

theorem projected (g : QueryGeometryF5) (valid : Valid g) :
    ∃ p, projected_f5 w g = Result.ok (.Ok p) ∧ CircleProjOK atLine w p.circle 21 ∧
      LineProjOK atLine w p.line 21 := by
  refine projected_f5_refines w ?_ g valid
  intro i hi
  have h := (powers_f_refines 21#usize (by decide) (by decide) recorded.rho rho).choose_spec.2.1
  exact ⟨_,List.getElem?_eq_getElem (by rw [w.property]; exact hi),h ⟨i,hi⟩⟩

#print axioms projected
end
end V2.Prover12.Geo
"""


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("src", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    file = args.src / "Projection12.lean"
    data = generate(args.src)
    if args.check:
        if file.read_text() != data:
            raise ValueError(file.name)
    else:
        file.write_text(data)
