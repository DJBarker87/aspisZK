"""Port the arithmetic of the two Horner loops to the PIN-5 prover translation."""
import argparse
from pathlib import Path

base = Path(__file__).resolve().parents[1] / "refine"


def part(name, first, last):
    src = (base / (name+".lean")).read_text()
    return src[src.index(first):src.index(last,src.index(first))]


def source():
    head = """import Evaluation7

namespace V2.Prover8.Term
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.ProverRefine2 V2.ProverRefine3
open aspis_core.field aspis_core.field.quintic aspis_statement.pool_v1.f5w24_terminal
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

-- Reuse the proved bounds for the translated limb operations.
open Lean in
run_cmd do
  for n in [`Fits,`cap,`wide,`product_fit,`sum_fit,`fold_fit,`six_fit,`widen,`reduce_fit,
            `eval5_mul,`fold64,`fold_eq] do
    let decl := mkPrivateNameCore `QuinticArith (`V2.ProverRefine3 ++ n)
    unless (← getEnv).contains decl do throwError "missing {decl}"
    modifyEnv fun env => Lean.addAlias env (`V2.Prover8.Term ++ n) decl
"""
    b = part("PrepBuild","abbrev Multiplier","#print axioms").replace("AspisV2.","AspisV2Prover.")
    d = part("PrepDot","def dotRaw","theorem scale_g")
    m = part("PrepMultiply","theorem prepared_mul_add","#print axioms")
    smaller = part("SelectorsRefine","theorem usize_sub_val_le","theorem usize_mul_val_lt")
    index = part("ProjectedRefine","theorem array_index_of_getElem?","theorem array_update_ok")
    loops = part("TerminalRefine","private theorem terminal_loop1_refines","/-! ## Section 2")
    loops = loops.replace("private theorem","theorem").replace("· simp [hn]","· simp")
    tail = """
#print axioms build_multiplier
#print axioms prepared_mul_add
#print axioms terminal_loop1_refines
#print axioms terminal_loop2_refines
#print axioms poly_ofFn_33_eval
end
end V2.Prover8.Term
"""
    return "\n".join([head,b,d,m,smaller,index,loops,tail])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    data = source()
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("terminal source differs")
    else:
        args.output.write_text(data)
