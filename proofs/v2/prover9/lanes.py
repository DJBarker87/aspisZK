"""Port the PIN-5 verifier's arithmetic source proofs to the prover namespace."""
from recording import emit, prior
from terminal import part
import re

header = """
namespace V2.Prover8.Term
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_core.field.quintic aspis_core.field.decic
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_copy
open aspis_statement.pool_v1.f5w24_terminal aspis_statement.pool_v1.f5w24_poseidon
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

"""
end = """
end
end V2.Prover8.Term
"""

aliases = """
open Lean in
run_cmd do
  for n in [`Fits,`cap,`wide,`product_fit,`sum_fit,`fold_fit,`six_fit,`widen,`reduce_fit,
            `fold64,`fold_eq,`fold_val,`mersenneFold_residue,`mersenneFold_u64_bound,
            `red1_refines,`mersenneFold,`root5,`raw_product] do
    let decl := mkPrivateNameCore `QuinticArith (`V2.ProverRefine3 ++ n)
    unless (← getEnv).contains decl do throwError "missing {decl}"
    modifyEnv fun env => Lean.addAlias env (`V2.Prover8.Term ++ n) decl

"""


def module(deps, body):
    return ("".join("import "+m+"\n" for m in deps.split()) + header +
            body.replace("AspisV2.", "AspisV2Prover.") + end)


def sources():
    helpers = (aliases.replace(",`raw_product", "") + part("Horner", "theorem addend", "theorem f_mul_add") +
               part("PoseidonArithmetic", "theorem power_five", "#print axioms") +
               part("PrepMultiply", "theorem prepared_mul ", "theorem prepared_mul_add") +
               part("ProjectedRefine", "theorem vec_index_ok", "theorem array_index_of_getElem?") +
               part("ProjectedRefine", "theorem array_update_ok", "theorem powers_f_loop_refines") +
               "theorem canon_quintic_zero : CanonF Quintic.ZERO := quintic_zero_canon\n" +
               "theorem absF_zero : absF Quintic.ZERO = 0 := quintic_zero_abs\n" +
               "#print axioms reduce_twice\n#print axioms prepared_mul\n")
    yield "Arithmetic9", module("Suffix8", helpers)
    dense = part("DenseFinish", "theorem dense_finish", "theorem dense_canonical")
    dense += part("JointBaseRefine", "def DenseVal", "def openingWord").replace("Refine.cap","cap")
    yield "Dense9", module("Arithmetic9", aliases+dense+"#print axioms dense_done\n")
    sel = part("SelectorsRefine", "theorem usize_mul_val_lt", "private theorem equality_value_loop_refines")
    sel += part("SelectorsRefine", "def DigestM31Match", "#print axioms")
    sel += "\n#print axioms boxed_at_point_refines\n#print axioms selectors_active_refines\n"
    yield "Selectors9", module("Dense9", aliases+sel)


    inversion = part("Norm","theorem scale ", "theorem norm_limb") + """
theorem outcome {α : Type} (r : Result α) :
    r = .div ∨ (∃ e, r = .fail e) ∨ ∃ a, r = .ok a := by
""" + part("ExecutionTotal","  cases r with\n  | div => exact .inl rfl", "theorem realised_loop") + part("DenseFinish","theorem bind_result","theorem dense_finish")
    yield "Inversion9", module("Selectors9",aliases+inversion+"#print axioms bind_result\n")
    for name, src, start in [
        ("Copy9", "CopyPairRefine", "private theorem from_usize_u8_val"),
        ("Semantic9", "SemanticPackedRefine", "def PackedOK"),
    ]:
        body = part(src, start, "\nend\nend V2.Refine").replace("Refine.cap", "cap")
        yield name, module("Inversion9", aliases+body)
    poseidon = "open aspis_statement.poseidon24\n"
    extra = aliases.replace("[`Fits,", "[`plus,`plus_ok,`Fits,")
    layers = [("PoseidonDot","def shift24"),("PoseidonLanes","abbrev Lanes"),
              ("PoseidonStep","def nonlinear24"),("PoseidonLoop","theorem nonlinear_loop"),
              ("LaneLoop","abbrev State24"),("FullSecond","def initial3"),
              ("LeadingRate","theorem add_constant"),("LeadingPowers","def initial0")]
    def rename(body):
        return re.sub(r"\bLanes\b","Lanes24",body.replace("Refine.cap","cap").replace("V2.Refine.read_at","read_at"))
    stack = "".join(part(n,start,"#print axioms") for n,start in layers)
    yield "Layers9", module("Inversion9", extra+poseidon+rename(stack)+"#print axioms leading_second\n")
    quad = part("PoseidonQuadRefine","abbrev Vector24","\nend\nend V2.Refine")
    yield "Quad9", module("Layers9",extra+poseidon+"abbrev inc (i : Usize) := Usize.wrapping_add i 1#usize\n"+rename(quad))


    total = part("RowSamples","theorem array_update_eq","theorem row_body_updates")
    total += part("rev/RevSemantic","def DropScratchRawOk","theorem absG_injective")
    total += part("rev/RevSemantic","private theorem from_elem_ok_rev", "private theorem term_loop1_total")
    yield "Total9", module("Copy9", aliases+total+"#print axioms evaluate_pair_with_selectors_24_total\n")


if __name__ == "__main__":
    emit(sources())
