#!/usr/bin/env python3
"""Generate SumcheckDriverProverNK.lean: refines AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5
parameterized by TerminalF5W24SpecNK (instantiated by ProverCopyNK.terminal_f5w24_nk_refines)."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
SD_SRC = ROOT / "prover-refine5" / "SumcheckDriverRefine.lean"
OUT = Path(__file__).resolve().parent / "SumcheckDriverProverNK.lean"

HEADER = """import nkwallet.arith.ProverCopyNK
import SumcheckDriverRefine

/-!
# V2-PIN-8 Sumcheck Driver Refinement (`SumcheckDriverProverNK`)

Refines `AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5` under `TerminalF5W24SpecNK`,
reusing all unchanged inner helpers (`FoldedF5.new`, `prove_sumcheck_f5_loop0_loop0_loop0_loop0`,
`prove_sumcheck_f5_loop0_loop1`, `encode_record_f5`, `transcript_absorb_f5`, `claim_payload`,
`commit_helpers.empty_rows`) directly via `V2.NKWallet.Arith.ProverLeaf`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.f5w24_verify AspisV2Prover.f5w24_format
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Terminal-evaluator specification for `AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24`. -/
def TerminalF5W24SpecNK (pub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F) : Prop :=
  ∀ (claims : Array (Array Quintic 30#usize) 3#usize)
    (pt : Array Quintic 10#usize) (wide : Array Quintic 17#usize),
    (∀ (p : Fin 3) (l : Fin 30),
      CanonF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by rw [(claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).property]; exact l.isLt))) →
    (∀ i : Fin 10, CanonF (pt.val[i.val]'(by rw [pt.property]; exact i.isLt))) →
    (∀ j : Fin 17, CanonF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt))) →
    ∃ out : Quintic,
      AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims pt wide =
        Result.ok (core.result.Result.Ok out) ∧
      CanonF out ∧
      absF out = termFn
        (fun p l => absF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by rw [(claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).property]; exact l.isLt)))
        (fun i => absF (pt.val[i.val]'(by rw [pt.property]; exact i.isLt)))
        (fun j => absF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt)))
"""


def main() -> None:
    txt = SD_SRC.read_text()
    s_help = txt.index("private theorem array10_len")
    e_help = txt.index("def interp28")
    helpers = txt[s_help:e_help].strip()
    helpers = helpers.replace("row_shape_f5", "AspisV2Prover.f5w24_format.row_shape_f5")
    helpers = helpers.replace("f5w24_format.", "AspisV2Prover.f5w24_format.")
    helpers = helpers.replace("AspisV2Prover.AspisV2Prover.", "AspisV2Prover.")

    s_mid = txt.index("private theorem sumcheckTrace_zero")
    e_mid = txt.index("/-! ### 3.")
    body = txt[s_mid:e_mid].strip()

    body = body.replace("theorem prove_sumcheck_f5_refines", "theorem prove_sumcheck_f5_nk_refines")
    body = body.replace("TerminalF5W24Spec ", "TerminalF5W24SpecNK ")

    # Pin8 for prove_sumcheck_f5 and its 3 outer loops calling terminal_f5w24; AspisV2Prover for unchanged helpers
    pin8_sc = {
        "prove_sumcheck_f5_loop0_loop0_loop0.body",
        "prove_sumcheck_f5_loop0_loop0_loop0",
        "prove_sumcheck_f5_loop0_loop0.body",
        "prove_sumcheck_f5_loop0_loop0",
        "prove_sumcheck_f5_loop0.body",
        "prove_sumcheck_f5_loop0",
        "prove_sumcheck_f5",
    }
    def repl_prover(m: re.Match) -> str:
        tail = m.group(1)
        if tail in pin8_sc:
            return "AspisV2ProverPin8.f5w24_prover." + tail
        return "AspisV2Prover.f5w24_prover." + tail
    body = re.sub(r"\bf5w24_prover\.([A-Za-z0-9_.]+)", repl_prover, body)
    body = re.sub(
        r"\baspis_statement\.pool_v1\.f5w24_terminal\.terminal_f5w24\b",
        "AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24",
        body,
    )
    body = re.sub(r"\baspis_core\.", "AspisV2Prover.aspis_core.", body)
    body = re.sub(r"\baspis_statement\.pool_v1\.f5w24_types\.", "AspisV2Prover.aspis_statement.pool_v1.f5w24_types.", body)
    body = re.sub(r"\baspis_statement\.pool_v1\.f5_poseidon\.", "AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.", body)
    body = re.sub(r"\bf5w24_format\.", "AspisV2Prover.f5w24_format.", body)
    body = re.sub(r"\bf5w24_verify\.", "AspisV2Prover.f5w24_verify.", body)
    body = re.sub(r"\bverifier\.", "AspisV2Prover.verifier.", body)

    # Rewrite Pin8 leaf callees inside the 4 unfolded Pin8 defs
    body = body.replace(
        "unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0.body",
        "unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0.body; "
        "simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, "
        "eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f, eq_f5w24_prover_carried_claims_f5, "
        "eq_f5w24_prover_gather_lane_claims_f5, eq_f5w24_prover_mask_at, "
        "eq_f5w24_prover_prove_sumcheck_f5_loop0_loop0_loop0_loop0]"
    )
    body = body.replace(
        "unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop0.body",
        "unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop0.body; "
        "simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_from_m31, "
        "eq_f5w24_prover_line_values_into_f5]"
    )
    body = body.replace(
        "unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0.body",
        "unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0.body; "
        "simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic, "
        "eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_to_le_bytes, "
        "eq_aspis_core_field_quintic_ordinary_sample_f, eq_f5w24_format_F_BYTES, "
        "eq_f5w24_format_encode_record_f5, eq_f5w24_prover_FoldedF5_fold, "
        "eq_f5w24_prover_boundary_sum_28_f, eq_f5w24_prover_eval_poly_28_f, "
        "eq_f5w24_prover_interpolate_28_f, eq_f5w24_prover_prove_sumcheck_f5_loop0_loop1]"
    )
    body = body.replace(
        "unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5\n",
        "unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5\n"
        "  simp only [eq_f5w24_prover_FoldedF5_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_format_COLS]\n"
    )
    body = body.replace(
        "  rw [htab0_ok, bind_ok, bind_lift, bind_lift]; dsimp only\n  rw [hloop0_ok, bind_ok]; rfl",
        "  rw [htab0_ok, bind_ok, bind_lift, bind_lift, hloop0_ok, bind_ok]; rfl"
    )

    footer = """
#print axioms prove_sumcheck_f5_nk_refines

end V2.NKWallet.Arith
"""
    OUT.write_text(HEADER + "\n" + helpers + "\n\n" + body + "\n" + footer)
    print(f"Wrote {OUT} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
