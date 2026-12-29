#!/usr/bin/env python3
"""Generate CommitHelpersProverNK.lean: refines AspisV2ProverPin8.f5w24_prover.commit_helpers
to AspisV2ProverPin8.f5w24_prover.prove_opening under V2-PIN-8 DOMAIN_TAG (pin8DomainTagBytes),
139-link build_copy_helper_f5w24 (CopyHelperProverNK), and prove_sumcheck_f5 (SumcheckDriverProverNK)."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
CH_SRC = ROOT / "prover-refine5" / "CommitHelpersRefine.lean"
OUT = Path(__file__).resolve().parent / "CommitHelpersProverNK.lean"

HEADER = """import nkwallet.arith.CheckpointsNK
import nkwallet.arith.CopyHelperProverNK
import nkwallet.arith.SumcheckDriverProverNK
import nkwallet.arith.ArithNoiseNK
import CommitHelpersRefine

/-!
# V2-PIN-8 Commit-Helpers Prover Refinement (`CommitHelpersProverNK`)

Refines `AspisV2ProverPin8.f5w24_prover.commit_helpers` (rows `0..27`, `139`-link
`build_copy_helper_f5w24`, `commit_c2_f5`, `empty_rows`, `cube_sum_f`, `prove_sumcheck_f5`,
`terminal_f5w24`, `claim_payload`, `sample_ood_f_simul`) under the V2-PIN-8 transcript
domain tag `v2-f5h-a2t-gaff-b21-q21-nk1`, landing directly on
`AspisV2ProverPin8.f5w24_prover.prove_opening` (or `Err Rejected` when OOD rejects).
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.f5w24_prover AspisV2Prover.f5w24_format AspisV2Prover.f5w24_verify AspisV2Prover.r1_wire
open V2.ZK3.Honest.Trial V2.ProverRefine5 V2.Helper3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer

/-- NKSPLIT initial transcript state absorbing the V2-PIN-8 domain tag (`v2-f5h-a2t-gaff-b21-q21-nk1`),
`public_bytes`, and `c1_root`. -/
def semInitStateNK (O : Bytes → Block) (public_bytes : Slice U8) (c1_root : Block) : Block :=
  O (ProverRefine2.bytes r1_wire.DOMAIN.val ++
     ProverRefine2.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val ++
     [0] ++ le32 public_bytes.val.length ++ ProverRefine2.bytes public_bytes.val ++ octets (value c1_root))

/-- Real NKSPLIT base trace `freeMapNK x + t` lifted to `IOP.Trace F` (columns `0..26`,
with row `1023` balanced over the 809 inactive rows). -/
def realTraceNK (t : V2.Sound.IOP.Witness M) (x : V2.ZK3.V M 8246) : V2.Sound.IOP.Trace F :=
  fun c r => if h : c.val < 27 then algebraMap M F ((freeMapNK x + t) ⟨c.val, h⟩ r) else 0
"""


def main() -> None:
    txt = CH_SRC.read_text()
    s_help = txt.index("private theorem array1024_len")
    e_help = txt.index("/-- Helper: pure transcript state")
    helpers = txt[s_help:e_help].strip()
    helpers = helpers.replace("row_shape_f5", "AspisV2Prover.f5w24_format.row_shape_f5")
    helpers = helpers.replace("f5w24_format.", "AspisV2Prover.f5w24_format.")
    helpers = helpers.replace("AspisV2Prover.AspisV2Prover.", "AspisV2Prover.")

    s_mid = txt.index("private theorem limbs_of_canonF")
    e_mid = txt.index("/-- The 17 challenges and all columns")
    mid = txt[s_mid:e_mid].strip()
    mid = mid.replace("structure CommitHelpersOut", "structure CommitHelpersOutNK")
    mid = mid.replace("structure CommitHelpersOodOut", "structure CommitHelpersOodOutNK")
    mid = mid.replace("f5w24_prover.", "AspisV2Prover.f5w24_prover.")

    s_thm = txt.index("theorem commit_helpers_refines_to_prove_opening")
    e_thm = txt.index("#print axioms commit_helpers_refines_to_prove_opening")
    thm = txt[s_thm:e_thm].strip()

    # Rename main theorem & structures & checkpoints
    thm = thm.replace("theorem commit_helpers_refines_to_prove_opening",
                      "theorem commit_helpers_nk_refines_to_prove_opening")
    thm = thm.replace("CommitHelpersOut", "CommitHelpersOutNK")
    thm = thm.replace("CommitHelpersOodOut", "CommitHelpersOodOutNK")
    thm = thm.replace("TerminalF5W24Spec ", "TerminalF5W24SpecNK ")
    thm = thm.replace("SingleOracle ", "OraclePair ")
    thm = thm.replace("semInitState ", "semInitStateNK ")
    thm = thm.replace("beforeSum ", "AspisV2ProverPin8.beforeSumNK ")
    thm = thm.replace("beforeOpening ", "AspisV2ProverPin8.beforeOpeningNK ")
    thm = thm.replace("unfold beforeOpening", "unfold AspisV2ProverPin8.beforeOpeningNK")
    thm = thm.replace("unfold beforeSum", "unfold AspisV2ProverPin8.beforeSumNK")
    thm = thm.replace("isActiveMask24 ", "isActiveMask24NK ")
    thm = thm.replace("V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0", "realTraceNK t x")

    # Replace the rustActOf / build_copy_helper_f5w24 statement & proof block with our 139-link NK version!
    old_act_spec = """      (∀ k : Fin 426,
        let z : V2.Sound.IOP.Challenges F := ((s1.2.2, s2.2.2), (s3.2.2, s4.2.2))
        if h : k.val < 213 then
          let r := V2.Sound.IOP.Payment.Pin3.readRow (rustActiveRow ⟨k.val, h⟩)
          absF (out.h1_rows.val[r]'(by rw [array1024_len]; exact (V2.Sound.IOP.Payment.number _).isLt)) =
            rustActOf s t x z k
        else
          let r := V2.Sound.IOP.Payment.Pin3.readRow (rustActiveRow ⟨k.val - 213, by omega⟩)
          absF (out.h2_rows.val[r]'(by rw [array1024_len]; exact (V2.Sound.IOP.Payment.number _).isLt)) =
            rustActOf s t x z k) ∧"""
    new_act_spec = """      (∀ r : Fin 1024,
        absF (out.h1_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) =
          rustHelperRowNK s (V2.Sound.IOP.Payment.base (realTraceNK t x)) (s1.2.2, s2.2.2) r.val +
            absF (h1_pad_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) ∧
        absF (out.h2_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) =
          rustHelperRowNK s (V2.Sound.IOP.Payment.base (realTraceNK t x)) (s3.2.2, s4.2.2) r.val +
            absF (h2_pad_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt))) ∧"""
    assert old_act_spec in thm, "missing old_act_spec"
    thm = thm.replace(old_act_spec, new_act_spec)

    old_copy_block = """  -- Copy helpers + padding + S2 coefficients + commit_c2_f5 + rows 4..27 + sample_ood_f_simul
  obtain ⟨h1_act, h2_act, h1_rows, h2_rows, eh1_act, eh1_pad, eh2_act, eh2_pad, hrust_act⟩ :=
    commit_helpers_padded_helpers_eq_rustActOf s t x noised.state htr_ref
      pub.transition.live_snapshot.next_pair_index happ q_lam1 q_chi1 q_lam2 q_chi2 clam1 cchi1 clam2 cchi2
      h1_pad_rows h2_pad_rows hh1_p hh2_p hh1_z hh2_z
  -- Recover canonicity of h1_rows and h2_rows from build_copy_helper_f5w24 + add_padding_refines
  obtain ⟨h1_a', h2_a', eh1_a', eh2_a', hc_act, _⟩ :=
    build_copy_helper_f5w24_computes_rustActOf s t x noised.state htr_ref
      pub.transition.live_snapshot.next_pair_index happ q_lam1 q_chi1 q_lam2 q_chi2 clam1 cchi1 clam2 cchi2
  have hok_inj : ∀ {α : Type} {a b : α}, Result.ok a = Result.ok b → a = b := by
    intro α a b h
    have : Result.ok a ⦃ x => x = a ⦄ := (Aeneas.Std.WP.spec_ok a).mpr rfl
    rw [h] at this
    exact ((Aeneas.Std.WP.spec_ok b).mp this).symm
  have hh1_aeq : h1_act = h1_a' := hok_inj (eh1_act.symm.trans eh1_a')
  have hh2_aeq : h2_act = h2_a' := hok_inj (eh2_act.symm.trans eh2_a')
  obtain ⟨h1_r', eh1_r', hh1_rs⟩ := add_padding_refines h1_act h1_pad_rows (fun r hr => hh1_aeq ▸ (hc_act r hr).1) hh1_p
  obtain ⟨h2_r', eh2_r', hh2_rs⟩ := add_padding_refines h2_act h2_pad_rows (fun r hr => hh2_aeq ▸ (hc_act r hr).2) hh2_p
  have hh1_req : h1_rows = h1_r' := hok_inj (eh1_pad.symm.trans eh1_r')
  have hh2_req : h2_rows = h2_r' := hok_inj (eh2_pad.symm.trans eh2_r')
  have hh1_rc : ∀ j : Fin 1024, CanonF (h1_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt)) := fun j =>
    hh1_req ▸ (hh1_rs j.val j.isLt).1
  have hh2_rc : ∀ j : Fin 1024, CanonF (h2_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt)) := fun j =>
    hh2_req ▸ (hh2_rs j.val j.isLt).1"""

    new_copy_block = """  -- 139-link NK copy helpers + padding + S2 coefficients + commit_c2_f5
  obtain ⟨h1_act, eh1_act, hh1_act_s⟩ := build_copy_helper_f5w24_nk_refines
    s (V2.Sound.IOP.Payment.base (realTraceNK t x)) noised.state htr_ref
    pub.transition.live_snapshot.next_pair_index happ
    q_lam1 q_chi1 clam1 cchi1
  obtain ⟨h2_act, eh2_act, hh2_act_s⟩ := build_copy_helper_f5w24_nk_refines
    s (V2.Sound.IOP.Payment.base (realTraceNK t x)) noised.state htr_ref
    pub.transition.live_snapshot.next_pair_index happ
    q_lam2 q_chi2 clam2 cchi2
  obtain ⟨h1_rows, eh1_pad, hh1_rs⟩ := add_padding_refines h1_act h1_pad_rows (fun r hr => (hh1_act_s r hr).1) hh1_p
  obtain ⟨h2_rows, eh2_pad, hh2_rs⟩ := add_padding_refines h2_act h2_pad_rows (fun r hr => (hh2_act_s r hr).1) hh2_p
  have hh1_rc : ∀ j : Fin 1024, CanonF (h1_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt)) := fun j =>
    (hh1_rs j.val j.isLt).1
  have hh2_rc : ∀ j : Fin 1024, CanonF (h2_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt)) := fun j =>
    (hh2_rs j.val j.isLt).1
  have hrust_act : ∀ r : Fin 1024,
      absF (h1_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) =
        rustHelperRowNK s (V2.Sound.IOP.Payment.base (realTraceNK t x)) (absF q_lam1, absF q_chi1) r.val +
          absF (h1_pad_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) ∧
      absF (h2_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) =
        rustHelperRowNK s (V2.Sound.IOP.Payment.base (realTraceNK t x)) (absF q_lam2, absF q_chi2) r.val +
          absF (h2_pad_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) := fun r =>
    ⟨(hh1_rs r.val r.isLt).2.trans (by rw [(hh1_act_s r.val r.isLt).2]),
     (hh2_rs r.val r.isLt).2.trans (by rw [(hh2_act_s r.val r.isLt).2])⟩"""
    assert old_copy_block in thm, "missing old_copy_block"
    thm = thm.replace(old_copy_block, new_copy_block)

    # Fix hrust_act conclusion at the end
    old_end_act = "  · intro k; rw [← halam1_eq, ← hachi1_eq, ← halam2_eq, ← hachi2_eq]; exact hrust_act k"
    new_end_act = "  · intro r; rw [← halam1_eq, ← hachi1_eq, ← halam2_eq, ← hachi2_eq]; exact hrust_act r"
    assert old_end_act in thm, "missing old_end_act"
    thm = thm.replace(old_end_act, new_end_act)

    # Replace prove_sumcheck_f5_refines with prove_sumcheck_f5_nk_refines
    thm = thm.replace("prove_sumcheck_f5_refines", "prove_sumcheck_f5_nk_refines")

    # Replace target prover calls with Pin8 for commit_helpers, prove_opening, DOMAIN_TAG, build_copy_helper_f5w24, prove_sumcheck_f5, terminal_f5w24
    thm = thm.replace("f5w24_format.DOMAIN_TAG", "AspisV2ProverPin8.f5w24_format.DOMAIN_TAG")
    thm = re.sub(r"\bf5w24_prover\.commit_helpers\b(?!\.)", "AspisV2ProverPin8.f5w24_prover.commit_helpers", thm)
    thm = re.sub(r"\bf5w24_prover\.prove_opening\b", "AspisV2ProverPin8.f5w24_prover.prove_opening", thm)

    # Rewrite Pin8 leaf callees inside unfolded commit_helpers / beforeOpeningNK / beforeSumNK
    pin8_leaf_simps = (
        "simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic,\n"
        "      eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy,\n"
        "      eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add,\n"
        "      eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_to_le_bytes,\n"
        "      eq_f5w24_format_SEMANTIC_BYTES, eq_f5w24_format_encode_record_f5,\n"
        "      eq_f5w24_prover_PrunedArityTree_root, eq_f5w24_prover_add_padding,\n"
        "      eq_f5w24_prover_claim_payload, eq_f5w24_prover_commit_c2_f5,\n"
        "      eq_f5w24_prover_commit_helpers_absorb_sample,\n"
        "      eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError,\n"
        "      eq_f5w24_prover_commit_helpers_empty_rows, eq_f5w24_prover_cube_sum_f,\n"
        "      eq_f5w24_prover_mask_at, eq_f5w24_prover_point_claims_f5,\n"
        "      eq_f5w24_verify_sample_ood_f_simul, eq_r1_wire_DOMAIN, eq_transport_Variant_coefficients]"
    )
    thm = thm.replace(
        "unfold AspisV2ProverPin8.beforeSumNK\n",
        "unfold AspisV2ProverPin8.beforeSumNK\n    " + pin8_leaf_simps + "\n"
    )
    thm = thm.replace(
        "case' left => unfold AspisV2ProverPin8.f5w24_prover.commit_helpers\n    case' right => unfold AspisV2ProverPin8.beforeOpeningNK",
        "case' left => unfold AspisV2ProverPin8.f5w24_prover.commit_helpers\n    case' right => unfold AspisV2ProverPin8.beforeOpeningNK\n    all_goals " + pin8_leaf_simps
    )
    thm = re.sub(r"\bverifier\.Error\.", "AspisV2Prover.verifier.Error.", thm)
    thm = re.sub(r"\baspis_core\.", "AspisV2Prover.aspis_core.", thm)
    thm = re.sub(r"\baspis_statement\.", "AspisV2Prover.aspis_statement.", thm)

    # Qualify SumAt/SumConditions from V2.ProverRefine4
    footer = """
#print axioms semInitStateNK
#print axioms commit_helpers_nk_refines_to_prove_opening

end V2.NKWallet.Arith
"""
    OUT.write_text(HEADER + "\n" + helpers + "\n\n" + mid + "\n\n" + thm + "\n" + footer)
    print(f"Wrote {OUT} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
