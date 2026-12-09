#!/usr/bin/env python3
"""Create a lane_run.py audit manifest for all compiled quoted theorems of gm-cpport."""
import argparse
import json
import pathlib

QUOTED_BY_GROUP = {
    "CpLink": {
        "imports": ["CpLinkComposedG36", "CpLinkG37bBridge", "CpLinkPackFull", "CpLinkSafetyX1V3"],
        "declarations": [
            "CpLink.emitted_retrying_freshWallet_complete_g36_of_rows",
            "CpLink.emitted_retrying_priorState_complete_g36_of_rows",
            "CpLink.emitted_retrying_freshWallet_complete_g36_g37b_transfer",
            "CpLink.emitted_retrying_freshWallet_complete_g36_g37b_withdrawal",
            "CpLink.emitted_rust_writer_chain_withdrawal_zero_kind",
            "CpLink.g37b_transfer_meets_g32_completeness",
            "CpLink.g37b_withdrawal_meets_g32_completeness",
            "CpLink.emitted_one_tx_pack_eq_g32_wire",
            "CpLink.prove_for_publication_ok_implies_x1_verified_v3",
        ],
    },
    "CpVerif": {
        "imports": ["CpVerifTerminal", "CpVerifMain", "CpRowsMain", "CpRowsDigest"],
        "declarations": [
            "CpVerif.TerminalBridge.pa_terminal_qm31_eq_x1",
            "CpVerif.verify_unobserved_pa_iff_x1",
            "CpVerif.prove_for_publication_ok_implies_x1_verified_closed",
            "CpVerif.model_accepted_implies_client_self_verify_ok",
            "CpRows.verify_unobserved_pa_iff_x1_adopted",
            "CpRows.prove_for_publication_ok_implies_x1_verified_adopted",
            "CpRows.model_accepted_implies_client_self_verify_ok_adopted",
            "CpRows.model_accepted_implies_pa_verify_unobserved_ok_adopted",
            "CpRows.digestAgree_hostSha256_dig_iff",
        ],
    },
    "CpTrace": {
        "imports": ["CpTraceBlocks", "CpTraceComposed"],
        "declarations": [
            "CpTrace.compiled_c1_eq_honestTrace_transfer",
            "CpTrace.compiled_c1_eq_honestTrace_withdrawal",
            "CpTrace.emitted_freshWallet_complete_and_g32_accepts_transfer",
            "CpTrace.emitted_freshWallet_complete_and_g32_accepts_withdrawal",
        ],
    },
    "CpAlign": {
        "imports": ["CpAlignComposed", "CpAlignSlicerPVSim", "CpAlignC1Encode", "CpAlignHelperC2"],
        "declarations": [
            "CpAlign.emitted_freshWallet_complete_and_g32_accepts_transfer_aligned",
            "CpAlign.emitted_freshWallet_complete_and_g32_accepts_withdrawal_aligned",
            "CpAlign.honestCall21_outcome_unconditional",
            "CpAlign.c1Leaf23_eq_encodeC1",
            "CpAlign.root0_eq_of_slicerOfPVSim",
            "CpAlign.encodeC223_eq_encodeC2",
            "CpAlign.root1_eq_of_slicerOfPVSim",
        ],
    },
    "CpAlign2": {
        "imports": ["CpAlignModelSem", "CpAlignModelOpen", "CpAlignModelBytes", "CpAlignZeroPadAccept",
                    "CpAlignTerminalBridge", "CpAlignStage24Codecs", "CpAlignStage24Pub", "CpAlignStage24Pre",
                    "CpAlignFoldedPadEq"],
        "declarations": [
            "CpAlign.model_sem_aligned_of_stage27",
            "CpAlign.model_open_aligned_of_stage27",
            "CpAlign.front_openings_eq_of_modelOpenAligned",
            "CpAlign.merged_slots_eq_of_modelOpenAligned",
            "CpAlign.not_leafDupColl_honestStoredRoots",
            "CpAlign.explicit_accept_ks23_zeroPad",
            "CpAlign.honestTermFn_eq_sourceTerminal_closed",
            "CpAlign.foldedZeroPad_eq_foldedPadded",
            "CpAlign.foldedZeroPad_fun_eq_foldedPadded",
            "CpAlign.x1_encode_transfer_public_ok",
            "CpAlign.x1_encode_withdrawal_public_ok",
            "CpAlign.compile_transfer_publicPre_and_consistent",
            "CpAlign.compile_withdrawal_publicPre_and_consistent",
            "CpAlign.absPublic_trPublic_of_public_bytes",
            "CpAlign.stage24_client_self_verify_ok_transfer",
            "CpAlign.stage24_client_self_verify_ok_withdrawal",
        ],
    },
    "CpAlign3": {
        "imports": ["CpAlignStage24Weights", "CpAlignStage24Query", "CpAlignStage24Vecs", "CpAlignStage24Core",
                    "CpAlignStage24"],
        "declarations": [
            "CpAlign.stage24_pack_and_verify_transfer",
            "CpAlign.stage24_pack_and_verify_withdrawal",
            "CpAlign.stage24_pack_and_verify_of_aligned",
            "CpAlign.stage24_pack_and_verify_core",
            "CpAlign.stage24_pack_of_verified_wire",
            "CpAlign.pa_final_sumcheck_vectors_loop0_refines",
            "CpAlign.pa_final_sumcheck_vectors_loop1_refines",
            "CpAlign.pa_dual_raw_eq_weightsComputedParts",
            "CpAlign.pa_accumulate_weights_finish_refines",
            "CpAlign.pa_final_sumcheck_vectors_of_model_accepts",
            "CpAlign.cert_eq_of_stageD_rounds",
        ],
    },
    "CpAlign4": {
        "imports": ["CpAlignFinalHelpers", "CpAlignFinalComposed"],
        "declarations": [
            "CpAlign.publicChecks_sourceSemantic_transfer",
            "CpAlign.publicChecks_sourceSemantic_withdrawal",
            "CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer",
            "CpAlign.emitted_freshWallet_complete_and_x1_verifies_withdrawal",
            "CpAlign.prove_for_publication_freshWallet_complete_and_x1_verifies_transfer",
            "CpAlign.prove_for_publication_freshWallet_complete_and_x1_verifies_withdrawal",
            "CpAlign.emitted_freshWallet_unconditional_outcome_transfer",
            "CpAlign.emitted_freshWallet_unconditional_outcome_withdrawal",
        ],
    },
    "CpAlign5": {
        "imports": ["CpAlignFinalAdopted"],
        "declarations": [
            "CpAlign.contractOptEqU64_of_x1OptionEqU64",
            "CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer_adopted",
            "CpAlign.emitted_freshWallet_complete_and_x1_verifies_withdrawal_adopted",
            "CpAlign.prove_for_publication_freshWallet_complete_and_x1_verifies_transfer_adopted",
            "CpAlign.prove_for_publication_freshWallet_complete_and_x1_verifies_withdrawal_adopted",
        ],
    },
}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--groups", nargs="+", default=["CpLink", "CpVerif", "CpTrace", "CpAlign"])  # cp-port2 uses --groups CpAlign2
    ap.add_argument("--src-dir", required=True)
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--work-dir", required=True)
    ap.add_argument("--objects-dir", required=True)
    ap.add_argument("--source-revision", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    imports, decls = [], []
    for g in args.groups:
        imports.extend(QUOTED_BY_GROUP[g]["imports"])
        decls.extend(QUOTED_BY_GROUP[g]["declarations"])

    man = {
        "job": "cpport-audit",
        "format": "pin3",
        "source_revision": args.source_revision,
        "source_root": args.src_dir,
        "search": ["."],
        "roots": imports,
        "paths_file": args.paths_file,
        "admission": "streamb-slots/turn.sh",
        "toolchain": "leanprover/lean4:v4.36.0-rc2",
        "memory_high": "6G",
        "memory_max": "8G",
        "memory_swap_max": "0",
        "lean_mem_mb": 7000,
        "time_limit_s": 600,
        "disk_floor_gib": 66,
        "work_dir": args.work_dir,
        "objects_dir": args.objects_dir,
        "receipts": [],
        "audit": {
            "imports": imports,
            "declarations": decls,
            "allowlist": ["propext", "Classical.choice", "Quot.sound"],
        },
    }
    pathlib.Path(args.out).write_text(json.dumps(man, indent=2), encoding="utf-8")
    print(f"wrote audit manifest ({len(decls)} declarations) to {args.out}")

if __name__ == "__main__":
    main()
