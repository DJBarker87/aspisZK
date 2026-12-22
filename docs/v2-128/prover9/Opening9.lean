import Trees9
import MultiproofRefine
import CommitFoldedAndOpenRefine
import CommitHelpersRefine

open V2.Prover9 V2.ProverRefine4
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

run_cmd do
  Lean.Elab.Command.liftCoreM <| recheck
    [``from_top_leaves_refines, ``commit_c1_f5_refines, ``commit_c2_f5_refines]
    [``local_subtree_new_refines, Lean.mkPrivateNameCore `src.MultiproofRefine `V2.ProverRefine4.mp_loop1_refines,
   ``multiproof_recomputed_refines, ``commit_folded_g_refines, ``commit_helpers_refines_to_prove_opening]

#print axioms V2.Prover9.Checked.multiproof_recomputed_refines
#print axioms V2.Prover9.Checked.commit_helpers_refines_to_prove_opening
