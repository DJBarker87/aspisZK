import Opening9
import Prover5End

open V2.Prover9 V2.ProverRefine4
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

run_cmd do
  Lean.Elab.Command.liftCoreM <| recheck
    [``from_top_leaves_refines, ``commit_c1_f5_refines, ``commit_c2_f5_refines,
     ``local_subtree_new_refines, ``multiproof_recomputed_refines, ``commit_folded_g_refines,
     ``commit_helpers_refines_to_prove_opening]
    [``append_paths_refines, ``prove_opening_refines, ``prove_f5w24_attempt_refines_wire,
     ``V2.ProverRefine5.End.prove_f5w24_attempt_refines_wire_of_valid]

#print axioms V2.Prover9.Checked.prove_opening_refines
#print axioms V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid
