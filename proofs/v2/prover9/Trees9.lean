import Generalise9
open V2.Prover9 V2.ProverRefine4

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

run_cmd Lean.Elab.Command.liftCoreM <| recheck [] [``from_top_leaves_refines, ``commit_c1_f5_refines, ``commit_c2_f5_refines]

#print axioms V2.Prover9.Checked.commit_c1_f5_refines
#print axioms V2.Prover9.Checked.commit_c2_f5_refines
