import E2EPortHG1Replay
import E2EPortH1Chain

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS

set_option autoImplicit false
noncomputable section

/-- Agreement only on the verifier CPI appended in this stage. The logged
prefix requires no extra runtime agreement. -/
def StageAgreement {R : Type} (a b : TerminalSpec) (initial out : List (Entry R)) : Prop :=
  ∀ ix infos ans, out = initial ++ [.verifier (.invoke_for_return_data () () ix infos ans)] →
    a.vr.invoke_for_return_data_v1 () ix infos = .ok (ans, ()) →
    b.vr.invoke_for_return_data_v1 () ix infos = .ok (ans, ())

theorem stageAgreement_self {R : Type} (sp : TerminalSpec) (initial out : List (Entry R)) :
    StageAgreement sp sp initial out := fun _ _ _ _ h => h

/-- Replay preserves the full authenticated result or program error as well
as the log, including an arbitrary earlier prefix. -/
theorem verifierStageS_replay {R : Type} (a b : TerminalSpec)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (initial out : List (Entry R))
    (result : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (agree : StageAgreement a b initial out)
    (h : verifierStageS a plan proof master checkpoint lane registry program checkpoints () initial =
      .ok ((result, ()), out)) :
    verifierStageS b plan proof master checkpoint lane registry program checkpoints () initial =
      .ok ((result, ()), out) := by
  unfold verifierStageS at h ⊢
  obtain ⟨calls, hc, ho⟩ := collect_inv _ _ _ _ _ _ h
  have hb := verifier_dispatch_replay a.vr b.vr plan proof master checkpoint lane
    registry program checkpoints () () [] calls result (by
      intro ix infos ans he
      apply agree ix infos ans
      rw [ho, he]
      rfl) hc
  simp only [collect, hb, bind_ok, Aeneas.Std.uncurry, ho]

#print axioms stageAgreement_self
#print axioms verifierStageS_replay
end
end AspisE2E.PortH.G1
