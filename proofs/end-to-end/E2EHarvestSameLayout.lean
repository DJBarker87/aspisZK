import E2EHarvestShift
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisRefine.BorrowFix43
open AspisR1 OraclePortStoredExperimentC4 SpendRelation FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.Exhaustiveness
open AspisE2E.OracleRow AspisE2E.FaithfulVaultEffect.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS AspisE2E.PortH.G3
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Logged28 AspisE2E.PortH.Accept AspisE2E.PortH.G4

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {H : Bytes → State} {pool : solana_pubkey.Pubkey} {dc : DataCells} {lc : LamportCells}
  {env : InvocationSyscalls7} {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
  {runs : List (Submission Bytes State EntryContext Bool)}

open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Combined30 AspisE2E.PortH.Night.Sha


theorem same_layout (H : Bytes → State)
    (inputs : pair_forest.TerminalInputsV1) (rent rent' : solana_rent.Rent)
    (layout layout' : pair_forest.PairForestSpendLayoutV1)
    {ready plan fee created rt log ready' plan' fee' created' rt' log'}
    (sdk : prepareTrace solana pool accounts inputs rent () [] =
      .ok ((.Ok (layout,ready,plan,fee,created),rt),log))
    (shared : outcome (sharedDigest H) (prepareTrace32Reads solana pool accounts inputs rent' () []) =
      .ok ((.Ok (layout',ready',plan',fee',created'),rt'),log')) :
    layout = layout' := by
  unfold prepareTrace collect at sdk
  obtain ⟨⟨res, runtime, calls⟩, src, rhs⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ sdk
  have status : res = .Ok (layout,ready,plan,fee,created) :=
    congrArg (fun a => a.1.1) (Result.ok_injective rhs)
  subst res
  obtain ⟨_, native, _, hn, hl, _⟩ :=
    prepare_terminal_marker_plans_with_layout _ _ _ _ _ _ _ _ _ _ _ _ src
  unfold prepareTrace32Reads at shared
  rw [outcome_bind] at shared
  obtain ⟨⟨res', runtime', calls'⟩, src', rhs'⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ shared
  dsimp only at rhs'
  rw [outcome_lift] at rhs'
  have status' : res' = .Ok (layout',ready',plan',fee',created') :=
    congrArg (fun a => a.1.1) (Result.ok_injective rhs')
  subst res'
  obtain ⟨_, native', _, hn', hl', _⟩ :=
    digest_layout _ _ _ _ _ _ _ _ _ _ _ _ _ src'
  have eq := Result.ok_injective (hn.symm.trans hn')
  subst native'
  exact core.result.Result.Ok.inj (Result.ok_injective (hl.symm.trans hl'))

#print axioms same_layout
end AspisE2E.PortH.RuntimeNP
