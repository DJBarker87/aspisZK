import E2EHarvestSourceReceipt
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

open AspisE2E.CostK
open AspisE2E.DriverReplay (project)
open AspisV8R19.OracleProgramOps

def terminalInput (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) : TerminalCall Unit :=
  ⟨solana, pool, accounts, data, slot, rent, (), (), []⟩

def reachedAgreement (H : Bytes → State) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) (rent : solana_rent.Rent) :=
  ∀ inputs, pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
    ∀ parts answer, (parts, answer) ∈ (eval (sharedDigest H)
      (prepareTrace32Reads solana pool accounts inputs rent () [])).1 → sdkDigest parts = answer

theorem input_receipt {S : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (kV : Nat)
    (slot : U64) (rent : solana_rent.Rent)
    (success : pair_forest.process_pair_forest_terminal_with_host_v1 solana
      (oracleSpec dc lc H).host pool accounts data slot rent () () = .ok (.Ok (), (), ()))
    (agree : reachedAgreement H pool accounts data rent) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let fs := (eval H driver).2
    let p := project driver (receiptContexts dc lc padding)
    (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV →
    ShaCall.terminal (terminalInput pool accounts data slot rent) ∈ fs.map ShaFrame.call →
    ∃ r ∈ campaignRunsV D d (replayAdversary p padding) kV H,
      OracleTerminalVerifierCall H pool accounts data r.context := by
  intro driver fs p cap found
  obtain ⟨⟨call, ans, own, hist⟩, mem, eq⟩ := List.mem_map.mp found
  change call = _ at eq
  subst call
  have value := ((canonicalShaCampaign_trace dc lc select step H n state []).2.2 _ mem).1
  let c := terminalInput pool accounts data slot rent
  change ans = c.run dc lc H at value
  have proj := terminalTrace32_simulationS (sp := oracleSpec dc lc H)
    solana pool accounts data slot rent () () []
  unfold Projects at proj
  rw [success] at proj
  obtain ⟨⟨a, out⟩, tr, he⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ proj
  have ha : a = (.Ok (), (), ()) := Result.ok_injective he
  subst a
  obtain ⟨inputs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, load, _⟩ :=
    terminalTrace32_stagesS solana pool accounts data slot rent () () () () [] out tr
  have ansEq : ans = Result.ok ((.Ok (), (), ()), out) :=
    value.trans ((c.run_eq_sdk_of_reached dc lc H inputs load (agree inputs load)).trans tr)
  clear value
  subst ans
  obtain ⟨ctx, here, hc⟩ := source_receipt metas clone padding slot rent out tr
  have all : ctx ∈ receiptContexts dc lc padding fs := by
    obtain ⟨record, hr, eqr⟩ := List.mem_map.mp here
    exact List.mem_map.mpr ⟨record, List.mem_flatMap.mpr ⟨_, mem, hr⟩, eqr⟩
  obtain ⟨j, hj, atj⟩ := List.mem_iff_getElem.mp all
  have bound : j < kV := by
    apply lt_of_lt_of_le hj
    rw [receiptContexts, List.length_map]
    exact (canonicalShaCampaign_record_count dc lc select step H n state []).trans cap
  have atp : (eval H p).2[j]? = some ctx := by
    simp only [p, project, eval_bind, eval]
    exact List.getElem?_eq_getElem hj |>.trans (congrArg some atj)
  obtain ⟨r, hr, eqr, _⟩ := replayAdversary_shadow_at p padding H
    (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) (rustVerdict H) kV j ctx bound atp
  exact ⟨r, List.mem_of_getElem? hr, eqr.symm ▸ hc⟩

#print axioms input_receipt
end AspisE2E.PortH.RuntimeNP
