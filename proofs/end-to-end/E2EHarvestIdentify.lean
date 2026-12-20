import E2EHarvestSharedContext
import E2EHarvestSharedReceipt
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

def atSlot (fs : List (ShaFrame Unit)) (pool : solana_pubkey.Pubkey)
    (env : InvocationSyscalls7) : Execution21 → Prop
  | .call ix accounts _ _ _ _ _ =>
    ix.program_id = pool →
    ix.data.slice.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] →
    ∀ clock, env.clock = .ok (.Ok clock) →
    ∃ rent out own hist,
      (⟨.terminal (terminalInput pool accounts ix.data.slice clock.slot rent),
        Result.ok ((core.result.Result.Ok (), (), ()), out), own, hist⟩ : ShaFrame Unit) ∈ fs
  | _ => True

theorem identify_frame {S : Type} (e : Execution21)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (kV : Nat) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let fs := (eval H driver).2
    let p := project driver (receiptContexts dc lc padding)
    (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV →
    atSlot fs pool env e →
    RootCallIdentifiedAt dc lc H (campaignRunsV D d (replayAdversary p padding) kV H) env pool e := by
  intro driver fs p cap found
  cases e <;> try exact True.intro
  rename_i ix accounts _ _ _ _ _
  intro hp ctx hCtx
  have hc := hCtx
  obtain ⟨clock, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hClock, _, loaded, _⟩ := hc
  have magic := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic loaded
  obtain ⟨rent, out, own, hist, mem⟩ := found hp magic clock hClock
  have value := ((canonicalShaCampaign_trace dc lc select step H n state []).2.2 _ mem).1
  have here := shared_context padding clock rent out ctx hClock hCtx value.symm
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
  exact ⟨r, List.mem_of_getElem? hr, eqr⟩

#print axioms identify_frame
end AspisE2E.PortH.RuntimeNP
