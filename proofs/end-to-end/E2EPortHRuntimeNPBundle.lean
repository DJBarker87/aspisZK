import E2EPortHRuntimeNPCampaign

/-! # Native vault evidence from the shared Pool run

Construct the bundle at the invocation's own environment, with the same
post-states, cell interpretations, accounts and data. The old poolEvidence
conclusion below is restricted to a root proved at frozenSyscalls7.
-/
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
open AspisRefine.State.Fold8 AspisX2.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.FaithfulVaultEffect AspisE2E.PortH.G2

variable {sp : TerminalSpec} {H : Bytes → State} {pool token system vault : solana_pubkey.Pubkey}
  {rentMin : Nat} {runs : List (Submission Bytes State EntryContext Bool)}
  {cells : PoolCellBytes} {lamports : PoolCellLamports}
  {env : InvocationSyscalls7} {e : Execution21}
  {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}

/-- Construct the bundle without making a second choice of post-states.
The readback premise is confined to a deposit instruction. -/
def bundle (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hFaith : RuntimeFaithfulPool33S sp env pool accounts data rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost e)
    (hOwner : EntryOwner8 accounts e.pre)
    (hData : AspisContracts.EntryData cells accounts e)
    (hLamports : AspisContracts.EntryLamports lamports accounts e)
    (hRent : ClusterRentMinAt env rentMin)
    (hRB : HasPoolMagic data 65#u8 83#u8 56#u8 68#u8 →
      UnsignedCopyTwoVaultReadback env rows.unsigned rows.signed rows.verifier rows.writePost
        pool vault accounts data e) :
    FaithfulPoolVaultBundleS sp env pool vault rentMin accounts data e where
  u := rows.unsigned
  s := rows.signed
  v := rows.verifier
  w := rows.writePost
  lamportPost := rows.lamportPost
  faithful33 := hFaith
  lamportBoundary := rows.lamportBoundary
  writeFrame := rows.writeFrame
  ownerRow := rows.ownerRow
  eqRow := rows.eqRow
  clone := rows.clone
  metas := rows.metas
  builders := rows.builders
  createExecute := rows.createExecute
  createBoundary := rows.createBoundary
  createMeta := rows.createMeta
  allocateMeta := rows.allocateMeta
  assignMeta := rows.assignMeta
  transferMeta := rows.transferMeta
  unsignedFrame := rows.unsignedFrame
  signedFrame := rows.signedFrame
  createFrame := rows.createFrame
  invoke := verifierInvocation rows.VerifierAccepts rows.response
  verifierBoundary := rows.verifierBoundary
  verifierFrame := rows.verifierFrame
  system := system
  token := token
  systemId := rows.systemId
  tokenId := rows.tokenId
  hPoolNeSys := rows.hPoolNeSys system rows.systemId
  hPoolNeTok := rows.hPoolNeTok
  entryOwner := hOwner
  cellBytes := cells
  borrowCarried := rows.hBorrowCarried
  entryData := hData
  cellLamports := lamports
  entryLamports := hLamports
  lamportsCarried := rows.hLamportsCarried
  hRentEq := hRent
  hDepositReadback := by
    by_cases hm : HasPoolMagic data 65#u8 83#u8 56#u8 68#u8
    · exact hRB hm
    intro _ inputs
    intros
    exfalso
    exact hm (load_deposit_inputs_magic pool accounts data inputs (by assumption))

variable {ix : solana_instruction.Instruction} {sg : List solana_pubkey.Pubkey}
  {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}

/-- The entrypoint witness pins the accounts and instruction bytes to the given root. -/
theorem bundle_at (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hEp : PoolRootEntrypointNoG2 sp env pool cells lamports rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost (.call ix accounts sg b a ok body))
    (hRent : ClusterRentMinAt env rentMin)
    (hRB : HasPoolMagic ix.data.slice 65#u8 83#u8 56#u8 68#u8 →
      UnsignedCopyTwoVaultReadback env rows.unsigned rows.signed rows.verifier rows.writePost
        pool vault accounts ix.data.slice (.call ix accounts sg b a ok body)) :
    ix.program_id = pool ∧
    processAt7V sp.host env pool accounts ix.data.slice = .ok (.Ok ()) ∧
    Nonempty (FaithfulPoolVaultBundleS sp env pool vault rentMin accounts ix.data.slice
      (.call ix accounts sg b a ok body)) := by
  cases hEp with
  | mk _ _ _ _ _ _ _ hEq hProg hProc hFaith _ hOwner hData hLamports =>
    cases hEq
    exact ⟨hProg, hProc, ⟨bundle rows hFaith hOwner hData hLamports hRent hRB⟩⟩

theorem poolEvidence_frozen (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hEp : PoolRootEntrypointNoG2 sp frozenSyscalls7 pool cells lamports rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost (.call ix accounts sg b a ok body))
    (hRent : ClusterRentMinAt frozenSyscalls7 rentMin)
    (hRB : HasPoolMagic ix.data.slice 65#u8 83#u8 56#u8 68#u8 →
      UnsignedCopyTwoVaultReadback frozenSyscalls7 rows.unsigned rows.signed rows.verifier rows.writePost
        pool vault accounts ix.data.slice (.call ix accounts sg b a ok body))
    (hCampaign : terminalCampaign sp H pool accounts ix.data.slice runs) :
    poolEvidence sp H pool vault rentMin (.call ix accounts sg b a ok body) runs := by
  obtain ⟨_, hProc, hb⟩ := bundle_at rows hEp hRent hRB
  exact ⟨accounts, ix.data.slice, hProc, hb, hCampaign⟩

#print axioms bundle
#print axioms bundle_at
#print axioms poolEvidence_frozen
end AspisE2E.PortH.RuntimeNP
