import E2EPortHRuntimeNPBundle

/-!
# An actual-environment vault preservation theorem

For every root in the shared class outside terminal dispatch, derive a
nondecreasing balance for a pre-existing native vault. This covers the
deposit branch without making any assertion about exact deposit credit.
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

open AspisRefine.Pool.InvocationEnv7.PortS AspisRefine.Pool.Faithful32
open AspisE2E.ForeignPoolCpis
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Only a Pool instruction with the ASQ8 prefix can be a terminal root. -/
def terminalRoot (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call ix _ _ _ _ _ _ => ix.program_id = pool ∧ ix.data.slice.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8]
  | _ => False

theorem nonterminal_preserves
    (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hRoot : RootClassE2ENoG3 sp pool cells lamports rows.createExecute rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost e)
    (hn : ¬ terminalRoot pool e) :
    NonDebitingVaultTransition pool vault e.pre e.post := by
  intro hShape
  cases hRoot with
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom _ hGate =>
    have hNo : AspisRefine.BorrowFix44.NoPool44 pool (.call ix infos sg b a ok body) :=
      ⟨hNe, AspisE2E.ForestBase.nested_pool_call_aborts pool body hAll.2
        (nestedPoolGateS_orig pool body hGate)⟩
    obtain ⟨ho, hd, hl⟩ := foreign_tree_preserves pool _ ix.program_id hNe hNo hAll hEp hAtom vault hShape.1
    exact ⟨⟨ho, (congrArg (fun data => data.deref.val) hd).trans hShape.2⟩, hl⟩
  | poolRoot env _ hSucc hEp _ =>
    cases hEp with
    | mk ix infos sg b a ok body hEq hProg hProc hFaith _ hOwner hData _ =>
      obtain ⟨log, hLog⟩ := processAt7_success_loggedS (sp := sp) env pool infos ix.data.slice hProc
      have hEnd : e.post = fold32 rows.unsigned rows.signed rows.verifier rows.writePost
          rows.lamportPost e.pre log := hFaith hSucc log hLog
      cases processTraceAt7_casesS (sp := sp) env pool infos ix.data.slice log hLog with
      | init rent log30 _ hInit hMap _ =>
        rw [hEnd, hMap, fold32_map_liftEntry30]
        obtain ⟨hCpis, hNoVer⟩ := initialize_cpis_foreign rows.builders pool token rows.hPoolNeSys
          rows.hPoolNeTok rows.tokenId solana infos ix.data.slice rent () () log30 hInit
        exact fold_foreign_preserves_vault_nondebiting pool vault
          rows.unsigned rows.signed rows.verifier rows.writePost rows.ownerRow rows.writeFrame
          e.pre log30 hCpis hNoVer
          (initializeTrace_writes_ne_vault rows.eqRow rows.systemId hOwner rows.hBorrowCarried
            hData hShape solana ix.data.slice rent () () log30 hInit)
          hShape
      | checkpoint rent log30 _ hChk hMap _ =>
        rw [hEnd, hMap, fold32_map_liftEntry30]
        obtain ⟨hCpis, hNoVer⟩ := checkpoint_cpis_foreign rows.builders pool rows.hPoolNeSys
          solana infos ix.data.slice rent () () log30 hChk
        exact fold_foreign_preserves_vault_nondebiting pool vault
          rows.unsigned rows.signed rows.verifier rows.writePost rows.ownerRow rows.writeFrame
          e.pre log30 hCpis hNoVer
          (checkpointTrace_writes_ne_vault rows.eqRow rows.systemId hOwner rows.hBorrowCarried
            hData hShape solana ix.data.slice rent () () log30 hChk)
          hShape
      | deposit rent log30 _ hDep hMap _ =>
        rw [hEnd, hMap, fold32_map_liftEntry30]
        obtain ⟨hCpis, hNoVer⟩ := deposit_cpis_foreign rows.builders pool token rows.hPoolNeSys
          rows.hPoolNeTok rows.tokenId solana infos ix.data.slice rent () () log30 hDep
        exact fold_foreign_preserves_vault_nondebiting pool vault
          rows.unsigned rows.signed rows.verifier rows.writePost rows.ownerRow rows.writeFrame
          e.pre log30 hCpis hNoVer
          (depositTrace_writes_ne_vault rows.eqRow hOwner rows.hBorrowCarried
            hData hShape solana ix.data.slice rent () () log30 hDep)
          hShape
      | terminal clock rent _ _ _ hTerm =>
        unfold processTerminalV at hTerm
        obtain ⟨⟨ans, rt, host⟩, hW, hTerm⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTerm
        have hr : ans = .Ok () := congrArg Prod.fst (Result.ok_injective hTerm)
        subst hr
        cases rt
        cases host
        exact False.elim (hn (by rw [hEq]; exact ⟨hProg, magic_of_terminal hW⟩))

/-- Every balance decrease at an initially well-shaped vault forces terminal dispatch. -/
theorem debit_forces_terminal
    (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hRoot : RootClassE2ENoG3 sp pool cells lamports rows.createExecute rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost e)
    (hShape : NativeVaultShape pool (e.pre vault))
    (hDebit : (e.post vault).copied_lamports.val < (e.pre vault).copied_lamports.val) :
    terminalRoot pool e := by
  by_contra hn
  exact Nat.not_lt_of_le (nonterminal_preserves rows hRoot hn hShape).2 hDebit

#print axioms nonterminal_preserves
#print axioms debit_forces_terminal
end AspisE2E.PortH.RuntimeNP
