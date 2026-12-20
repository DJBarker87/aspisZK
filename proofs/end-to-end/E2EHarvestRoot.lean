import E2EHarvestDebit
import E2EPortHRuntimeNPSuffix
import E2EPortHRuntimeNPJoin
open AspisE2E.FaithfulJoin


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

open AspisE2E.PortH.Accept AspisE2E.PortH.G4

variable {pool token system vault master : solana_pubkey.Pubkey} {dc : DataCells} {lc : LamportCells}
  {cells : PoolCellBytes} {lamports : PoolCellLamports}
  {cells1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
  {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
  {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports}
  {masterBytes : Array U8 32#usize} {initTx t : ObservedTransaction13} {rest : List ObservedTransaction13}
  {before after : PhysicalAccountState} {e : Execution21}

/-- Only the accepted request and verifier context are needed by the debit projection. -/
def rootReceipt (H : Bytes → State) (pool : solana_pubkey.Pubkey)
    (runs : List (Submission Bytes State EntryContext Bool)) : Execution21 → Prop
  | .call ix accounts _ _ _ _ _ =>
    ∃ r ∈ runs, OracleTerminalVerifierCall H pool accounts ix.data.slice r.context
  | _ => False

theorem rootReceipt_of_submitted (h : submittedAtRoot dc lc H pool runs e) :
    rootReceipt H pool runs e := by
  cases e <;> try contradiction
  obtain ⟨_, _, r, hr, _, hc⟩ := h
  exact ⟨r, hr, hc⟩

theorem root_projection {rentMin : Nat}
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (hRoot : RootClassE2ENoG3 (oracleSpec dc lc H) pool cells lamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost e)
    (hRent : invocationRent rows rentMin e)
    (hPay : (e.post vault).copied_lamports.val < (e.pre vault).copied_lamports.val →
      rootReceipt H pool runs e)
    (hShape : NativeVaultShape pool (e.pre vault)) :
    ∃ dep wit,
      VaultProjectedNativeTxClass33 pool vault rentMin (ixAsObservedTx e) dep wit ∧
      (0 < wit → ∃ r ∈ runs,
        VaultProjectedOracleNativeTxClass33 H pool vault rentMin (ixAsObservedTx e) dep wit r.context) := by
  by_cases hm : terminalRoot pool e
  · have hSucc : e.RootSuccess := by
      cases hRoot with
      | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact False.elim (hNe hm.1)
      | poolRoot _ _ hs _ _ => exact hs
    obtain ⟨env, hEp, hr⟩ := hRent hm
    cases hEp with
    | mk ix infos sg b a ok body hEq hProg hProc hFaith _ hOwner hData hLamports =>
      subst hEq
      have hb := bundle (vault := vault) rows hFaith hOwner hData hLamports hr (fun hd =>
        False.elim ((by decide :
          [65#u8, 83#u8, 81#u8, 56#u8] ≠ [65#u8, 83#u8, 56#u8, 68#u8])
          (hasPoolMagic_eq (asq8_magic hm.2) hd)))
      by_cases hDebit : ((Execution21.call ix infos sg b a ok body).post vault).copied_lamports.val <
          ((Execution21.call ix infos sg b a ok body).pre vault).copied_lamports.val
      · obtain ⟨r, hr', hc⟩ := hPay hDebit
        exact terminal_debit_projection H runs env pool vault rentMin infos ix.data.slice _
          hSucc hProc hb hm.2 hShape hDebit ⟨r, hr', hc⟩
      · exact ⟨0, 0, .nonDebitingPoolTx rfl (fun hs =>
          ⟨terminal_preserves_shape env pool vault rentMin infos ix.data.slice _
            hSucc hProc hb hm.2 hs, Nat.le_of_not_gt hDebit⟩) rfl rfl, fun h => by omega⟩
  · exact ⟨0, 0, .nonDebitingPoolTx rfl (nonterminal_preserves rows hRoot hm) rfl rfl,
      fun h => by omega⟩

#print axioms root_projection
end AspisE2E.PortH.RuntimeNP
