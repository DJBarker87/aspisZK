import E2EPortHRuntimeNPNonterminal
import E2EPortHL5Seq

/-!
# Debit-to-campaign linkage on an initialized ledger suffix

Each instruction lowering a well-shaped native vault in a committed
transaction of this suffix is a Pool terminal with an accepted request
in the same campaign. The conclusion records the actual logged context.
It makes no assertion about the amount or destination of a debit.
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

open AspisE2E.PortH.Accept AspisE2E.PortH.G4

variable {pool token system vault master : solana_pubkey.Pubkey} {dc : DataCells} {lc : LamportCells}
  {cells : PoolCellBytes} {lamports : PoolCellLamports}
  {cells1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
  {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
  {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports}
  {masterBytes : Array U8 32#usize} {initTx t : ObservedTransaction13} {rest : List ObservedTransaction13}
  {before after : PhysicalAccountState} {e : Execution21}

def submittedAtRoot (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (runs : List (Submission Bytes State EntryContext Bool)) :
    Execution21 → Prop
  | .call ix accounts _ _ _ _ _ =>
    ∃ env, processAt7V (oracleSpec dc lc H).host env pool accounts ix.data.slice = .ok (.Ok ()) ∧
      ∃ r ∈ runs, RootCallCtx dc lc H env pool accounts ix.data.slice r.context ∧
        OracleTerminalVerifierCall H pool accounts ix.data.slice r.context
  | _ => False

theorem terminal_of_f16
    {extra : InvocationSyscalls7 → Execution21 → Prop}
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (hRoot : RootClassF16NoG3 (oracleSpec dc lc H) extra pool cells lamports
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost e)
    (hIdentify : ∀ env, extra env e → RootCallIdentifiedAt dc lc H runs env pool e)
    (hMagic : terminalRoot pool e) :
    submittedAtRoot dc lc H pool runs e := by
  cases hRoot with
  | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact False.elim (hNe hMagic.1)
  | poolRoot env _ _ hEp hExtra =>
    cases hEp with
    | mk ix infos sg b a ok body hEq hProg hProc _ _ _ _ _ =>
      subst hEq
      obtain ⟨c, hc, hCall⟩ := oracleCall_of_proc_magic rows.metas rows.clone hProc hMagic.2
      obtain ⟨r, hr, he⟩ := hIdentify env hExtra hProg c hc
      exact ⟨env, hProc, r, hr, he.symm ▸ hc, he.symm ▸ hCall⟩

/-- First instruction, other instructions in the initialization transaction,
and every subsequent committed instruction are covered. -/
theorem terminal_in_suffix
    (h : F16SequenceHyps6 dc lc cells1 H runs pool token system master masterBytes cells lamports
      rows initTx rest before after)
    (ht : t ∈ initTx :: rest) (hc : t.1.committed = true) (he : e ∈ t.1.instructions)
    (hMagic : terminalRoot pool e) :
    submittedAtRoot dc lc H pool runs e := by
  rcases List.mem_cons.mp ht with rfl | ht
  · rw [h.hInitInsts] at he
    rcases List.mem_cons.mp he with rfl | he
    · rw [h.hInitEq] at hMagic
      have hBad := hMagic.2
      rw [h.hInitMagic] at hBad
      exact False.elim ((by decide : [65#u8, 83#u8, 56#u8, 73#u8] ≠ [65#u8, 83#u8, 81#u8, 56#u8]) hBad)
    · exact terminal_of_f16 rows (h.hInitTailRoots e he) (fun _ hx => hx.2.1) hMagic
  · cases h.hRestClass t ht with
    | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
    | committed _ _ _ roots => exact terminal_of_f16 rows (roots e he) (fun _ hx => hx.2.1) hMagic

/-- R5 for the original accounts and data of a committed call on the suffix. -/
theorem campaign_in_suffix
    (h : F16SequenceHyps6 dc lc cells1 H runs pool token system master masterBytes cells lamports
      rows initTx rest before after)
    (ht : t ∈ initTx :: rest) (hc : t.1.committed = true)
    {ix : solana_instruction.Instruction} {accounts : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (he : Execution21.call ix accounts sg b a ok body ∈ t.1.instructions)
    (hp : ix.program_id = pool) :
    terminalCampaign (oracleSpec dc lc H) H pool accounts ix.data.slice runs := by
  intro _ _ hTerm
  obtain ⟨_, _, r, hr, _, hCall⟩ := terminal_in_suffix h ht hc he ⟨hp, magic_of_terminal hTerm⟩
  exact ⟨r, hr, hCall⟩

theorem debit_in_suffix
    (h : F16SequenceHyps6 dc lc cells1 H runs pool token system master masterBytes cells lamports
      rows initTx rest before after)
    (ht : t ∈ initTx :: rest) (hc : t.1.committed = true) (he : e ∈ t.1.instructions)
    (hShared : TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cells lamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (hShape : NativeVaultShape pool (e.pre vault))
    (hDebit : (e.post vault).copied_lamports.val < (e.pre vault).copied_lamports.val) :
    terminalRoot pool e ∧ submittedAtRoot dc lc H pool runs e := by
  cases hShared with
  | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
  | committed _ _ _ roots =>
    have hm := debit_forces_terminal rows (roots e he) hShape hDebit
    exact ⟨hm, terminal_in_suffix h ht hc he hm⟩

#print axioms terminal_of_f16
#print axioms terminal_in_suffix
#print axioms campaign_in_suffix
#print axioms debit_in_suffix
end AspisE2E.PortH.RuntimeNP
