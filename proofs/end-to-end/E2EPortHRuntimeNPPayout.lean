import E2EPortHRuntimeNPPublic
import E2EPortHRuntimeNPSuffix

/-! The invocation and campaign share the exact request that determines the physical payouts. -/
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

/-- The rent condition is local to the witnessed invocation. No condition
on other possible syscall environments is required. -/
def submittedPayment (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool vault : solana_pubkey.Pubkey) (runs : List (Submission Bytes State EntryContext Bool))
    (root : Execution21) : Prop :=
  match root with
  | .call ix accounts _ _ _ _ _ =>
    ∃ env, processAt7V (oracleSpec dc lc H).host env pool accounts ix.data.slice = .ok (.Ok ()) ∧
      ∃ r ∈ runs, RootCallCtx dc lc H env pool accounts ix.data.slice r.context ∧
        ∃ inputs req bytes,
          pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
          aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
            inputs.request = .ok (.Ok req) ∧
          r.context.data.val = req.val ∧
          AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
            r.context.program_id r.context.accounts r.context.data r.context.current_slot = .ok (.Ok bytes) ∧
          (∀ rentMin, ClusterRentMinAt env rentMin →
            AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧ paid root vault inputs)
  | _ => False

theorem payment_of_f16
    {extra : InvocationSyscalls7 → Execution21 → Prop}
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (hRoot : RootClassF16NoG3 (oracleSpec dc lc H) extra pool cells lamports
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost e)
    (hIdentify : ∀ env, extra env e → RootCallIdentifiedAt dc lc H runs env pool e)
    (hMagic : terminalRoot pool e)
    (hShape : NativeVaultShape pool (e.pre vault))
    (hDebit : (e.post vault).copied_lamports.val < (e.pre vault).copied_lamports.val) :
    submittedPayment dc lc H pool vault runs e := by
  cases hRoot with
  | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact False.elim (hNe hMagic.1)
  | poolRoot env _ hSucc hEp hExtra =>
    cases hEp with
    | mk ix infos sg b a ok body hEq hProg hProc hFaith _ hOwner hData hLamports =>
      subst hEq
      obtain ⟨c, hc, inputs, req, bytes, hLoad, hReq, hBytes, hAccept⟩ :=
        oracleCall_of_proc_magic rows.metas rows.clone hProc hMagic.2
      obtain ⟨r, hr, he⟩ := hIdentify env hExtra hProg c hc
      subst c
      refine ⟨env, hProc, r, hr, hc, inputs, req, bytes, hLoad, hReq, hBytes, hAccept, ?_⟩
      intro rentMin hRent
      have hb := bundle (vault := vault) rows hFaith hOwner hData hLamports hRent (fun hm =>
        False.elim ((by decide :
          [65#u8, 83#u8, 81#u8, 56#u8] ≠ [65#u8, 83#u8, 56#u8, 68#u8])
          (hasPoolMagic_eq (asq8_magic hMagic.2) hm)))
      obtain ⟨inp, hLoad', hNat, hp⟩ := terminal_debit_paid env pool vault rentMin infos ix.data.slice _
        hSucc hProc hb hMagic.2 hShape hDebit
      have : inp = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
      subst inp
      exact ⟨hNat, hp⟩

theorem payment_in_suffix
    (h : F16SequenceHyps6 dc lc cells1 H runs pool token system master masterBytes cells lamports
      rows initTx rest before after)
    (ht : t ∈ initTx :: rest) (hc : t.1.committed = true) (he : e ∈ t.1.instructions)
    (hShared : TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cells lamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (hShape : NativeVaultShape pool (e.pre vault))
    (hDebit : (e.post vault).copied_lamports.val < (e.pre vault).copied_lamports.val) :
    terminalRoot pool e ∧ submittedPayment dc lc H pool vault runs e := by
  have hMagic := (debit_in_suffix h ht hc he hShared hShape hDebit).1
  refine ⟨hMagic, ?_⟩
  rcases List.mem_cons.mp ht with rfl | ht
  · rw [h.hInitInsts] at he
    rcases List.mem_cons.mp he with rfl | he
    · rw [h.hInitEq] at hMagic
      have hBad := hMagic.2
      rw [h.hInitMagic] at hBad
      exact False.elim ((by decide : [65#u8, 83#u8, 56#u8, 73#u8] ≠ [65#u8, 83#u8, 81#u8, 56#u8]) hBad)
    · exact payment_of_f16 rows (h.hInitTailRoots e he) (fun _ hx => hx.2.1) hMagic hShape hDebit
  · cases h.hRestClass t ht with
    | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
    | committed _ _ _ roots =>
      exact payment_of_f16 rows (roots e he) (fun _ hx => hx.2.1) hMagic hShape hDebit

#print axioms payment_of_f16
#print axioms payment_in_suffix
end AspisE2E.PortH.RuntimeNP
