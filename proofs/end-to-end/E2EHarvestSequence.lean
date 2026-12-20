import E2EHarvestRoot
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

private theorem invocation_ix_list_solvency
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat) (hRentPos : 0 < rentMin)
    (es : List Execution21)
    (runs : List (Submission Bytes State EntryContext Bool))
    (before after : PhysicalAccountState)
    (hShape0 : NativeVaultShape program_id (before vaultKey))
    (hRent0 : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Thread21 es before after)
    (hIxs : ∀ e ∈ es, NativeVaultShape program_id (e.pre vaultKey) →
      ∃ dep wit, VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx e) dep wit ∧
        (0 < wit → ∃ r ∈ runs, VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
          (ixAsObservedTx e) dep wit r.context)) :
    ∃ ixDeltas : List (Nat × Nat),
      List.Forall₂ (fun e dw =>
        VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx e) dw.1 dw.2 ∧
        (0 < dw.2 → ∃ r ∈ runs,
          VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
            (ixAsObservedTx e) dw.1 dw.2 r.context)) es ixDeltas ∧
      NativeVaultShape program_id (after vaultKey) ∧
      rentMin ≤ (after vaultKey).copied_lamports.val ∧
      (before vaultKey).copied_lamports.val + sumDeposited ixDeltas * NATIVE_SOL_UNIT ≤
        (after vaultKey).copied_lamports.val + sumWithdrawn ixDeltas * NATIVE_SOL_UNIT := by
  induction es generalizing before with
  | nil =>
    cases hThread
    exact ⟨[], List.Forall₂.nil, hShape0, hRent0, by simp [sumDeposited, sumWithdrawn]⟩
  | cons e rest ih =>
    cases hThread with
    | cons _ _ _ _ hPreEq hTailTh =>
      subst hPreEq
      obtain ⟨dep, wit, hBaseE, hOrE⟩ := hIxs e (List.mem_cons_self ..) hShape0
      obtain ⟨hMidShape, hMidRent, hStep⟩ :=
        vault_projected33_step_solvency_additive program_id vaultKey rentMin dep wit (ixAsObservedTx e)
          hRentPos hBaseE hShape0 hRent0
      obtain ⟨restDs, hRestF2, hEndShape, hEndRent, hRestSolv⟩ :=
        ih e.post hMidShape hMidRent hTailTh (fun e' he' => hIxs e' (List.mem_cons_of_mem _ he'))
      refine ⟨(dep, wit) :: restDs, List.Forall₂.cons ⟨hBaseE, hOrE⟩ hRestF2, hEndShape, hEndRent, ?_⟩
      simp only [sumDeposited, sumWithdrawn, Nat.add_mul]
      simp only [ixAsObservedTx, Transaction21.after, ↓reduceIte] at hStep
      omega

private theorem invocation_tx_solvency
    (H : Bytes → State)
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (vault : solana_pubkey.Pubkey) (rentMin : Nat) (hRentPos : 0 < rentMin)
    (t : ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool))
    (hShape0 : NativeVaultShape pool (t.1.before vault))
    (hRent0 : rentMin ≤ (t.1.before vault).copied_lamports.val)
    (hRt : TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cells lamports
      rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t ∧
      (t.1.committed = true → (t.1.entry vault).copied_lamports = (t.1.before vault).copied_lamports) ∧
      (t.1.committed = true → ∀ e ∈ t.1.instructions, invocationRent rows rentMin e ∧
        (NativeVaultShape pool (e.pre vault) →
          (e.post vault).copied_lamports.val < (e.pre vault).copied_lamports.val →
          rootReceipt H pool runs e))) :
    ∃ ixDeltas : List (Nat × Nat),
      VaultProjectedMultiIxOracleTxClass33 H pool vault rentMin t ixDeltas runs ∧
      NativeVaultShape pool (t.1.after vault) ∧
      rentMin ≤ (t.1.after vault).copied_lamports.val ∧
      (t.1.before vault).copied_lamports.val + sumDeposited ixDeltas * NATIVE_SOL_UNIT ≤
        (t.1.after vault).copied_lamports.val + sumWithdrawn ixDeltas * NATIVE_SOL_UNIT := by
  have distinct := rows.hPoolNeSys system rows.systemId
  obtain ⟨hs, entry, calls⟩ := hRt
  cases hCom : t.1.committed with
  | false =>
    have hRb := rollback_of_nonSystem (vault := vault) hs (fun he => distinct (hShape0.1.symm.trans he)) hCom
    have hAfterEq : t.1.after vault = t.1.before vault := by
      simp [Transaction21.after, hCom, hRb]
    rw [hAfterEq]
    exact ⟨[], .aborted hCom hRb rfl, hShape0, hRent0, by simp [sumDeposited, sumWithdrawn]⟩
  | true =>
    have frame : t.1.committed = true → t.1.entry vault = t.1.before vault := by
      intro hc
      have hf := entry hc
      cases hs with
      | failed h _ => exact False.elim (Bool.false_ne_true (h.symm.trans hc))
      | committed _ pre _ _ =>
        obtain ⟨ho, hd | hsys⟩ := pre.2 vault
        · have ext : ∀ a b : account_write.AccountCopyV1,
              a.copied_owner = b.copied_owner → a.copied_lamports = b.copied_lamports →
              a.copied_data = b.copied_data → a = b := by
            intro a b
            cases a
            cases b
            simp only [account_write.AccountCopyV1.mk.injEq]
            exact fun x y z => ⟨x, y, z⟩
          exact ext _ _ ho hf hd
        · exact False.elim (distinct (hShape0.1.symm.trans hsys))
    have hPre := frame hCom
    cases hs with
    | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hCom))
    | committed _ _ thread roots =>
     have hTh : Thread21 t.1.instructions t.1.entry t.1.tentative := by
       simpa only [Transaction21.after, hCom, ↓reduceIte] using thread
     have hShapeE : NativeVaultShape pool (t.1.entry vault) := by rw [hPre]; exact hShape0
     have hRentE : rentMin ≤ (t.1.entry vault).copied_lamports.val := by rw [hPre]; exact hRent0
     obtain ⟨ixDeltas, hF2, hShapeT, hRentT, hSolv⟩ :=
       (invocation_ix_list_solvency) H pool vault rentMin hRentPos
         t.1.instructions runs t.1.entry t.1.tentative hShapeE hRentE hTh (fun e he shape =>
           root_projection rows (roots e he) (calls hCom e he).1 ((calls hCom e he).2 shape) shape)
     have hAfterEq : t.1.after vault = t.1.tentative vault := by
       simp [Transaction21.after, hCom]
     rw [hAfterEq]
     rw [hPre] at hSolv
     exact ⟨ixDeltas, .committed hCom hPre hTh hF2, hShapeT, hRentT, hSolv⟩

theorem invocation_seq_solvency
    (H : Bytes → State)
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (vault : solana_pubkey.Pubkey) (rentMin : Nat) (hRentPos : 0 < rentMin)
    (ts : List ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool))
    (before after : PhysicalAccountState)
    (hInitShape : NativeVaultShape pool (before vault))
    (hInitRent : rentMin ≤ (before vault).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hRt : ∀ t ∈ ts, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cells lamports
      rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t ∧
      (t.1.committed = true → (t.1.entry vault).copied_lamports = (t.1.before vault).copied_lamports) ∧
      (t.1.committed = true → ∀ e ∈ t.1.instructions, invocationRent rows rentMin e ∧
        (NativeVaultShape pool (e.pre vault) →
          (e.post vault).copied_lamports.val < (e.pre vault).copied_lamports.val →
          rootReceipt H pool runs e))) :
    ∃ txIxDeltas : List (List (Nat × Nat)),
      List.Forall₂ (fun t ixDs =>
        VaultProjectedMultiIxOracleTxClass33 H pool vault rentMin t ixDs runs) ts txIxDeltas ∧
      NativeVaultShape pool (after vault) ∧
      rentMin ≤ (after vault).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vault
        (txIxDeltas.map fun ds => (sumDeposited ds, sumWithdrawn ds)) before after ∧
      NativeAdditiveSolvencyConclusion vault txIxDeltas.flatten before after := by
  have hMain :
      ∃ txIxDeltas : List (List (Nat × Nat)),
        List.Forall₂ (fun t ixDs =>
          VaultProjectedMultiIxOracleTxClass33 H pool vault rentMin t ixDs runs) ts txIxDeltas ∧
        NativeVaultShape pool (after vault) ∧
        rentMin ≤ (after vault).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vault
          (txIxDeltas.map fun ds => (sumDeposited ds, sumWithdrawn ds)) before after := by
    induction ts generalizing before with
    | nil =>
      cases hThread
      exact ⟨[], List.Forall₂.nil, hInitShape, hInitRent,
        by simp [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn]⟩
    | cons t rest ih =>
      obtain ⟨hPreEq, hTailTh⟩ := hThread
      subst hPreEq
      obtain ⟨ixDs, hCls, hMidShape, hMidRent, hStep⟩ :=
        invocation_tx_solvency H rows vault rentMin hRentPos t runs
          hInitShape hInitRent (hRt t (List.mem_cons_self ..))
      obtain ⟨restDss, hRestF2, hEndShape, hEndRent, hRestSolv⟩ :=
        ih t.1.after hMidShape hMidRent hTailTh (fun t' ht' => hRt t' (List.mem_cons_of_mem _ ht'))
      refine ⟨ixDs :: restDss, List.Forall₂.cons hCls hRestF2, hEndShape, hEndRent, ?_⟩
      unfold NativeAdditiveSolvencyConclusion at hRestSolv ⊢
      simp only [List.map_cons, sumDeposited, sumWithdrawn, Nat.add_mul]
      omega
  obtain ⟨txIxDeltas, hF2, hEndShape, hEndRent, hMapSolv⟩ := hMain
  refine ⟨txIxDeltas, hF2, hEndShape, hEndRent, hMapSolv, ?_⟩
  unfold NativeAdditiveSolvencyConclusion at hMapSolv ⊢
  rw [← sumDeposited_map_eq_flatten, ← sumWithdrawn_map_eq_flatten]
  exact hMapSolv

#print axioms invocation_seq_solvency
end AspisE2E.PortH.RuntimeNP
