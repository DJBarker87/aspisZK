import E2EHarvestQuotaWire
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

/-- Only a changed balance at the tracked key needs a payer-owner check.
No fee amount, nonce account, or account data preimage is needed. -/
def balanceFootprint (system key : solana_pubkey.Pubkey) (tx : ObservedTransaction13) : Prop :=
  (tx.1.entry key).copied_lamports ≠ (tx.1.before key).copied_lamports →
    (tx.1.before key).copied_owner = system

theorem footprint_of_feeImage (key : solana_pubkey.Pubkey) (h : feeImage system t) :
    balanceFootprint system key t := by
  obtain ⟨payer,prior,nonce,eq,owner⟩ := h
  intro change
  rw [eq] at change ⊢
  by_cases same : key = payer
  · subst key
    simpa only [AspisRefine.BorrowFix42.Preimage42] using owner
  · exact False.elim (change (by simp only [AspisRefine.BorrowFix42.Preimage42, ite_eq_right same]))

theorem footprint_balance (distinct : pool ≠ system) (h : balanceFootprint system vault t)
    (shape : NativeVaultShape pool (t.1.before vault)) :
    (t.1.entry vault).copied_lamports = (t.1.before vault).copied_lamports := by
  exact Classical.byContradiction fun ne => distinct (shape.1.symm.trans (h ne))

private theorem footprint_root_shape {rentMin : Nat}
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (hRoot : RootClassE2ENoG3 (oracleSpec dc lc H) pool cells lamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost e)
    (hRent : invocationRent rows rentMin e)
    (hShape : NativeVaultShape pool (e.pre vault)) :
    NativeVaultShape pool (e.post vault) := by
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
      exact terminal_preserves_shape env pool vault rentMin infos ix.data.slice _
        hSucc hProc hb hm.2 hShape
  · exact (nonterminal_preserves rows hRoot hm hShape).1

/-- Propagate the owner before using the fee observation at each position.
This requires neither submitted receipts nor a withdrawal witness. -/
theorem sequence_entry_of_footprint {ts : List ObservedTransaction13} {rentMin : Nat}
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (history : Transactions13 ts before after)
    (shared : ∀ t ∈ ts, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cells lamports
      rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (fees : ∀ t ∈ ts, t.1.committed = true → balanceFootprint system vault t)
    (rent : ∀ t ∈ ts, t.1.committed = true → ∀ e ∈ t.1.instructions, invocationRent rows rentMin e)
    (initial : NativeVaultShape pool (before vault)) :
    ∀ t ∈ ts, t.1.committed = true → t.1.entry vault = t.1.before vault := by
  have distinct := rows.hPoolNeSys system rows.systemId
  induction ts generalizing before with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨hb, ht⟩ := history
    subst hb
    have hs := shared t List.mem_cons_self
    have frame : t.1.committed = true → t.1.entry vault = t.1.before vault := by
      intro hc
      have hf := footprint_balance distinct (fees t List.mem_cons_self hc) initial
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
        · exact False.elim (distinct (initial.1.symm.trans hsys))
    intro tx member
    rcases List.mem_cons.mp member with rfl | hm
    · exact frame
    apply ih ht (fun x hx => shared x (List.mem_cons_of_mem _ hx))
      (fun x hx => fees x (List.mem_cons_of_mem _ hx))
      (fun x hx => rent x (List.mem_cons_of_mem _ hx)) _ tx hm
    have rb := rollback_of_nonSystem (vault := vault) hs (fun he => distinct (initial.1.symm.trans he))
    cases hs with
    | failed hf _ =>
      have eq : t.1.after vault = t.1.before vault := by simp [Transaction21.after, hf, rb hf]
      rw [eq]
      exact initial
    | committed hc _ thread roots =>
      have start : NativeVaultShape pool (t.1.entry vault) := by rw [frame hc]; exact initial
      have pass : ∀ (es : List Execution21) (b a : PhysicalAccountState), Thread21 es b a →
          (∀ e ∈ es, NativeVaultShape pool (e.pre vault) → NativeVaultShape pool (e.post vault)) →
          NativeVaultShape pool (b vault) → NativeVaultShape pool (a vault) := by
        intro es b a th
        induction th with
        | nil => exact fun _ h => h
        | cons e rest b a he _ ind =>
          subst he
          intro step h
          exact ind (fun y hy => step y (List.mem_cons_of_mem _ hy)) (step e List.mem_cons_self h)
      exact pass _ _ _ thread (fun e he => footprint_root_shape rows (roots e he)
        (rent t List.mem_cons_self hc e he)) start

#print axioms footprint_of_feeImage
#print axioms sequence_entry_of_footprint
end AspisE2E.PortH.RuntimeNP
