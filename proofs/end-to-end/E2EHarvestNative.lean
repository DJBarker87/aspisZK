import E2EPortHRuntimeNPJoin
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
variable {sp : TerminalSpec} {H : Bytes → State} {pool system vault : solana_pubkey.Pubkey}
  {rentMin : Nat} {runs : List (Submission Bytes State EntryContext Bool)}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {create : SignedCopyOneSemantics}
  {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
  {lp : TransferLamportsPostState} {t : ObservedTransaction13}

/-- Use the shared failure row at each reached prestate. -/
theorem native_history_of_pool
    {ts : List ObservedTransaction13} {before after : PhysicalAccountState}
    (distinct : pool ≠ system)
    (history : Transactions13 ts before after)
    (positive : 0 < rentMin)
    (initial : NativeVaultShape pool (before vault) ∧
      rentMin ≤ (before vault).copied_lamports.val)
    (shared : ∀ tx ∈ ts, TxClassSharedE2ENoG3 sp pool system cells lamports create u s v w lp tx)
    (entry : ∀ tx ∈ ts, tx.1.committed = true →
      (tx.1.entry vault).copied_lamports = (tx.1.before vault).copied_lamports)
    (calls : ∀ tx ∈ ts, tx.1.committed = true → ∀ e ∈ tx.1.instructions,
      poolRoot pool e → poolEvidence sp H pool vault rentMin e runs) :
    ∀ tx ∈ ts, NativeVaultIxModelE2ES sp H pool vault rentMin tx runs := by
  induction ts generalizing before with
  | nil => simp
  | cons tx ts ih =>
    obtain ⟨hb, ht⟩ := history
    subst hb
    have hs := shared tx List.mem_cons_self
    have rollback := rollback_of_nonSystem (vault := vault) hs
      (fun he => distinct (initial.1.1.symm.trans he))
    have frame : tx.1.committed = true → tx.1.entry vault = tx.1.before vault := by
      intro hc
      have hf := entry tx List.mem_cons_self hc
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
        · exact False.elim (distinct (initial.1.1.symm.trans hsys))
    have model := (native_iff (H := H) (vault := vault) (rentMin := rentMin) (runs := runs) hs).mpr
      ⟨rollback, frame, calls tx List.mem_cons_self⟩
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact model
    have thread : tx.1.committed = true →
        Thread21 tx.1.instructions tx.1.entry tx.1.tentative := by
      intro hc
      cases hs with
      | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
      | committed _ _ h _ => simpa only [Transaction21.after, hc, ↓reduceIte] using h
    obtain ⟨_, _, shape, rent, _⟩ := multiIx33_seq_exhaust_and_solvencyS (sp := sp)
      H pool vault rentMin positive [tx] runs tx.1.before tx.1.after initial.1 initial.2
      ⟨rfl, rfl⟩ (by
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact model.toRuntime thread)
    exact ih ht ⟨shape, rent⟩ (fun x hx => shared x (List.mem_cons_of_mem _ hx))
      (fun x hx => entry x (List.mem_cons_of_mem _ hx))
      (fun x hx => calls x (List.mem_cons_of_mem _ hx)) t hm

#print axioms native_history_of_pool
end AspisE2E.PortH.RuntimeNP
