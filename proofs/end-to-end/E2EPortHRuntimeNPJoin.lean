import E2EPortHRuntimeNP

/-!
# Restrict the native instruction obligation to top-level Pool calls

The existing shared class suffices for every foreign root. On Pool roots the
remaining evidence keeps the original existential accounts and data, the frozen
environment and the full campaign clause. Vault preprocessing stays explicit.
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

def poolRoot (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call ix _ _ _ _ _ _ => ix.program_id = pool
  | _ => False

/-- The remaining Pool branch of RuntimeMultiIxFaithfulIxModelS.hPoolCall.
The shared class supplies RootSuccess. -/
def poolEvidence (sp : TerminalSpec) (H : Bytes → State)
    (pool vault : solana_pubkey.Pubkey) (rentMin : Nat) (e : Execution21)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  ∃ (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8),
    processInstructionV sp.host pool accounts data = .ok (.Ok ()) ∧
    Nonempty (FaithfulPoolVaultBundleS sp frozenSyscalls7 pool vault rentMin accounts data e) ∧
    ∀ (slot : U64) (rent : solana_rent.Rent),
      pair_forest.process_pair_forest_terminal_with_host_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        sp.host pool accounts data slot rent () () = .ok (.Ok (), (), ()) →
      ∃ r ∈ runs, OracleTerminalVerifierCall H pool accounts data r.context

variable {sp : TerminalSpec} {H : Bytes → State} {pool system vault : solana_pubkey.Pubkey}
  {rentMin : Nat} {runs : List (Submission Bytes State EntryContext Bool)}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {create : SignedCopyOneSemantics}
  {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
  {lp : TransferLamportsPostState} {t : ObservedTransaction13}

theorem instruction_iff {e : Execution21}
    (h : RootClassE2ENoG3 sp pool cells lamports create u s v w lp e) :
    RuntimeMultiIxFaithfulIxModelS sp H pool vault rentMin e runs ↔
      (poolRoot pool e → poolEvidence sp H pool vault rentMin e runs) := by
  constructor
  · intro model hPool
    have hCall : ¬ executionNoCallTo pool e := by
      cases e with
      | call => exact fun hn => hn.1 hPool
      | atom | seq => exact False.elim hPool
    obtain ⟨accounts, data, _, hProc, hb, hc⟩ := model.hPoolCall hCall
    exact ⟨accounts, data, hProc, hb, hc⟩
  · intro hPool
    cases h with
    | poolRoot env root hSucc hEp _ =>
      cases hEp with
      | mk ix infos sg b a ok body hEq hProg _ _ _ _ _ _ =>
        subst hEq
        obtain ⟨accounts, data, hProc, hb, hc⟩ := hPool hProg
        exact ⟨fun _ hNo => False.elim (hNo.1 hProg),
          fun _ => ⟨accounts, data, hSucc, hProc, hb, hc⟩⟩
    | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom _ hGate =>
      obtain ⟨hNo, hOutside⟩ := foreign_root hNe hAll hEp hAtom hGate
      exact ⟨hOutside vault, fun hCall => False.elim (hCall hNo)⟩

/-- Same transaction, vault, H and runs in both directions. -/
theorem native_iff (h : TxClassSharedE2ENoG3 sp pool system cells lamports create u s v w lp t) :
    NativeVaultIxModelE2ES sp H pool vault rentMin t runs ↔
      RuntimeAbortedRollback vault t ∧
      (t.1.committed = true → t.1.entry vault = t.1.before vault) ∧
      (t.1.committed = true → ∀ e ∈ t.1.instructions,
        poolRoot pool e → poolEvidence sp H pool vault rentMin e runs) := by
  have roots : t.1.committed = true → ∀ e ∈ t.1.instructions,
      RootClassE2ENoG3 sp pool cells lamports create u s v w lp e := by
    intro hc
    cases h with
    | committed _ _ _ hr => exact hr
    | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
  exact ⟨fun m => ⟨m.hRollback, m.hPreprocess,
      fun hc e he => (instruction_iff (roots hc e he)).mp (m.hIxs hc e he)⟩,
    fun ⟨hr, hp, hi⟩ => ⟨hr, hp, fun hc e he =>
      (instruction_iff (roots hc e he)).mpr (hi hc e he)⟩⟩

/-- A vault already known to be non-System-owned cannot be the fee payer
or nonce account. This does require ownership at this transaction's entry
to the sequence, before preprocessing. -/
theorem rollback_of_nonSystem
    (h : TxClassSharedE2ENoG3 sp pool system cells lamports create u s v w lp t)
    (hOwn : (t.1.before vault).copied_owner ≠ system) : RuntimeAbortedRollback vault t := by
  intro hf
  cases h with
  | committed hc _ _ _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
  | failed _ row =>
    have hd := failed_vault_data43 system vault t.1 row hOwn
    obtain ⟨fp, _, hfp, _, ho, _, hl, _⟩ := row
    have hne : vault ≠ fp := fun he => hOwn (he.symm ▸ hfp)
    have ext : ∀ x y : account_write.AccountCopyV1,
        x.copied_owner = y.copied_owner → x.copied_lamports = y.copied_lamports →
        x.copied_data = y.copied_data → x = y := by
      intro x y
      cases x
      cases y
      simp only [account_write.AccountCopyV1.mk.injEq]
      exact fun h1 h2 h3 => ⟨h1, h2, h3⟩
    exact ext _ _ (ho vault) (hl vault hne) hd

/-- Pointwise replacement for the transaction class in the funds theorem.
The shared class and all vault and submission indices stay unchanged. -/
theorem txClass_iff {natives : List NativeVaultSpec} :
    TxClassE2ENoG3 sp H pool system cells lamports create u s v w lp natives runs t ↔
      TxClassSharedE2ENoG3 sp pool system cells lamports create u s v w lp t ∧
      ∀ nv ∈ natives, RuntimeAbortedRollback nv.vaultKey t ∧
        (t.1.committed = true → t.1.entry nv.vaultKey = t.1.before nv.vaultKey) ∧
        (t.1.committed = true → ∀ e ∈ t.1.instructions,
          poolRoot pool e → poolEvidence sp H pool nv.vaultKey nv.rentMin e runs) :=
  ⟨fun h => ⟨h.shared, fun nv hv => (native_iff h.shared).mp (h.native nv hv)⟩,
    fun ⟨h, hn⟩ => ⟨h, fun nv hv => (native_iff h).mpr (hn nv hv)⟩⟩

#print axioms txClass_iff
#print axioms instruction_iff
#print axioms native_iff
#print axioms rollback_of_nonSystem
end AspisE2E.PortH.RuntimeNP
