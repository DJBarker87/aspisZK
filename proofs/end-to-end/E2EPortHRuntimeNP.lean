import E2EPortHG3
import E2EPortHGate

/-!
# Native vaults in foreign execution trees

Carry the lamport inequality along with owner and data. The shared class already
provides the atom rule, endpoints, successful calls and the nested-call gate.
-/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.NativeSol
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisE2E.ForestBase AspisE2E.ForestBase.PortS AspisE2E.OracleRow

theorem noCall_of_noPool (pool : solana_pubkey.Pubkey) (e : Execution21)
    (h : NoPool44 pool e) : executionNoCallTo pool e := by
  induction e with
  | atom => trivial
  | seq _ _ ihx ihy => exact ⟨ihx h.1, ihy h.2⟩
  | call _ _ _ _ _ _ _ ih => exact ⟨h.1, ih h.2⟩

theorem foreign_tree_preserves (pool : solana_pubkey.Pubkey) (e : Execution21) :
    ∀ cur, cur ≠ pool → NoPool44 pool e → AllCallsSucceeded e →
      TreeEndpoints e → AtomPoolOwnerWrite pool cur e →
      ∀ key, (e.pre key).copied_owner = pool →
        (e.post key).copied_owner = pool ∧
        (e.post key).copied_data = (e.pre key).copied_data ∧
        (e.pre key).copied_lamports.val ≤ (e.post key).copied_lamports.val := by
  induction e with
  | atom b a =>
    intro cur hNe _ _ _ hAtom key hOwn
    obtain ⟨hd, ho, hl⟩ := hAtom hNe key hOwn
    exact ⟨ho, hd, hl⟩
  | seq x y ihx ihy =>
    intro cur hNe hNo hAll hEp hAtom key hOwn
    obtain ⟨ho, hd, hl⟩ := ihx cur hNe hNo.1 hAll.1 hEp.2.1 hAtom.1 key hOwn
    rw [hEp.1] at ho hd hl
    obtain ⟨ho', hd', hl'⟩ := ihy cur hNe hNo.2 hAll.2 hEp.2.2 hAtom.2 key ho
    exact ⟨ho', hd'.trans hd, Nat.le_trans hl hl'⟩
  | call ix infos sg b a ok body ih =>
    intro _ _ hNo hAll hEp hAtom key hOwn
    obtain ⟨rfl, hBody⟩ := hAll
    have h := ih ix.program_id hNo.1 hNo.2 hBody hEp.2.2 hAtom key (by rw [hEp.1]; exact hOwn)
    simpa only [Execution21.pre, Execution21.post, ite_true, hEp.1, hEp.2.1] using h

/-- Both consequences needed for the native instruction model, without a separate
outside-ownership premise. The gate excludes every nested Pool call. -/
theorem foreign_root {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hNe : ix.program_id ≠ pool)
    (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
    (hEp : TreeEndpoints (.call ix infos sg b a ok body))
    (hAtom : AtomPoolOwnerWrite pool ix.program_id body)
    (hGate : NestedPoolGateS sp pool body) :
    let e := Execution21.call ix infos sg b a ok body
    executionNoCallTo pool e ∧
      ∀ key, AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2 pool key true
        (executionNoCallTo pool e) e.pre e.post := by
  let e := Execution21.call ix infos sg b a ok body
  have hNo : NoPool44 pool e :=
    ⟨hNe, nested_pool_call_aborts pool body hAll.2 (nestedPoolGateS_orig pool body hGate)⟩
  refine ⟨noCall_of_noPool pool e hNo, ?_⟩
  intro key _ _ ho hd _
  obtain ⟨ho', hd', hl⟩ := foreign_tree_preserves pool e ix.program_id hNe hNo hAll hEp hAtom key ho
  exact ⟨ho', (congrArg (fun data => data.deref.val) hd').trans hd, hl⟩

#print axioms noCall_of_noPool
#print axioms foreign_tree_preserves
#print axioms foreign_root
end AspisE2E.PortH.RuntimeNP
