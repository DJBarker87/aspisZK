import E2EPortHM2Append
import E2ECheckpointRootInvariant

/-!
# E2EPortHM2Ckpt: the checkpoint-history consumers of the zero-assign premise, with the row instead

Task M2 of `docs/end-to-end/F16-PORTH-RESULT.md` section 13.3, first two of the ~35 declarations.  Row versions of
`foreign_pool_calls_preserve_checkpoint_history` and `fold_preserves_checkpoint_history_no_192_write` of
`E2ECheckpointRootInvariant`: the premise `zeroAssign : ForeignZeroAssignCpi pool u s v` is replaced by
`hZ : ZeroAssignCpiLog pool u s v w before log` and the M1-shaped fact `hOk` (every logged CPI answered `Ok`); the
statements and the proofs are those of the originals, with `fold_preserves_unwritten_pool_key_ofRow` at the one
call site.  The second lemma is an induction on the log, so the row splits with its own recursive structure (no
append lemma needed).  The originals are not modified.  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.BorrowFix6Corrected AspisRefine.Pool.VaultConfig
open AspisRefine.State.Log5
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32
open AspisE2E.CheckpointRoots AspisE2E.PortH.G3

theorem foreign_pool_calls_preserve_checkpoint_history_row {R : Type}
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (calls : List (CallRecord R))
    (history : List (RecordedCheckpoint pool master))
    (hF : ∀ c ∈ calls, (instruction c).program_id ≠ pool)
    (hZ : ZeroAssignCpiLog pool u s v w before (calls.map Entry.pool))
    (hOk : ∀ c ∈ calls, CallSucceeded c)
    (hInv : CheckpointHistoryInv pool master masterBytes history before) :
    CheckpointHistoryInv pool master masterBytes history (fold u s v w before (calls.map Entry.pool)) := by
  intro k ck hDec
  have hCpi : ∀ e ∈ calls.map Entry.pool, match e with
      | .pool c => (instruction c).program_id ≠ pool
      | .verifier (.invoke_for_return_data _ _ ix _ _) => ix.program_id ≠ pool
      | .WRITE a _ _ _ _ => a.key ≠ k := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact hF c hc
  have hOkE : ∀ e ∈ calls.map Entry.pool, EntryCpiOk e := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact hOk c hc
  have h1 := fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame before
    (calls.map Entry.pool) k hZ hOkE hCpi
  have hNz := checkpointAccountDecodes_nonzero hDec
  by_cases hPreOwn : (before k).copied_owner = pool
  · obtain ⟨hO, hD⟩ := h1.1 hPreOwn
    exact hInv k ck (checkpointAccountDecodes_of_data_owner_eq (hO.trans hPreOwn.symm) hD hDec)
  · obtain ⟨x, hxMem, hxNe⟩ := hNz.2
    exact False.elim (hxNe (h1.2 hPreOwn hNz.1 x hxMem))

theorem fold_preserves_checkpoint_history_no_192_write_row {R : Type}
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (log : List (Entry R))
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history before)
    (hBounds : WriteLogInBounds u s v w before log)
    (hZ : ZeroAssignCpiLog pool u s v w before log)
    (hOk : ∀ e ∈ log, EntryCpiOk e)
    (hPoolCpi : ∀ c, .pool c ∈ log → (instruction c).program_id ≠ pool)
    (hNoVer : ∀ c, .verifier c ∉ log)
    (hWriteGood : ∀ a start stop bytes ans, .WRITE a start stop bytes ans ∈ log →
      ans = .Ok () ∧
      account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) ∧
      start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
      (192 < stop.val ∨ (start = 0#usize ∧ bytes.val[2]? = some 80#u8))) :
    CheckpointHistoryInv pool master masterBytes history (fold u s v w before log) := by
  induction log generalizing before with
  | nil => exact hInv
  | cons e tl ih =>
    have hRestP : ∀ c, .pool c ∈ tl → (instruction c).program_id ≠ pool :=
      fun c hc => hPoolCpi c (List.mem_cons_of_mem _ hc)
    have hRestV : ∀ c, .verifier c ∉ tl := fun c hc => hNoVer c (List.mem_cons_of_mem _ hc)
    have hRestW : ∀ a start stop bytes ans, .WRITE a start stop bytes ans ∈ tl → _ :=
      fun a lo hi b ans hm => hWriteGood a lo hi b ans (List.mem_cons_of_mem _ hm)
    cases e with
    | pool c =>
      have hNe := hPoolCpi c (List.mem_cons_self ..)
      have hStep := foreign_pool_calls_preserve_checkpoint_history_row pool master masterBytes u s v w
        ownerRow writeFrame before [c] history
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hNe)
        ⟨hZ.1, trivial⟩ (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hOk _ (List.mem_cons_self ..)) hInv
      exact ih (effect u s v w before (.pool c)) hStep hBounds.2 hZ.2
        (fun e' hm => hOk e' (List.mem_cons_of_mem _ hm)) hRestP hRestV hRestW
    | verifier vc =>
      exact False.elim (hNoVer vc (List.mem_cons_self ..))
    | WRITE a lo hi bytes ans =>
      obtain ⟨rfl, hWrOk, hLoHi, hSub, hBigOrMagic⟩ := hWriteGood a lo hi bytes ans (List.mem_cons_self ..)
      obtain ⟨hInB, hRestB⟩ := hBounds
      have hStep := write_step_preserves_checkpoint_history pool master masterBytes w writeData
        a lo hi bytes before history hInv hLoHi hSub hInB hWrOk
        (hBigOrMagic.elim Or.inl (Or.inr ∘ Or.inl))
      exact ih (w a lo hi bytes before) hStep hRestB hZ.2 (fun e' hm => hOk e' (List.mem_cons_of_mem _ hm)) hRestP hRestV hRestW

#print axioms fold_preserves_checkpoint_history_no_192_write_row

end AspisE2E.PortH.M2
