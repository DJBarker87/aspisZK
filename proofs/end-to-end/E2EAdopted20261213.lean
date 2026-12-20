import AspisParserControl
import AspisVaultCallSafety
import contracts.RuntimeFaithful31
import contracts.S2TrustedSdkBorrow_PoolBorrowCarried

/-!
# E2EAdopted20261213 — Solana runtime rows adopted on 13 December 2026

Owner decision, 13 December 2026: four remaining Solana runtime / SDK boundary rows from Track F1
are adopted as named `Prop` rows (never as Lean `axiom` declarations), following the style of the
11 December 2026 G2, G3, and G5 rows (`E2EPortHG3Rows.lean`, `E2EPortHL5Core.lean`):

1. `runtimeLogReturns`: `solana_msg.sol_log` returns `.ok ()` on the three verifier error tags
   `"r1:error:Relation"`, `"r1:error:Parse"`, and `"r1:error:Merkle"`.
2. `AllocatePreservesOwnerRow`: a successful System `allocate` CPI on a System-owned account
   leaves that account System-owned.
3. `CopyOwnerAndAccountFrame`: a successful `invoke_signed_copy_owner_and_account_v1` CPI leaves
   every account not marked writable in the instruction's `AccountMeta` list unchanged.
4. `DataIsEmptyLink`: `AccountInfo.data_is_empty` returning `.ok true` on an indexed slice element
   implies its carried cell data is empty.

Each row carries the exact F1 definition, the Agave / Solana SDK source reference, and a concrete
satisfiability witness (and parametric model witness where an opaque Aeneas external appears) so
that none of the four rows is vacuous or `False`.

No `sorry`, no `native_decide`, no new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.Adopted20261213

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.VaultConfig (instruction)

/-! ## 1. `runtimeLogReturns` -/

/-- Parametric form of `runtimeLogReturns` over an arbitrary `sol_log` interpretation. -/
def RuntimeLogReturnsFor (logFn : Str → Result Unit) : Prop :=
  logFn (toStr "r1:error:Relation") = .ok () ∧
  logFn (toStr "r1:error:Parse") = .ok () ∧
  logFn (toStr "r1:error:Merkle") = .ok ()

/-- **ROW `runtimeLogReturns`, ADOPTED by the owner 13 Dec 2026 as standard Solana runtime behaviour.**

Matches `AspisE2E.PortH.G1.Labelled.runtimeLogReturns` (`proofs/end-to-end/E2EHarvestRuntimeLogPin.lean:9-12`
on `archive/codex/f1-harvest-20261212`).

Source reference:
- Solana SDK: `solana-msg-2.2.1/src/lib.rs:41` (`solana_msg::sol_log` invokes syscall `sol_log_`,
  logging the UTF-8 message string to the transaction log buffer and returning `()`).
- Agave runtime: `program-runtime/src/sysvar_cache.rs` / `programs/bpf_loader/src/syscalls/logging.rs`
  (`SyscallLog::rust` returns `Ok(0)` once the UTF-8 slice is valid and within compute budget).
- Aspis verifier call site: `programs/r1-cost-probe/src/lib.rs:55` (`fn error(e: verifier::Error)`
  calling `msg!(error_log(e))` before returning `ProgramError::InvalidInstructionData`). -/
def runtimeLogReturns : Prop :=
  RuntimeLogReturnsFor AspisX1.solana_msg.sol_log

/-- Equivalence between `runtimeLogReturns` and unchanged `AspisX1.error` on the three verifier error
variants (matching `E2EHarvestRuntimeLogPin.lean:14-27`). -/
theorem runtimeLogReturns_iff_unchanged_error : runtimeLogReturns ↔
    ∀ e : AspisX1.aspis_r1_cost_probe.verifier.Error,
      (e = .Relation ∨ e = .Parse ∨ e = .Merkle) →
      AspisX1.error e = .ok .InvalidInstructionData := by
  constructor
  · rintro ⟨r, p, m⟩ e (h | h | h) <;> subst e <;>
      simp only [AspisX1.error, AspisX1.error_log, bind_ok, r, p, m]
  · intro unchanged
    have extract : ∀ e : AspisX1.aspis_r1_cost_probe.verifier.Error,
        (e = .Relation ∨ e = .Parse ∨ e = .Merkle) →
        ∀ msg, AspisX1.error_log e = .ok msg → AspisX1.solana_msg.sol_log msg = .ok () := by
      intro e mem msg tag
      have h := unchanged e mem
      simp only [AspisX1.error, tag, bind_ok] at h
      obtain ⟨⟨⟩, ret, _⟩ := (AspisRefine.Parser.bind_eq_ok_iff _ _ _).mp h
      exact ret
    exact ⟨extract .Relation (.inl rfl) _ rfl,
      extract .Parse (.inr (.inl rfl)) _ rfl,
      extract .Merkle (.inr (.inr rfl)) _ rfl⟩

/-- Satisfiability witness for `RuntimeLogReturnsFor`: the standard Agave `sol_log` interpretation
(`fun _ => .ok ()`) satisfies `RuntimeLogReturnsFor`. -/
theorem runtimeLogReturnsFor_sat : ∃ logFn : Str → Result Unit, RuntimeLogReturnsFor logFn :=
  ⟨fun _ => .ok (), rfl, rfl, rfl⟩

/-- Non-triviality witness: `RuntimeLogReturnsFor` is not a tautology; a failing `sol_log` model
violates it. -/
theorem runtimeLogReturnsFor_refutable :
    ∃ logFn : Str → Result Unit, ¬ RuntimeLogReturnsFor logFn := by
  refine ⟨fun _ => .fail .panic, ?_⟩
  rintro ⟨h, _, _⟩
  exact absurd h (by simp)

/-! ## 2. `AllocatePreservesOwnerRow` -/

/-- A returned `core.result.Result` is `Ok` (matching `E2EPortHG3Rows.lean`). -/
def resOk {A E : Type} : core.result.Result A E → Prop
  | .Ok _ => True
  | .Err _ => False

/-- The CPI call record answered `Ok` (matching `E2EPortHG3Rows.lean`). -/
def CallSucceeded {R : Type} : CallRecord R → Prop
  | .invoke _ _ _ _ r => resOk r
  | .invoke_signed _ _ _ _ _ r => resOk r
  | .invoke_copy_v1 _ _ _ _ _ r => resOk r
  | .invoke_copy_two_v1 _ _ _ _ _ _ r => resOk r
  | .invoke_signed_copy_v1 _ _ _ _ _ _ r => resOk r
  | .invoke_signed_copy_owner_and_account_v1 _ _ _ _ _ _ _ r => resOk r
  | .invoke_signed_copy_two_v1 _ _ _ _ _ _ _ r => resOk r

/-- A per-instruction System clause between pre-state and post-state (matching `E2EPortHL5Core.lean:41-42`). -/
abbrev SystemClause :=
  solana_pubkey.Pubkey → AspisX2.solana_instruction.Instruction →
    AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop

/-- A System clause applied to one combined-log entry (matching `E2EPortHL5Core.lean:44-48`). -/
def SystemClauseStep {R : Type} (cl : SystemClause) (system : solana_pubkey.Pubkey)
    (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState)
    (st : AspisX2.PhysicalAccountState) : Entry R → Prop
  | .pool c => CallSucceeded c → cl system (instruction c) st (poolEffect u s st c)
  | .verifier _ => True
  | .WRITE _ _ _ _ _ => True

/-- A System clause folded across every entry of a root's combined log (matching `E2EPortHL5Core.lean:52-57`). -/
def SystemClauseLog {R : Type} (cl : SystemClause) (system : solana_pubkey.Pubkey)
    (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState)
    (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState) :
    AspisX2.PhysicalAccountState → List (Entry R) → Prop
  | _, [] => True
  | st, e :: rest =>
      SystemClauseStep cl system u s st e ∧
      SystemClauseLog cl system u s v w (effect u s v w st e) rest

/-- Clause of `AllocatePreservesOwnerRow` (matching `E2EPortHL5Core.lean:90-94`). -/
def AllocateOwnerClause (system : solana_pubkey.Pubkey) (ix : AspisX2.solana_instruction.Instruction)
    (st post : AspisX2.PhysicalAccountState) : Prop :=
  ix.program_id = system →
  ∀ account space, AspisX2.solana_system_interface.instruction.allocate account space = .ok ix →
    (st account).copied_owner = system → (post account).copied_owner = system

/-- **ROW `AllocatePreservesOwnerRow`, ADOPTED by the owner 13 Dec 2026 as standard Solana runtime behaviour.**

Matches `AspisE2E.PortH.L5.AllocatePreservesOwnerRow` (`proofs/end-to-end/E2EPortHL5Core.lean:116-119`
on `archive/codex/f16-porth-20261210`).

Source reference:
- Agave System Program: `programs/system/src/system_processor.rs`, `fn allocate`: checks that the
  target account's data is empty and its owner equals `system_program::id()`, then calls
  `to.set_data_length(space as usize)` without modifying the account's owner field.
- Solana SDK instruction builder: `solana-system-interface-1.0.0/src/instruction.rs:1013`
  (`solana_system_interface::instruction::allocate`). -/
def AllocatePreservesOwnerRow {R : Type} (system : solana_pubkey.Pubkey)
    (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState)
    (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState) :
    AspisX2.PhysicalAccountState → List (Entry R) → Prop :=
  SystemClauseLog AllocateOwnerClause system u s v w

/-- Any owner-preserving CPI post-state model (including one that mutates account data on `allocate`)
satisfies `AllocatePreservesOwnerRow` on every log `L`. -/
theorem allocatePreservesOwnerRow_of_owner_preserving {R : Type} (system : solana_pubkey.Pubkey)
    (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState)
    (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
    (hu : ∀ ix infos st k, (u ix infos st k).copied_owner = (st k).copied_owner)
    (hs : ∀ ix infos seeds st k, (s ix infos seeds st k).copied_owner = (st k).copied_owner) :
    ∀ (st : AspisX2.PhysicalAccountState) (L : List (Entry R)),
      AllocatePreservesOwnerRow system u s v w st L := by
  intro st L
  induction L generalizing st with
  | nil => trivial
  | cons e rest ih =>
    refine ⟨?_, ih (effect u s v w st e)⟩
    cases e with
    | pool c =>
      intro _ _ account _ _ hOwn
      cases c with
      | invoke _ _ ix infos _ => exact (hu ix infos st account).trans hOwn
      | invoke_signed _ _ ix infos seeds _ => exact (hs ix infos seeds st account).trans hOwn
      | invoke_copy_v1 _ _ ix infos _ _ => exact (hu ix infos st account).trans hOwn
      | invoke_copy_two_v1 _ _ ix infos _ _ _ => exact (hu ix infos st account).trans hOwn
      | invoke_signed_copy_v1 _ _ ix infos seeds _ _ => exact (hs ix infos seeds st account).trans hOwn
      | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ =>
        exact (hs ix infos seeds st account).trans hOwn
      | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ =>
        exact (hs ix infos seeds st account).trans hOwn
    | verifier _ => trivial
    | WRITE _ _ _ _ _ => trivial

/-- Concrete satisfiability witness for `AllocatePreservesOwnerRow`: a model that zero-fills
`copied_data` to `n` bytes (or preserves data) while keeping `copied_owner` unchanged satisfies
`AllocatePreservesOwnerRow` for every `system`, `st`, and log `L`. -/
theorem allocatePreservesOwnerRow_sat {R : Type} (system : solana_pubkey.Pubkey)
    (newData : AspisX2.account_write.AccountCopyV1 → alloc.vec.Vec U8) :
    ∃ (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState)
      (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState),
      ∀ (st : AspisX2.PhysicalAccountState) (L : List (Entry R)),
        AllocatePreservesOwnerRow system u s v w st L := by
  let mutate : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState :=
    fun st k => { st k with copied_data := newData (st k) }
  refine ⟨fun _ _ st => mutate st, fun _ _ _ st => mutate st,
    fun _ _ st => st, fun _ _ _ _ st => st, ?_⟩
  exact allocatePreservesOwnerRow_of_owner_preserving system _ _ _ _
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

/-! ## 3. `CopyOwnerAndAccountFrame` -/

/-- **ROW `CopyOwnerAndAccountFrame`, ADOPTED by the owner 13 Dec 2026 as standard Solana runtime behaviour.**

Matches `AspisE2E.PortH.L5.CopyOwnerAndAccountFrame` (`proofs/end-to-end/E2EPortHL5Sem.lean:30-33`
on `archive/codex/f16-porth-20261210`).

Source reference:
- Agave runtime CPI privilege enforcement: `program-runtime/src/invoke_context.rs`
  (`prepare_instruction` / `update_callee_account` / `update_caller_account` reject writes to
  non-writable accounts and write back only accounts marked `is_writable` in the instruction's
  `AccountMeta` list).
- Pool wrapper: `programs/aspis-pool/src/account_write.rs:168-191`
  (`invoke_signed_copy_owner_and_account_v1` delegates to `solana_program::program::invoke_signed`
  and reads back the owner and account copy from `account_infos`). -/
def CopyOwnerAndAccountFrame (post : AspisX2.SignedInvocationPostState) : Prop :=
  ∀ ix infos seeds oi ai own cp before,
    AspisX2.account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai =
      .ok (.Ok (own, cp)) →
    ∀ key, ¬ AspisX2.instructionWritable ix key → post ix infos seeds before key = before key

/-- Concrete satisfiability witness for `CopyOwnerAndAccountFrame`: for any arbitrary update rule
`update` applied to writable accounts, masking writes by `instructionWritable` yields a
`SignedInvocationPostState` satisfying `CopyOwnerAndAccountFrame`. -/
theorem copyOwnerAndAccountFrame_sat
    (update : AspisX2.SignedInvocationPostState) :
    ∃ post : AspisX2.SignedInvocationPostState,
      CopyOwnerAndAccountFrame post ∧
      ∀ ix infos seeds before key, AspisX2.instructionWritable ix key →
        post ix infos seeds before key = update ix infos seeds before key := by
  classical
  let post : AspisX2.SignedInvocationPostState := fun ix infos seeds before key =>
    if AspisX2.instructionWritable ix key then update ix infos seeds before key else before key
  refine ⟨post, ?_, ?_⟩
  · intro ix infos seeds _ _ _ _ before _ key hnw
    simp only [post, hnw, ↓reduceIte]
  · intro ix infos seeds before key hw
    simp only [post, hw, ↓reduceIte]

/-! ## 4. `DataIsEmptyLink` -/

/-- Parametric form of `DataIsEmptyLink` over an arbitrary `AccountInfo.data_is_empty` interpretation. -/
def DataIsEmptyLinkFor (isEmptyFn : AspisX2.solana_account_info.AccountInfo → Result Bool)
    (cellBytes : AspisX2.PoolCellBytes)
    (ac : Slice AspisX2.solana_account_info.AccountInfo) : Prop :=
  ∀ i a, Slice.index_usize ac i = .ok a →
    isEmptyFn a = .ok true → (cellBytes a.data).val = []

/-- **ROW `DataIsEmptyLink`, ADOPTED by the owner 13 Dec 2026 as standard Solana runtime behaviour.**

Matches `AspisE2E.PortH.L5.DataIsEmptyLink` (`proofs/end-to-end/E2EPortHL5Sem.lean:36-38`
on `archive/codex/f16-porth-20261210`).

Source reference:
- Solana SDK: `solana-account-info-2.3.0/src/lib.rs:101` (`AccountInfo::data_is_empty(&self) -> bool`
  returns `self.data.borrow().is_empty()`, checking whether the underlying `Rc<RefCell<&mut [u8]>>`
  data slice has length zero). -/
def DataIsEmptyLink (cellBytes : AspisX2.PoolCellBytes)
    (ac : Slice AspisX2.solana_account_info.AccountInfo) : Prop :=
  DataIsEmptyLinkFor AspisX2.solana_account_info.AccountInfo.data_is_empty cellBytes ac

/-- Pointwise characterisation of `DataIsEmptyLink` from the boolean emptiness equation
(matching `E2EPortHL5Sem.lean:40-46`). -/
theorem dataIsEmptyLink_of_equation {cells : AspisX2.PoolCellBytes}
    (ac : Slice AspisX2.solana_account_info.AccountInfo)
    (h : ∀ a : AspisX2.solana_account_info.AccountInfo,
      AspisX2.solana_account_info.AccountInfo.data_is_empty a =
        .ok (decide ((cells a.data).val = []))) :
    DataIsEmptyLink cells ac := by
  intro i a _ he
  rw [h] at he
  exact of_decide_eq_true (Result.ok_injective he)

/-- Direct satisfiability witness for `DataIsEmptyLink`: the empty-cell map satisfies
`DataIsEmptyLink` on every account slice without assuming any equation on the opaque extern. -/
theorem dataIsEmptyLink_sat :
    ∃ cellBytes : AspisX2.PoolCellBytes,
      ∀ ac : Slice AspisX2.solana_account_info.AccountInfo, DataIsEmptyLink cellBytes ac := by
  refine ⟨fun _ => Array.to_slice (Array.repeat 0#usize 0#u8), ?_⟩
  intro _ _ _ _ _
  rfl

/-- Parametric satisfiability witness for `DataIsEmptyLinkFor`: under the standard Solana SDK
semantics `isEmptyFn a = .ok (decide ((cellBytes a.data).val = []))`, `DataIsEmptyLinkFor` holds
for EVERY `cellBytes : PoolCellBytes` (including non-empty slices) and every account slice `ac`. -/
theorem dataIsEmptyLinkFor_sat (cellBytes : AspisX2.PoolCellBytes) :
    ∃ isEmptyFn : AspisX2.solana_account_info.AccountInfo → Result Bool,
      ∀ ac : Slice AspisX2.solana_account_info.AccountInfo,
        DataIsEmptyLinkFor isEmptyFn cellBytes ac := by
  refine ⟨fun a => .ok (decide ((cellBytes a.data).val = [])), ?_⟩
  intro _ _ a _ he
  exact of_decide_eq_true (Result.ok_injective he)

#print axioms runtimeLogReturns_iff_unchanged_error
#print axioms runtimeLogReturnsFor_sat
#print axioms runtimeLogReturnsFor_refutable
#print axioms allocatePreservesOwnerRow_of_owner_preserving
#print axioms allocatePreservesOwnerRow_sat
#print axioms copyOwnerAndAccountFrame_sat
#print axioms dataIsEmptyLink_of_equation
#print axioms dataIsEmptyLink_sat
#print axioms dataIsEmptyLinkFor_sat

end AspisE2E.Adopted20261213
