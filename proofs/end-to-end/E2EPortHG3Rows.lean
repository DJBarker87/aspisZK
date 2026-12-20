import E2EPortHG2

/-!
# E2EPortHG3Rows — the adopted G3 and G5 rows as Lean rows tied to a root's own run

Owner decision, 11 Dec 2026: the two candidate rows of `F16-PORTH-RESULT.md` section 12.3 are ADOPTED with the texts
given there.  This module states them as Lean definitions and proves what can be proved about them without touching
the frozen consumers:

* `ZeroAssignAtomRow` (G3, atom half), per root, tied to the root's own tree;
* `ZeroAssignCpiLog` / `ZeroAssignCpiLog32` (G3, CPI half), a recursive row over the log of the root's own forward
  run, with the success condition taken from the log entry (`CallSucceeded`, `resOk` of the verifier answer);
* `fold_preserves_unwritten_pool_key_ofRow`: the success-conditioned replacement of
  `fold_preserves_unwritten_pool_key` (it needs, besides the row, that every logged CPI answered `Ok`);
* `SystemCreationLog` (G5), the adopted System program post-state row over the log of the root's own run.

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.G3

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase

/-- A returned `core.result.Result` is `Ok`. -/
def resOk {A E : Type} : core.result.Result A E → Prop
  | .Ok _ => True
  | .Err _ => False

/-- The CPI call record answered `Ok` (the success condition taken from the log entry). -/
def CallSucceeded {R : Type} : CallRecord R → Prop
  | .invoke _ _ _ _ r => resOk r
  | .invoke_signed _ _ _ _ _ r => resOk r
  | .invoke_copy_v1 _ _ _ _ _ r => resOk r
  | .invoke_copy_two_v1 _ _ _ _ _ _ r => resOk r
  | .invoke_signed_copy_v1 _ _ _ _ _ _ r => resOk r
  | .invoke_signed_copy_owner_and_account_v1 _ _ _ _ _ _ _ r => resOk r
  | .invoke_signed_copy_two_v1 _ _ _ _ _ _ _ r => resOk r

/-- Every CPI entry of the log answered `Ok` (writes and transfers carry no CPI answer here). -/
def EntryCpiOk {R : Type} : Entry R → Prop
  | .pool c => CallSucceeded c
  | .verifier (.invoke_for_return_data _ _ _ _ ans) => resOk ans
  | .WRITE _ _ _ _ _ => True

def Entry32CpiOk {R : Type} : Entry32 R → Prop
  | .pool c => CallSucceeded c
  | .verifier (.invoke_for_return_data _ _ _ _ ans) => resOk ans
  | .WRITE _ _ _ _ _ => True
  | .TRANSFER_LAMPORTS _ _ _ _ => True

/-! ## G3, atom half -/

/-- **ROW `ZeroAssignAtomRow`, atom half of G3, adopted by the owner, 11 Dec 2026**, for one non-Pool root
`.call ix infos sg b a ok body` and its own tree: in a tree of which every call succeeded
(`AllCallsSucceeded`), every atom of a non-Pool program that leaves an account `k` owned by the Pool although `k`
was not Pool-owned before that atom leaves the data of `k` all zero.

Adopted text (owner, 11 Dec 2026): "If a successful instruction execution (an atom of a non-Pool program, or a
successful CPI to a non-Pool program) leaves account `k` owned by the Pool although `k` was not Pool-owned before
the atom, then the data of `k` after the atom consists of zero bytes." -/
def ZeroAssignAtomRow (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (ok : Bool) (body : Execution21) : Prop :=
  AllCallsSucceeded (.call ix infos sg b a ok body) → ForeignZeroAssignAtom pool ix.program_id body

theorem foreignZeroAssignAtom_of_row {pool : solana_pubkey.Pubkey} {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {sg : List solana_pubkey.Pubkey}
    {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
    (hRow : ZeroAssignAtomRow pool ix infos sg b a ok body) :
    ForeignZeroAssignAtom pool ix.program_id body := hRow hAll

/-- The row is weaker than the premise it replaces. -/
theorem zeroAssignAtomRow_of_foreign {pool : solana_pubkey.Pubkey} {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {sg : List solana_pubkey.Pubkey}
    {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (h : ForeignZeroAssignAtom pool ix.program_id body) :
    ZeroAssignAtomRow pool ix infos sg b a ok body := fun _ => h

/-- Non-vacuity: a non-Pool root whose single atom changes nothing satisfies the row. -/
theorem zeroAssignAtomRow_nonvacuous (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
    (st : PhysicalAccountState) :
    ZeroAssignAtomRow pool ix infos sg st st true (.atom st st) := by
  intro _ _ k hNo hOwn
  exact absurd hOwn hNo

/-! ## G3, CPI half -/

/-- Step condition of the CPI row at one log entry `e` and state `st`. -/
def ZeroAssignCpiStep {R : Type} (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (st : PhysicalAccountState) :
    Entry R → Prop
  | .pool c =>
      (instruction c).program_id ≠ pool → CallSucceeded c →
        ∀ k, (st k).copied_owner ≠ pool → (poolEffect u s st c k).copied_owner = pool →
          ∀ x ∈ (poolEffect u s st c k).copied_data.deref.val, x = 0#u8
  | .verifier (.invoke_for_return_data _ _ ix infos ans) =>
      ix.program_id ≠ pool → resOk ans →
        ∀ k, (st k).copied_owner ≠ pool → (v ix infos st k).copied_owner = pool →
          ∀ x ∈ (v ix infos st k).copied_data.deref.val, x = 0#u8
  | .WRITE _ _ _ _ _ => True

/-- **ROW `ZeroAssignCpiLog`, CPI half of G3, adopted by the owner, 11 Dec 2026**, over the log of the root's own run:
at every entry of the log that is a CPI to a non-Pool program and answered `Ok`, an account that was not
Pool-owned in the state before the entry and is Pool-owned after it holds only zero bytes after it.  The state
before entry `i` is the fold of the earlier entries from the root's entry state.

Adopted text (owner, 11 Dec 2026): "If a successful instruction execution (an atom of a non-Pool program, or a
successful CPI to a non-Pool program) leaves account `k` owned by the Pool although `k` was not Pool-owned before
the atom, then the data of `k` after the atom consists of zero bytes." -/
def ZeroAssignCpiLog {R : Type} (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    PhysicalAccountState → List (Entry R) → Prop
  | _, [] => True
  | st, e :: rest =>
      ZeroAssignCpiStep pool u s v st e ∧ ZeroAssignCpiLog pool u s v w (effect u s v w st e) rest

/-- The same row on `Entry32` logs (the logs of `processTraceAt7S`). -/
def ZeroAssignCpiStep32 {R : Type} (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (st : PhysicalAccountState) :
    Entry32 R → Prop
  | .pool c => ZeroAssignCpiStep pool u s v st (Entry.pool (R := R) c)
  | .verifier c => ZeroAssignCpiStep pool u s v st (Entry.verifier (R := R) c)
  | .WRITE _ _ _ _ _ => True
  | .TRANSFER_LAMPORTS _ _ _ _ => True

def ZeroAssignCpiLog32 {R : Type} (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop
  | _, [] => True
  | st, e :: rest =>
      ZeroAssignCpiStep32 pool u s v st e ∧
        ZeroAssignCpiLog32 pool u s v w lp (effect32 u s v w lp st e) rest

theorem zeroAssignCpiLog32_map_lift {R : Type} (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) (log : List (Entry R)) :
    ∀ st, ZeroAssignCpiLog32 pool u s v w lp st (log.map liftEntry30) ↔ ZeroAssignCpiLog pool u s v w st log := by
  induction log with
  | nil => intro st; exact Iff.rfl
  | cons e rest ih =>
    intro st
    have hstep : effect32 u s v w lp st (liftEntry30 e) = effect u s v w st e := by
      cases e with
      | pool c => rfl
      | verifier c => cases c; rfl
      | WRITE a lo hi b ans => rfl
    have hs : ZeroAssignCpiStep32 pool u s v st (liftEntry30 e) ↔ ZeroAssignCpiStep pool u s v st e := by
      cases e with
      | pool c => exact Iff.rfl
      | verifier c => exact Iff.rfl
      | WRITE a lo hi b ans => exact ⟨fun _ => trivial, fun _ => trivial⟩
    simp only [List.map_cons, ZeroAssignCpiLog32, ZeroAssignCpiLog]
    rw [hstep, hs, ih]

/-- The row is weaker than the premise `ForeignZeroAssignCpi` it replaces (that premise is quantified over all
instructions and all states, the row only over the entries of one log). -/
theorem zeroAssignCpiLog_of_foreign {R : Type} {pool : solana_pubkey.Pubkey} {u : InvocationPostState}
    {s : SignedInvocationPostState} {v : InvocationPostState} (w : WriteDataPostState)
    (h : ForeignZeroAssignCpi pool u s v) :
    ∀ (st : PhysicalAccountState) (log : List (Entry R)), ZeroAssignCpiLog pool u s v w st log := by
  intro st log
  induction log generalizing st with
  | nil => trivial
  | cons e rest ih =>
    refine ⟨?_, ih _⟩
    cases e with
    | pool c =>
      intro hNe _ k hNo hOwn
      cases c with
      | invoke _ _ ix infos _ => exact (h ix st k hNo hNe).1 infos hOwn
      | invoke_signed _ _ ix infos seeds _ => exact (h ix st k hNo hNe).2.1 infos seeds hOwn
      | invoke_copy_v1 _ _ ix infos _ _ => exact (h ix st k hNo hNe).1 infos hOwn
      | invoke_copy_two_v1 _ _ ix infos _ _ _ => exact (h ix st k hNo hNe).1 infos hOwn
      | invoke_signed_copy_v1 _ _ ix infos seeds _ _ => exact (h ix st k hNo hNe).2.1 infos seeds hOwn
      | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ =>
        exact (h ix st k hNo hNe).2.1 infos seeds hOwn
      | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => exact (h ix st k hNo hNe).2.1 infos seeds hOwn
    | verifier c =>
      cases c with
      | invoke_for_return_data _ _ ix infos ans =>
        intro hNe _ k hNo hOwn
        exact (h ix st k hNo hNe).2.2 infos hOwn
    | WRITE _ _ _ _ _ => trivial

/-- Non-vacuity of the CPI row: the identity post-states satisfy it (nothing changes owner), and by
`zeroAssignCpiLog_of_foreign` so does every post-state triple that satisfies the old premise, among them the
satisfier of E2E-SAT (`zeroAssign3`), whose creation post-state really changes an owner to the Pool with zero
data. -/
theorem zeroAssignCpiLog_identity {R : Type} (pool : solana_pubkey.Pubkey)
    (st : PhysicalAccountState) (log : List (Entry R)) :
    ZeroAssignCpiLog pool (fun _ _ st => st) (fun _ _ _ st => st) (fun _ _ st => st) (fun _ _ _ _ st => st) st
      log := by
  have heff : ∀ (st : PhysicalAccountState) (e : Entry R),
      effect (fun _ _ st => st) (fun _ _ _ st => st) (fun _ _ st => st) (fun _ _ _ _ st => st) st e = st := by
    intro st e
    cases e with
    | pool c => cases c <;> rfl
    | verifier c => cases c; rfl
    | WRITE a lo hi b ans => rfl
  induction log generalizing st with
  | nil => trivial
  | cons e rest ih =>
    refine ⟨?_, ?_⟩
    · cases e with
      | pool c =>
        intro _ _ k hNo hOwn
        cases c <;> exact absurd hOwn hNo
      | verifier c =>
        cases c
        intro _ _ k hNo hOwn; exact absurd hOwn hNo
      | WRITE a lo hi b ans => trivial
    · rw [heff]; exact ih st

/-- **Consumer, success-conditioned**: the replacement of `fold_preserves_unwritten_pool_key` with the global
premise `ForeignZeroAssignCpi` replaced by the row on the log of the run and the fact that every logged CPI
answered `Ok`.  This is the content of the old lemma with the row in place of the all-state premise; it is NOT yet
wired into the frozen consumers (`E2ECheckpointRootInvariant`, `E2ELeafProvenanceInvariant`, `E2ELeafTreeCore`,
`E2EPortH2Tree`, `E2EPortH3Bound`, `E2EF16BoundCorollary`), see `F16-PORTH-RESULT.md` section 13. -/
theorem fold_preserves_unwritten_pool_key_ofRow {R : Type}
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (log : List (Entry R)) (k : solana_pubkey.Pubkey)
    (hZ : ZeroAssignCpiLog pool u s v w before log)
    (hOk : ∀ e ∈ log, EntryCpiOk e)
    (hCpiNe : ∀ e ∈ log, match e with
      | .pool c => (instruction c).program_id ≠ pool
      | .verifier (.invoke_for_return_data _ _ ix _ _) => ix.program_id ≠ pool
      | .WRITE a _ _ _ _ => a.key ≠ k) :
    ((before k).copied_owner = pool →
      (fold u s v w before log k).copied_owner = pool ∧
      (fold u s v w before log k).copied_data = (before k).copied_data) ∧
    ((before k).copied_owner ≠ pool →
      (fold u s v w before log k).copied_owner = pool →
      ∀ x ∈ (fold u s v w before log k).copied_data.deref.val, x = 0#u8) := by
  induction log generalizing before with
  | nil =>
    exact ⟨fun h => ⟨h, rfl⟩, fun h1 h2 => False.elim (h1 h2)⟩
  | cons e rest ih =>
    have he := hCpiNe e (List.mem_cons_self ..)
    have hoke := hOk e (List.mem_cons_self ..)
    have hrest : ∀ e' ∈ rest, match e' with
        | .pool c => (instruction c).program_id ≠ pool
        | .verifier (.invoke_for_return_data _ _ ix _ _) => ix.program_id ≠ pool
        | .WRITE a _ _ _ _ => a.key ≠ k :=
      fun e' hm => hCpiNe e' (List.mem_cons_of_mem _ hm)
    have hokRest : ∀ e' ∈ rest, EntryCpiOk e' := fun e' hm => hOk e' (List.mem_cons_of_mem _ hm)
    have hStep :
        ((before k).copied_owner = pool →
          (effect u s v w before e k).copied_owner = pool ∧
          (effect u s v w before e k).copied_data = (before k).copied_data) ∧
        ((before k).copied_owner ≠ pool →
          (effect u s v w before e k).copied_owner = pool →
          ∀ x ∈ (effect u s v w before e k).copied_data.deref.val, x = 0#u8) := by
      cases e with
      | pool c =>
        dsimp only at he
        have hz := hZ.1 he hoke
        cases c with
        | invoke _ _ ix infos _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => hz k hNO hNow⟩
          have h := (ownerRow ix before k hO he).1 infos
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_signed _ _ ix infos seeds _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => hz k hNO hNow⟩
          have h := (ownerRow ix before k hO he).2.1 infos seeds
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_copy_v1 _ _ ix infos _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => hz k hNO hNow⟩
          have h := (ownerRow ix before k hO he).1 infos
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_copy_two_v1 _ _ ix infos _ _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => hz k hNO hNow⟩
          have h := (ownerRow ix before k hO he).1 infos
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_signed_copy_v1 _ _ ix infos seeds _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => hz k hNO hNow⟩
          have h := (ownerRow ix before k hO he).2.1 infos seeds
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => hz k hNO hNow⟩
          have h := (ownerRow ix before k hO he).2.1 infos seeds
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => hz k hNO hNow⟩
          have h := (ownerRow ix before k hO he).2.1 infos seeds
          exact ⟨h.2.1.trans hO, h.1⟩
      | verifier vc =>
        cases vc with
        | invoke_for_return_data _ _ ix infos ans =>
          dsimp only at he
          have hz := hZ.1 he hoke
          refine ⟨fun hO => ?_, fun hNO hNow => hz k hNO hNow⟩
          have h := (ownerRow ix before k hO he).2.2 infos
          exact ⟨h.2.1.trans hO, h.1⟩
      | WRITE a lo hi bytes ans =>
        dsimp only at he
        have hEq := writeFrame a lo hi bytes before k he
        change ((before k).copied_owner = pool →
            (w a lo hi bytes before k).copied_owner = pool ∧
            (w a lo hi bytes before k).copied_data = (before k).copied_data) ∧
          ((before k).copied_owner ≠ pool →
            (w a lo hi bytes before k).copied_owner = pool →
            ∀ x ∈ (w a lo hi bytes before k).copied_data.deref.val, x = 0#u8)
        rw [hEq]
        exact ⟨fun h => ⟨h, rfl⟩, fun h1 h2 => False.elim (h1 h2)⟩
    obtain ⟨ihOwn, ihNew⟩ := ih (effect u s v w before e) hZ.2 hokRest hrest
    refine ⟨fun hO => ?_, fun hNO hNow => ?_⟩
    · obtain ⟨hO1, hD1⟩ := hStep.1 hO
      obtain ⟨hO2, hD2⟩ := ihOwn hO1
      exact ⟨hO2, hD2.trans hD1⟩
    · by_cases hMid : (effect u s v w before e k).copied_owner = pool
      · have hz1 := hStep.2 hNO hMid
        obtain ⟨_, hD2⟩ := ihOwn hMid
        change ∀ x ∈ (fold u s v w (effect u s v w before e) rest k).copied_data.deref.val, x = 0#u8
        rw [hD2]
        exact hz1
      · exact ihNew hMid hNow

/-! ## G5, the System program post-state row -/

/-- Post-state clauses of the System program for one entry, over the instruction `ix = instruction c` of the entry
and the state `st` before it, for a CPI that answered `Ok` and targets the System program `system`.
`post` is the post-state function the entry's record uses (`poolEffect u s st c`).

* `create_account_with_seed(payer, account, base, seed, lamports, space, owner)` on an account that is
  System-owned with empty data: `account` has owner `owner`, data length `space`, all-zero data afterwards.
* `allocate` / `allocate_with_seed` on a System-owned account with empty data: data length `space` (the first
  `space` argument), all-zero data afterwards.
* `assign` / `assign_with_seed`: an account whose owner changes had all-zero data before. -/
def SystemRowClauses (system : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (st post : PhysicalAccountState) : Prop :=
  ix.program_id = system →
  (∀ payer account base (seed : Str) lamports space owner,
    solana_system_interface.instruction.create_account_with_seed payer account base seed lamports space owner
      = .ok ix →
    (st account).copied_owner = system → (st account).copied_data.deref.val = [] →
    (post account).copied_owner = owner ∧
    (post account).copied_data.deref.val.length = space.val ∧
    ∀ x ∈ (post account).copied_data.deref.val, x = 0#u8) ∧
  (∀ payer account lamports space owner,
    solana_system_interface.instruction.create_account payer account lamports space owner = .ok ix →
    (st account).copied_owner = system → (st account).copied_data.deref.val = [] →
    (post account).copied_owner = owner ∧
    (post account).copied_data.deref.val.length = space.val ∧
    ∀ x ∈ (post account).copied_data.deref.val, x = 0#u8) ∧
  (∀ account space,
    solana_system_interface.instruction.allocate account space = .ok ix →
    (st account).copied_owner = system → (st account).copied_data.deref.val = [] →
    (post account).copied_data.deref.val.length = space.val ∧
    ∀ x ∈ (post account).copied_data.deref.val, x = 0#u8) ∧
  (∀ account base (seed : Str) space owner,
    solana_system_interface.instruction.allocate_with_seed account base seed space owner = .ok ix →
    (st account).copied_owner = system → (st account).copied_data.deref.val = [] →
    (post account).copied_data.deref.val.length = space.val ∧
    ∀ x ∈ (post account).copied_data.deref.val, x = 0#u8) ∧
  (∀ account owner,
    solana_system_interface.instruction.assign account owner = .ok ix →
    (st account).copied_owner ≠ owner →
    ∀ x ∈ (st account).copied_data.deref.val, x = 0#u8) ∧
  (∀ account base (seed : Str) owner,
    solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ix →
    (st account).copied_owner ≠ owner →
    ∀ x ∈ (st account).copied_data.deref.val, x = 0#u8)

def SystemCreationStep {R : Type} (system : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (st : PhysicalAccountState) : Entry R → Prop
  | .pool c => CallSucceeded c → SystemRowClauses system (instruction c) st (poolEffect u s st c)
  | .verifier _ => True
  | .WRITE _ _ _ _ _ => True

/-- **ROW `SystemCreationLog`, G5, adopted by the owner, 11 Dec 2026**, over the log of the root's own run: every logged
System program CPI that answered `Ok` satisfies `SystemRowClauses` between the state before the entry (the fold of
the earlier entries from the root's entry state) and the post-state the model assigns to that entry.

Adopted text (owner, 11 Dec 2026): "A successful System program
`create_account_with_seed(payer, account, base, seed, lamports, space, owner)` on an account that is System-owned
with empty data leaves `account` with owner `owner`, data length `space` and all-zero data; `allocate` zero-fills
and `assign` requires zeroed data."  It is stated as a post-state clause of `s` (and `u` for unsigned entries) for
the instructions built by the adopted `SystemBuilders12` rows. -/
def SystemCreationLog {R : Type} (system : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    PhysicalAccountState → List (Entry R) → Prop
  | _, [] => True
  | st, e :: rest =>
      SystemCreationStep system u s st e ∧ SystemCreationLog system u s v w (effect u s v w st e) rest

/-- Non-vacuity (consistency only): the identity post-states satisfy the row on every log whose System CPIs do not
meet a precondition of a clause.  A satisfier that actually performs a creation needs the builder
`create_account_with_seed` to determine its parameters; it is not built here (see `F16-PORTH-RESULT.md`
section 13). -/
theorem systemCreationLog_of_no_system {R : Type} (system : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (st : PhysicalAccountState) (log : List (Entry R))
    (hNo : ∀ e ∈ log, match e with
      | .pool c => (instruction c).program_id ≠ system
      | _ => True) :
    SystemCreationLog system u s v w st log := by
  induction log generalizing st with
  | nil => trivial
  | cons e rest ih =>
    refine ⟨?_, ih _ (fun e' he' => hNo e' (List.mem_cons_of_mem _ he'))⟩
    cases e with
    | pool c =>
      intro _ hEq
      exact absurd hEq (hNo (.pool c) (List.mem_cons_self ..))
    | verifier _ => trivial
    | WRITE _ _ _ _ _ => trivial

end AspisE2E.PortH.G3
end
