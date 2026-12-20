import E2EPortHM2Append

/-!
# E2EPortHL5Core: the System-program rows needed for `hInitCopy`, and the slot-level state lemma

Section 17 of `F16-PORTH-RESULT.md` named three System clauses that `hInitCopy` needs and that the G5 row does not
state.  The owner adopted them on 11 Dec 2026 (option A).  This module states them as log rows next to
`SystemCreationLog` and proves the slot-level state lemma: if a slot's creation segment has the shape of one of the three builder
paths (`create_account`; `transfer`, `allocate`, `assign`; `allocate`, `assign`) and the account is System-owned with empty data
before the segment, then after the segment, and after any later foreign CPIs, the account is owned by the new owner and has
data length `space`.

Two further hypotheses that the audit of this module found necessary are stated as explicit named hypotheses and are NOT
adopted: `AllocatePreservesOwnerRow` and `CopyVariantFrameRow` (see `F16-PORTH-RESULT.md` section 18).

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1

/-- A per-instruction System clause as a relation between the state before an entry and the post-state the model assigns
to it. -/
abbrev SystemClause :=
  solana_pubkey.Pubkey → solana_instruction.Instruction → PhysicalAccountState → PhysicalAccountState → Prop

def SystemClauseStep {R : Type} (cl : SystemClause) (system : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (st : PhysicalAccountState) : Entry R → Prop
  | .pool c => CallSucceeded c → cl system (instruction c) st (poolEffect u s st c)
  | .verifier _ => True
  | .WRITE _ _ _ _ _ => True

/-- A System clause on every entry of the log of the root's own run (state before entry `i` is the fold of the earlier
entries), conditioned on the entry's success, like `SystemCreationLog`. -/
def SystemClauseLog {R : Type} (cl : SystemClause) (system : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    PhysicalAccountState → List (Entry R) → Prop
  | _, [] => True
  | st, e :: rest =>
      SystemClauseStep cl system u s st e ∧ SystemClauseLog cl system u s v w (effect u s v w st e) rest

theorem systemClauseLog_append {R : Type} (cl : SystemClause) (system : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    ∀ (st : PhysicalAccountState) (a b : List (Entry R)),
      SystemClauseLog cl system u s v w st (a ++ b) ↔
        SystemClauseLog cl system u s v w st a ∧ SystemClauseLog cl system u s v w (fold u s v w st a) b := by
  intro st a
  induction a generalizing st with
  | nil => intro b; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons e rest ih =>
    intro b
    simp only [List.cons_append, SystemClauseLog]
    have hf : fold u s v w st (e :: rest) = fold u s v w (effect u s v w st e) rest := rfl
    rw [hf, ih (effect u s v w st e) b]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Clause of `AssignSetsOwnerRow`. -/
def AssignClause (system : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (st post : PhysicalAccountState) : Prop :=
  ix.program_id = system →
  ∀ account owner, solana_system_interface.instruction.assign account owner = .ok ix →
    (st account).copied_owner = system →
    (post account).copied_owner = owner ∧ (post account).copied_data = (st account).copied_data

/-- Clause of `TransferPreservesRow`. -/
def TransferClause (system : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (st post : PhysicalAccountState) : Prop :=
  ix.program_id = system →
  ∀ from_ to_ amount, solana_system_interface.instruction.transfer from_ to_ amount = .ok ix →
    ∀ k, (post k).copied_owner = (st k).copied_owner ∧ (post k).copied_data = (st k).copied_data

/-- Clause of `AllocatePreservesOwnerRow` (NOT adopted). -/
def AllocateOwnerClause (system : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (st post : PhysicalAccountState) : Prop :=
  ix.program_id = system →
  ∀ account space, solana_system_interface.instruction.allocate account space = .ok ix →
    (st account).copied_owner = system → (post account).copied_owner = system

/-- **ROW `AssignSetsOwnerRow`, ADOPTED (owner, 11 Dec 2026).**  "A successful System `assign(account, owner)` on an account
that is System-owned leaves `account` with owner `owner` and its data unchanged." -/
def AssignSetsOwnerRow {R : Type} (system : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    PhysicalAccountState → List (Entry R) → Prop :=
  SystemClauseLog AssignClause system u s v w

/-- **ROW `TransferPreservesRow`, ADOPTED (owner, 11 Dec 2026).**  "A successful System `transfer` leaves `copied_owner` and
`copied_data` of every key unchanged." -/
def TransferPreservesRow {R : Type} (system : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    PhysicalAccountState → List (Entry R) → Prop :=
  SystemClauseLog TransferClause system u s v w

/-- **ROW `UnseededWritableRow`, ADOPTED (owner, 11 Dec 2026)** (`AspisContracts.SdkInstructionBuilders.unseededWritable6`):
`create_account` writes at most payer and target; `allocate` and `assign` at most the target. -/
abbrev UnseededWritableRow : Prop := AspisContracts.SdkInstructionBuilders.unseededWritable6

/-- **NOT ADOPTED.**  A successful System `allocate` on a System-owned account leaves it System-owned.  Needed because the adopted
`assign` clause has the precondition that the account is System-owned in the state before the `assign`. -/
def AllocatePreservesOwnerRow {R : Type} (system : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    PhysicalAccountState → List (Entry R) → Prop :=
  SystemClauseLog AllocateOwnerClause system u s v w

/-! ## One-entry unfoldings -/

theorem fold_single {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (st : PhysicalAccountState) (c : CallRecord R) :
    fold u s v w st [Entry.pool c] = poolEffect u s st c := rfl

theorem fold_triple {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (st : PhysicalAccountState) (c1 c2 c3 : CallRecord R) :
    fold u s v w st [Entry.pool c1, Entry.pool c2, Entry.pool c3] =
      poolEffect u s (poolEffect u s (poolEffect u s st c1) c2) c3 := rfl

theorem fold_pair {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (st : PhysicalAccountState) (c1 c2 : CallRecord R) :
    fold u s v w st [Entry.pool c1, Entry.pool c2] =
      poolEffect u s (poolEffect u s st c1) c2 := rfl

/-! ## The three builder paths -/

/-- Path (a): one `create_account`. -/
theorem pathA_final {R : Type} {system : solana_pubkey.Pubkey} {u : InvocationPostState}
    {s : SignedInvocationPostState} {v : InvocationPostState} {w : WriteDataPostState}
    {st : PhysicalAccountState} {c : CallRecord R}
    (hSys : SystemCreationLog system u s v w st [Entry.pool c])
    (hOk : CallSucceeded c) (hProg : (instruction c).program_id = system)
    {payer k : solana_pubkey.Pubkey} {lam n : U64} {owner : solana_pubkey.Pubkey}
    (hix : solana_system_interface.instruction.create_account payer k lam n owner = .ok (instruction c))
    (hOwn : (st k).copied_owner = system) (hData : (st k).copied_data.deref.val = []) :
    ((fold u s v w st [Entry.pool c]) k).copied_owner = owner ∧
    ((fold u s v w st [Entry.pool c]) k).copied_data.deref.val.length = n.val := by
  have h := hSys.1 hOk hProg
  obtain ⟨hO, hL, _⟩ := h.2.1 payer k lam n owner hix hOwn hData
  exact ⟨hO, hL⟩

/-- Path (b): `transfer`, `allocate`, `assign`. -/
theorem pathB_final {R : Type} {system : solana_pubkey.Pubkey} {u : InvocationPostState}
    {s : SignedInvocationPostState} {v : InvocationPostState} {w : WriteDataPostState}
    {st : PhysicalAccountState} {c1 c2 c3 : CallRecord R}
    (hSys : SystemCreationLog system u s v w st [Entry.pool c1, Entry.pool c2, Entry.pool c3])
    (hAssign : AssignSetsOwnerRow system u s v w st [Entry.pool c1, Entry.pool c2, Entry.pool c3])
    (hTrans : TransferPreservesRow system u s v w st [Entry.pool c1, Entry.pool c2, Entry.pool c3])
    (hAlloc : AllocatePreservesOwnerRow system u s v w st [Entry.pool c1, Entry.pool c2, Entry.pool c3])
    (hOk1 : CallSucceeded c1) (hOk2 : CallSucceeded c2) (hOk3 : CallSucceeded c3)
    (hP1 : (instruction c1).program_id = system) (hP2 : (instruction c2).program_id = system)
    (hP3 : (instruction c3).program_id = system)
    {from_ k : solana_pubkey.Pubkey} {amount n : U64} {owner : solana_pubkey.Pubkey}
    (hi1 : solana_system_interface.instruction.transfer from_ k amount = .ok (instruction c1))
    (hi2 : solana_system_interface.instruction.allocate k n = .ok (instruction c2))
    (hi3 : solana_system_interface.instruction.assign k owner = .ok (instruction c3))
    (hOwn : (st k).copied_owner = system) (hData : (st k).copied_data.deref.val = []) :
    ((fold u s v w st [Entry.pool c1, Entry.pool c2, Entry.pool c3]) k).copied_owner = owner ∧
    ((fold u s v w st [Entry.pool c1, Entry.pool c2, Entry.pool c3]) k).copied_data.deref.val.length = n.val := by
  rw [fold_triple]
  set st1 := poolEffect u s st c1 with hst1
  set st2 := poolEffect u s st1 c2 with hst2
  have hT := (hTrans.1 hOk1) hP1 from_ k amount hi1 k
  have hOwn1 : (st1 k).copied_owner = system := hT.1.trans hOwn
  have hData1 : (st1 k).copied_data.deref.val = [] := by rw [hT.2]; exact hData
  have hS2 := (hSys.2.1 hOk2) hP2
  obtain ⟨hL2, hZ2⟩ := (hS2.2.2.1 k n hi2 hOwn1 hData1)
  have hA2 := ((hAlloc.2.1 hOk2) hP2 k n hi2 hOwn1)
  have hAs := (hAssign.2.2.1 hOk3) hP3 k owner hi3 hA2
  refine ⟨hAs.1, ?_⟩
  have e : (poolEffect u s st2 c3 k).copied_data = (st2 k).copied_data := hAs.2
  rw [e]
  exact hL2

/-- Path (c): `allocate`, `assign`. -/
theorem pathC_final {R : Type} {system : solana_pubkey.Pubkey} {u : InvocationPostState}
    {s : SignedInvocationPostState} {v : InvocationPostState} {w : WriteDataPostState}
    {st : PhysicalAccountState} {c2 c3 : CallRecord R}
    (hSys : SystemCreationLog system u s v w st [Entry.pool c2, Entry.pool c3])
    (hAssign : AssignSetsOwnerRow system u s v w st [Entry.pool c2, Entry.pool c3])
    (hAlloc : AllocatePreservesOwnerRow system u s v w st [Entry.pool c2, Entry.pool c3])
    (hOk2 : CallSucceeded c2) (hOk3 : CallSucceeded c3)
    (hP2 : (instruction c2).program_id = system) (hP3 : (instruction c3).program_id = system)
    {k : solana_pubkey.Pubkey} {n : U64} {owner : solana_pubkey.Pubkey}
    (hi2 : solana_system_interface.instruction.allocate k n = .ok (instruction c2))
    (hi3 : solana_system_interface.instruction.assign k owner = .ok (instruction c3))
    (hOwn : (st k).copied_owner = system) (hData : (st k).copied_data.deref.val = []) :
    ((fold u s v w st [Entry.pool c2, Entry.pool c3]) k).copied_owner = owner ∧
    ((fold u s v w st [Entry.pool c2, Entry.pool c3]) k).copied_data.deref.val.length = n.val := by
  rw [fold_pair]
  set st2 := poolEffect u s st c2 with hst2
  have hS2 := (hSys.1 hOk2) hP2
  obtain ⟨hL2, hZ2⟩ := (hS2.2.2.1 k n hi2 hOwn hData)
  have hA2 := ((hAlloc.1 hOk2) hP2 k n hi2 hOwn)
  have hAs := (hAssign.2.1 hOk3) hP3 k owner hi3 hA2
  refine ⟨hAs.1, ?_⟩
  have e : (poolEffect u s st2 c3 k).copied_data = (st2 k).copied_data := hAs.2
  rw [e]
  exact hL2

#print axioms pathA_final
#print axioms pathB_final
#print axioms pathC_final

end AspisE2E.PortH.L5
