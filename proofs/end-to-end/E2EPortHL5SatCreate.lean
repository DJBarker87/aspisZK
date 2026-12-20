import E2EPortHL5Audit
import E2EF16NonVacuityAudit
/-! Local, funded, one-instruction creation witness. We explicitly constrain
the successful SDK outputs on this instruction, independently of post-states.
No SDK or runtime fact is adopted here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable

structure Fixture where
  sys : solana_pubkey.Pubkey
  pool : solana_pubkey.Pubkey
  payer : solana_pubkey.Pubkey
  key : solana_pubkey.Pubkey
  funding : U64
  space : U64
  bytes : alloc.vec.Vec U8
  diff : sys ≠ pool
  apart : payer ≠ key
  funded : 0 < funding.val
  positive : 0 < space.val
  fits : space.val ≤ Usize.max

namespace Fixture

variable (f : Fixture)

/-- A candidate for the SDK's two writable signer metas. Instruction data
is an input and is checked against the builder in the source-linked lemma. -/
def ix : solana_instruction.Instruction :=
  ⟨f.sys, alloc.vec.Vec.from [⟨f.payer, true, true⟩, ⟨f.key, true, true⟩] (by simp; scalar_tac), f.bytes⟩

theorem payer_writable : instructionWritable f.ix f.payer := by
  refine ⟨⟨f.payer, true, true⟩, ?_, rfl, rfl⟩
  change _ ∈ f.ix.accounts.val
  simp [ix, alloc.vec.Vec.from_val]

theorem target_writable : instructionWritable f.ix f.key := by
  refine ⟨⟨f.key, true, true⟩, ?_, rfl, rfl⟩
  change _ ∈ f.ix.accounts.val
  simp [ix, alloc.vec.Vec.from_val]

def before : PhysicalAccountState :=
  fun k => ⟨f.sys, if k = f.payer then f.funding else 0#u64, emptyVecU8⟩

def fresh : account_write.AccountCopyV1 :=
  ⟨f.pool, f.funding, zeroVecU8 f.space.val f.fits⟩

theorem fresh_bytes : f.fresh.copied_data.deref.val = List.replicate f.space.val 0#u8 :=
  zeroVecU8_deref_val _ f.fits

theorem before_empty (k : solana_pubkey.Pubkey) : (f.before k).copied_data.deref.val = [] := by
  change emptyVecU8.deref.val = []
  rw [vec_deref_val]
  simp [emptyVecU8, alloc.vec.Vec.from_val]

/-- One table entry for one exact instruction and pre-state. No claim about
later calls, unrelated executions, or a global Solana implementation. -/
def post : SignedInvocationPostState :=
  fun inst _ _ st k =>
    if inst = f.ix ∧ st = f.before then
      if k = f.key then f.fresh else
      if k = f.payer then ⟨f.sys, 0#u64, emptyVecU8⟩ else st k
    else st k

variable (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))

theorem install : f.post f.ix infos seeds f.before f.key = f.fresh := by
  simp [post]

theorem debit : f.post f.ix infos seeds f.before f.payer = ⟨f.sys, 0#u64, emptyVecU8⟩ := by
  simp [post, f.apart]

theorem balances :
    (f.before f.payer).copied_lamports.val + (f.before f.key).copied_lamports.val =
      (f.post f.ix infos seeds f.before f.payer).copied_lamports.val +
      (f.post f.ix infos seeds f.before f.key).copied_lamports.val ∧
    0 < (f.post f.ix infos seeds f.before f.key).copied_lamports.val ∧
    ∀ k, k ≠ f.key → k ≠ f.payer → f.post f.ix infos seeds f.before k = f.before k := by
  rw [install, debit]
  refine ⟨?_, f.funded, ?_⟩
  · simp [before, f.apart.symm, fresh]
  · intro k hk hp; simp [post, hk, hp]

theorem unchanged (inst : solana_instruction.Instruction) (st : PhysicalAccountState)
    (k : solana_pubkey.Pubkey) (hn : ¬ instructionWritable inst k) :
    f.post inst infos seeds st k = st k := by
  unfold post
  split
  · rename_i h
    obtain ⟨rfl', _⟩ := h
    subst inst
    have h1 : k ≠ f.key := by intro he; subst k; exact hn f.target_writable
    have h2 : k ≠ f.payer := by intro he; subst k; exact hn f.payer_writable
    simp only [h1, h2, ↓reduceIte]
  · rfl

theorem frame : CopyOwnerAndAccountFrame f.post :=
  fun i is ss _ _ _ _ st _ k h => f.unchanged is ss i st k h

theorem signed_frame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame f.post :=
  fun i is ss st _ k h => f.unchanged is ss i st k h

theorem owner : PoolCpiOwnerWriteRow f.pool idInvokePost f.post idInvokePost := by
  intro i st k hown _
  refine ⟨fun _ => ⟨rfl, rfl, le_refl _⟩, ?_, fun _ => ⟨rfl, rfl, le_refl _⟩⟩
  intro is ss
  have hn : st ≠ f.before := by
    intro he; subst st; exact f.diff hown
  have h : f.post i is ss st k = st k := by simp [post, hn]
  rw [h]; exact ⟨rfl, rfl, le_refl _⟩

/-- Disambiguation of SDK results at this single instruction. Only target,
space and owner matter for the unseeded creation row. -/
structure Preimages : Prop where
  create : ∀ p k lam n o, solana_system_interface.instruction.create_account p k lam n o = .ok f.ix →
    k = f.key ∧ n = f.space ∧ o = f.pool
  noSeed : ∀ p k b seed lam n o,
    solana_system_interface.instruction.create_account_with_seed p k b seed lam n o ≠ .ok f.ix
  noAlloc : ∀ k n, solana_system_interface.instruction.allocate k n ≠ .ok f.ix
  noAllocSeed : ∀ k b seed n o, solana_system_interface.instruction.allocate_with_seed k b seed n o ≠ .ok f.ix
  noAssign : ∀ k o, solana_system_interface.instruction.assign k o ≠ .ok f.ix
  noAssignSeed : ∀ k b seed o, solana_system_interface.instruction.assign_with_seed k b seed o ≠ .ok f.ix
  noTransfer : ∀ p k a, solana_system_interface.instruction.transfer p k a ≠ .ok f.ix

theorem system (hp : f.Preimages) :
    SystemRowClauses f.sys f.ix f.before (f.post f.ix infos seeds f.before) := by
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k b seed lam n o h; exact (hp.noSeed p k b seed lam n o h).elim
  · intro p k lam n o h _ _
    obtain ⟨rfl, rfl, rfl⟩ := hp.create p k lam n o h
    rw [install, fresh_bytes]
    exact ⟨rfl, List.length_replicate, fun x hx => (List.mem_replicate.mp hx).2⟩
  · intro k n h; exact (hp.noAlloc k n h).elim
  · intro k b seed n o h; exact (hp.noAllocSeed k b seed n o h).elim
  · intro k o h; exact (hp.noAssign k o h).elim
  · intro k b seed o h; exact (hp.noAssignSeed k b seed o h).elim


/-- A successful copy of the payer owner and created target, at the indices
used by the creation primitive. SDK success is checked separately. -/
def recOA : CallRecord RS :=
  .invoke_signed_copy_owner_and_account_v1 () () f.ix infos seeds 0#usize 1#usize (.Ok (f.sys, f.fresh))

theorem rows (hp : f.Preimages) :
    LogRows f.pool f.sys idInvokePost f.post idInvokePost concreteWritePost f.before
      [Entry.pool (f.recOA infos seeds)] := by
  constructor
  · refine ⟨?_, trivial⟩
    intro _ _ k _ ho
    change (f.post f.ix infos seeds f.before k).copied_owner = f.pool at ho
    change ∀ x ∈ (f.post f.ix infos seeds f.before k).copied_data.deref.val, x = 0#u8
    by_cases hk : k = f.key
    · subst k
      rw [install, fresh_bytes]
      exact fun x hx => (List.mem_replicate.mp hx).2
    · exfalso
      apply f.diff
      by_cases hp : k = f.payer
      · subst k; rw [debit] at ho; exact ho
      · simp [post, hk, hp, before] at ho
        exact ho
  · exact ⟨fun _ => f.system infos seeds hp, trivial⟩
  · refine ⟨?_, trivial⟩
    intro _ _ k o h; exact (hp.noAssign k o h).elim
  · refine ⟨?_, trivial⟩
    intro _ _ p k a h; exact (hp.noTransfer p k a h).elim
  · refine ⟨?_, trivial⟩
    intro _ _ k n h; exact (hp.noAlloc k n h).elim
  · intro e he; obtain rfl := List.mem_singleton.mp he; trivial
  · intro c hc
    have he := Entry.pool.inj (List.mem_singleton.mp hc)
    subst c; exact f.diff

theorem source (hbuild : solana_system_interface.instruction.create_account
      f.payer f.key f.funding f.space f.pool = .ok f.ix)
    (hraw : account_write.invoke_signed_copy_owner_and_account_v1 f.ix infos seeds 0#usize 1#usize =
      .ok (.Ok (f.sys, f.fresh))) :
    CreateRec f.sys f.payer f.key f.space f.pool (f.recOA infos seeds) :=
  ⟨(), (), f.ix, infos, seeds, 0#usize, 1#usize, f.sys, f.fresh, f.funding, rfl, hbuild, rfl, hraw⟩

theorem positive_creation :
    let st := fold idInvokePost f.post idInvokePost concreteWritePost f.before [Entry.pool (f.recOA infos seeds)]
    (f.before f.key).copied_owner = f.sys ∧ (f.before f.key).copied_data.deref.val = [] ∧
    (f.before f.key).copied_lamports = 0#u64 ∧
    (st f.key).copied_owner = f.pool ∧
    (st f.key).copied_data.deref.val = List.replicate f.space.val 0#u8 ∧
    (st f.key).copied_data.deref.val.length > 0 ∧
    (st f.key).copied_lamports = f.funding ∧ (st f.payer).copied_lamports = 0#u64 ∧
    0 < (st f.key).copied_lamports.val ∧
    (f.before f.payer).copied_lamports.val + (f.before f.key).copied_lamports.val =
      (st f.payer).copied_lamports.val + (st f.key).copied_lamports.val ∧
    ∀ k, k ≠ f.key → k ≠ f.payer → st k = f.before k := by
  obtain ⟨bal, pos, frame⟩ := f.balances infos seeds
  refine ⟨rfl, f.before_empty _, by simp [before, f.apart.symm], ?_, ?_, ?_, ?_, ?_, pos, bal, frame⟩
  all_goals
    dsimp only [fold, List.foldl_cons, List.foldl_nil, effect, recOA, poolEffect]
    first | rw [install] | rw [debit]
  · rfl
  · exact f.fresh_bytes
  · rw [fresh_bytes, List.length_replicate]; exact f.positive
  · rfl

#print axioms rows
#print axioms positive_creation
#print axioms source
end Fixture
end AspisE2E.PortH.L5.Sat
