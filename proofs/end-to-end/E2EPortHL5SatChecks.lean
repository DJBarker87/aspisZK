import E2EPortHL5SatCreate
/-! Audit of the independent builder evidence needed for a single unseeded create. -/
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

namespace Fixture
variable (f : Fixture)

theorem no_single (k : solana_pubkey.Pubkey)
    (h : ∀ t, instructionWritable f.ix t → t = k) : False :=
  f.apart ((h _ f.payer_writable).trans (h _ f.target_writable).symm)

/-- Per-instruction observations of opaque external functions. Only their
successful results equal to this instruction are relevant. No adoption.
The decoder for create need only recover space and owner. -/
structure BuilderChecks
    (decode : List U8 → Option (U64 × solana_pubkey.Pubkey)) : Prop where
  create : ∀ p k lam n o, solana_system_interface.instruction.create_account p k lam n o = .ok f.ix →
    (f.ix.accounts.val[1]?).map (fun m => m.pubkey) = some k ∧
    decode f.ix.data.val = some (n, o)
  seeded : ∀ p k b seed lam n o,
    solana_system_interface.instruction.create_account_with_seed p k b seed lam n o = .ok f.ix →
    (f.ix.accounts.val[1]?).map (fun m => m.is_signer) = some false
  transfer : ∀ p k lam, solana_system_interface.instruction.transfer p k lam = .ok f.ix →
    (f.ix.accounts.val[1]?).map (fun m => m.is_signer) = some false

theorem preimages_of_checks
    (hu : UnseededWritableRow)
    (hal : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (has : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (hbuild : solana_system_interface.instruction.create_account
      f.payer f.key f.funding f.space f.pool = .ok f.ix)
    {decode : List U8 → Option (U64 × solana_pubkey.Pubkey)} (hc : f.BuilderChecks decode) :
    f.Preimages := by
  have hsign : (f.ix.accounts.val[1]?).map (fun m => m.is_signer) = some true := by
    simp [ix, alloc.vec.Vec.from_val]
  constructor
  · intro p k lam n o h
    have a := hc.create _ _ _ _ _ h
    have b := hc.create _ _ _ _ _ hbuild
    exact ⟨Option.some.inj (a.1.symm.trans b.1), Prod.mk.inj (Option.some.inj (a.2.symm.trans b.2))⟩
  · intro p k b seed lam n o h
    have he := hsign.symm.trans (hc.seeded p k b seed lam n o h)
    contradiction
  · intro k n h
    exact f.no_single k (hu.2.1 _ _ _ h)
  · intro k b seed n o h
    exact f.no_single k (hal k b seed n o _ h)
  · intro k o h
    exact f.no_single k (hu.2.2 _ _ _ h)
  · intro k b seed o h
    exact f.no_single k (has k b seed o _ h)
  · intro p k a h
    have he := hsign.symm.trans (hc.transfer p k a h)
    contradiction

/-- Concrete master size. The two program ids, account keys, rent amount,
and encoded instruction payload remain inputs. -/
def master (sys pool payer key : solana_pubkey.Pubkey) (lam : U64) (bytes : alloc.vec.Vec U8)
    (hd : sys ≠ pool) (hp : payer ≠ key) (hl : 0 < lam.val) : Fixture :=
  ⟨sys, pool, payer, key, lam, 384#u64, bytes, hd, hp, hl, by decide, by scalar_tac⟩

theorem one_step
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (hu : UnseededWritableRow)
    (hal : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (has : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (hbuild : solana_system_interface.instruction.create_account
      f.payer f.key f.funding f.space f.pool = .ok f.ix)
    {decode : List U8 → Option (U64 × solana_pubkey.Pubkey)} (hc : f.BuilderChecks decode)
    (hraw : account_write.invoke_signed_copy_owner_and_account_v1 f.ix infos seeds 0#usize 1#usize =
      .ok (.Ok (f.sys, f.fresh))) :
    let c := f.recOA infos seeds
    let log := [Entry.pool c]
    let st := fold idInvokePost f.post idInvokePost concreteWritePost f.before log
    CreateRec f.sys f.payer f.key f.space f.pool c ∧
    LogRows f.pool f.sys idInvokePost f.post idInvokePost concreteWritePost f.before log ∧
    CopyOwnerAndAccountFrame f.post ∧ AspisContracts.RuntimeCpi.poolInvokeSignedFrame f.post ∧
    PoolCpiOwnerWriteRow f.pool idInvokePost f.post idInvokePost ∧
    (f.before f.key).copied_owner = f.sys ∧ (f.before f.key).copied_data.deref.val = [] ∧
    (st f.key).copied_owner = f.pool ∧ (st f.key).copied_data.deref.val.length = f.space.val ∧
    0 < (st f.key).copied_data.deref.val.length ∧
    0 < (st f.key).copied_lamports.val ∧
    (f.before f.payer).copied_lamports.val + (f.before f.key).copied_lamports.val =
      (st f.payer).copied_lamports.val + (st f.key).copied_lamports.val := by
  obtain ⟨ho, hd, _, hp, hb, hpos, _, _, hm, hbal, _⟩ := f.positive_creation infos seeds
  refine ⟨f.source infos seeds hbuild hraw, f.rows infos seeds (f.preimages_of_checks hu hal has hbuild hc),
    f.frame, f.signed_frame, f.owner, ho, hd, hp, ?_, hpos, hm, hbal⟩
  rw [hb, List.length_replicate]

end Fixture

/-- Two successful unseeded builders at one instruction and the same eligible
target must agree on space and owner if the System row holds. -/
theorem create_unique {sys k p p' o o' : solana_pubkey.Pubkey}
    {lam lam' n n' : U64} {ix : solana_instruction.Instruction}
    {st post : PhysicalAccountState}
    (h : SystemRowClauses sys ix st post) (hi : ix.program_id = sys)
    (h1 : solana_system_interface.instruction.create_account p k lam n o = .ok ix)
    (h2 : solana_system_interface.instruction.create_account p' k lam' n' o' = .ok ix)
    (ho : (st k).copied_owner = sys) (hd : (st k).copied_data.deref.val = []) :
    n = n' ∧ o = o' := by
  have a := (h hi).2.1 p k lam n o h1 ho hd
  have b := (h hi).2.1 p' k lam' n' o' h2 ho hd
  exact ⟨UScalar.eq_of_val_eq (a.2.1.symm.trans b.2.1), a.1.symm.trans b.1⟩

/-- If the target is absent or read-only, no successful copy with a frame
can satisfy a positive-space create at an empty System-owned target. -/
theorem create_requires_writable {sys k p o : solana_pubkey.Pubkey}
    {lam n : U64} {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {seeds : Slice (Slice (Slice U8))}
    {oi ai : Usize} {own cp} {st : PhysicalAccountState} {s : SignedInvocationPostState}
    (h : SystemRowClauses sys ix st (s ix infos seeds st))
    (hf : CopyOwnerAndAccountFrame s)
    (hr : account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai = .ok (.Ok (own, cp)))
    (hi : ix.program_id = sys)
    (hb : solana_system_interface.instruction.create_account p k lam n o = .ok ix)
    (ho : (st k).copied_owner = sys) (hd : (st k).copied_data.deref.val = [])
    (hn : 0 < n.val) : instructionWritable ix k := by
  by_contra hw
  have hl := ((h hi).2.1 p k lam n o hb ho hd).2.1
  rw [hf ix infos seeds oi ai own cp st hr k hw, hd, List.length_nil] at hl
  exact (Nat.ne_of_gt hn) hl.symm

#print axioms Fixture.one_step
#print axioms create_unique
#print axioms create_requires_writable
end AspisE2E.PortH.L5.Sat
