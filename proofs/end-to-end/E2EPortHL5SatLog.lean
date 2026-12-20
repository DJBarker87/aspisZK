import E2EPortHL5SatPrefix
/-! Conditional System and CPI rows on every funded prefix, using one common decoder. -/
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

theorem cat_rows {pool sys : solana_pubkey.Pubkey} {u : InvocationPostState}
    {s : SignedInvocationPostState} {v : InvocationPostState} {w : WriteDataPostState}
    {st : PhysicalAccountState} {a z : List (Entry RS)}
    (ha : LogRows pool sys u s v w st a) (hz : LogRows pool sys u s v w (fold u s v w st a) z) :
    LogRows pool sys u s v w st (a ++ z) := by
  refine ⟨(zeroAssignCpiLog_append pool u s v w _ _ _).mpr ⟨ha.zero, hz.zero⟩,
    (systemCreationLog_append sys u s v w _ _ _).mpr ⟨ha.sys, hz.sys⟩,
    (systemClauseLog_append _ sys u s v w _ _ _).mpr ⟨ha.assign, hz.assign⟩,
    (systemClauseLog_append _ sys u s v w _ _ _).mpr ⟨ha.trans, hz.trans⟩,
    (systemClauseLog_append _ sys u s v w _ _ _).mpr ⟨ha.alloc, hz.alloc⟩,
    fun e he => (List.mem_append.mp he).elim (ha.ok e) (hz.ok e),
    fun c hc => (List.mem_append.mp hc).elim (ha.foreign c) (hz.foreign c)⟩

namespace Batch

/-- Evidence at the external-call boundary. It covers the selected instruction
outputs and successful raw copies. The builder checks use one decoder across
all jobs. None of these fields asserts a physical post-state. -/
structure Checks (b : Batch) (decode : List U8 → Option (U64 × solana_pubkey.Pubkey)) : Prop where
  unseeded : UnseededWritableRow
  alloc : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable
  assign : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable
  build : ∀ f ∈ b.jobs, solana_system_interface.instruction.create_account
    f.payer f.key f.funding f.space f.pool = .ok f.ix
  checks : ∀ f ∈ b.jobs, f.BuilderChecks decode
  copy : ∀ f ∈ b.jobs, account_write.invoke_signed_copy_owner_and_account_v1
    f.ix (b.infos f) (b.seeds f) 0#usize 1#usize = .ok (.Ok (f.sys, f.fresh))

variable {b : Batch} {decode : List U8 → Option (U64 × solana_pubkey.Pubkey)}

theorem Checks.payload (h : b.Checks decode) {f g : Fixture} (hf : f ∈ b.jobs) (hg : g ∈ b.jobs)
    (he : f.bytes.val = g.bytes.val) : f.space = g.space ∧ f.pool = g.pool := by
  have ha : decode f.bytes.val = some (f.space, f.pool) :=
    ((h.checks f hf).create _ _ _ _ _ (h.build f hf)).2
  have hb : decode g.bytes.val = some (g.space, g.pool) :=
    ((h.checks g hg).create _ _ _ _ _ (h.build g hg)).2
  rw [he] at ha
  exact Prod.mk.inj (Option.some.inj (ha.symm.trans hb))

theorem Checks.source (h : b.Checks decode) {f : Fixture} (hf : f ∈ b.jobs) :
    CreateRec b.sys b.payer f.key f.space b.pool (f.recOA (b.infos f) (b.seeds f)) := by
  obtain ⟨hs, ho, hp⟩ := b.same f hf
  rw [← hs, ← hp, ← ho]
  exact f.source _ _ (h.build f hf) (h.copy f hf)

theorem paid_system {f : Fixture} (hp : f.Preimages) (st : PhysicalAccountState) :
    SystemRowClauses f.sys f.ix st (applyPaid f st) := by
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k b seed lam n o h; exact (hp.noSeed p k b seed lam n o h).elim
  · intro p k lam n o h _ _
    obtain ⟨rfl, rfl, rfl⟩ := hp.create p k lam n o h
    have he : applyPaid f st f.key = f.fresh := by simp [applyPaid]
    rw [he, Fixture.fresh_bytes]
    exact ⟨rfl, List.length_replicate, fun x hx => (List.mem_replicate.mp hx).2⟩
  · intro k n h; exact (hp.noAlloc k n h).elim
  · intro k b seed n o h; exact (hp.noAllocSeed k b seed n o h).elim
  · intro k o h; exact (hp.noAssign k o h).elim
  · intro k b seed o h; exact (hp.noAssignSeed k b seed o h).elim

theorem Checks.single (h : b.Checks decode) {f : Fixture} (hf : f ∈ b.jobs)
    {st : PhysicalAccountState} (hr : ready f st) :
    LogRows b.pool b.sys idInvokePost b.signed idInvokePost concreteWritePost st
      [Entry.pool (f.recOA (b.infos f) (b.seeds f))] := by
  have hm := f.preimages_of_checks h.unseeded h.alloc h.assign (h.build f hf) (h.checks f hf)
  obtain ⟨hs, ho, _⟩ := b.same f hf
  rw [← hs, ← ho]
  have he : poolEffect idInvokePost b.signed st (f.recOA (b.infos f) (b.seeds f)) = applyPaid f st := by
    change b.signed f.ix (b.infos f) (b.seeds f) st = _
    simp only [signed, b.found hf, hr, ↓reduceIte]
  constructor
  · refine ⟨?_, trivial⟩
    intro _ _ k hne hown
    rw [he] at hown ⊢
    by_cases hk : k = f.key
    · subst k
      simp only [applyPaid, ↓reduceIte, Fixture.fresh_bytes]
      exact fun x hx => (List.mem_replicate.mp hx).2
    · exfalso
      apply hne
      by_cases hp : k = f.payer <;> simpa only [applyPaid, hk, hp, f.apart, ↓reduceIte] using hown
  · refine ⟨?_, trivial⟩
    intro _
    rw [he]
    exact paid_system hm st
  · refine ⟨?_, trivial⟩
    intro _ _ k o hi; exact (hm.noAssign k o hi).elim
  · refine ⟨?_, trivial⟩
    intro _ _ p k a hi; exact (hm.noTransfer p k a hi).elim
  · refine ⟨?_, trivial⟩
    intro _ _ k n hi; exact (hm.noAlloc k n hi).elim
  · intro e he; obtain rfl := List.mem_singleton.mp he; trivial
  · intro c hc
    have he := Entry.pool.inj (List.mem_singleton.mp hc)
    subst c; exact f.diff

theorem Checks.rows (h : b.Checks decode) {st : PhysicalAccountState} {fs : List Fixture}
    (hr : b.Ready st fs) :
    LogRows b.pool b.sys idInvokePost b.signed idInvokePost concreteWritePost st (b.entries fs) := by
  induction fs generalizing st with
  | nil =>
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩ <;> simp [entries, calls]
  | cons f fs ih =>
    have hf := hr.sub f (List.mem_cons_self ..)
    refine cat_rows (a := [Entry.pool (f.recOA (b.infos f) (b.seeds f))]) (z := b.entries fs)
      (h.single hf hr.head) ?_
    change LogRows _ _ _ _ _ _ (b.signed f.ix (b.infos f) (b.seeds f) st) _
    simp only [signed, b.found hf, hr.head, ↓reduceIte]
    exact ih hr.tail

theorem Checks.all_rows (h : b.Checks decode) :
    LogRows b.pool b.sys idInvokePost b.signed idInvokePost concreteWritePost b.start (b.entries b.jobs) :=
  h.rows (b.funded_prefix [] b.jobs rfl).2.1

#print axioms Checks.all_rows
#print axioms Checks.payload
#print axioms Checks.source
end Batch
end AspisE2E.PortH.L5.Sat
