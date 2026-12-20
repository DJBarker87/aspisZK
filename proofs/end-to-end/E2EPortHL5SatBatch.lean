import E2EPortHL5SatMeta
/-! One signed interpretation for a batch of System creates. The table is
indexed by the instruction including the target meta. No SDK assumptions are
needed to establish the frame or paid transition on this constructed table. -/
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

abbrev Infos := Slice solana_account_info.AccountInfo
abbrev Seeds := Slice (Slice (Slice U8))

def cost : List Fixture → Nat
  | [] => 0
  | f :: fs => f.funding.val + cost fs

theorem cost_append (a b : List Fixture) : cost (a ++ b) = cost a + cost b := by
  induction a with
  | nil => simp [cost]
  | cons f fs ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

def empty (sys : solana_pubkey.Pubkey) : account_write.AccountCopyV1 := ⟨sys, 0#u64, emptyVecU8⟩

def debit (balance amount : U64) : U64 :=
  U64.ofNatCore (balance.val - amount.val) (by scalar_tac)

theorem debit_val (balance amount : U64) : (debit balance amount).val = balance.val - amount.val :=
  U64.ofNatCore_val_eq _

structure Batch where
  sys : solana_pubkey.Pubkey
  pool : solana_pubkey.Pubkey
  payer : solana_pubkey.Pubkey
  budget : U64
  jobs : List Fixture
  infos : Fixture → Infos
  seeds : Fixture → Seeds
  same : ∀ f ∈ jobs, f.sys = sys ∧ f.pool = pool ∧ f.payer = payer
  distinct : (jobs.map Fixture.key).Nodup
  enough : cost jobs ≤ budget.val

namespace Batch
variable (b : Batch)

def start : PhysicalAccountState :=
  fun k => if k = b.payer then ⟨b.sys, b.budget, emptyVecU8⟩ else empty b.sys

def calls (fs : List Fixture) : List (CallRecord RS) :=
  fs.map (fun f => f.recOA (b.infos f) (b.seeds f))

def entries (fs : List Fixture) : List (Entry RS) := (b.calls fs).map Entry.pool

def lookup (ix : solana_instruction.Instruction) : Option Fixture :=
  b.jobs.find? (fun f => decide (f.ix = ix))

theorem ix_key {f g : Fixture} (h : f.ix = g.ix) : f.key = g.key := by
  have he := congrArg (fun i : solana_instruction.Instruction =>
    (i.accounts.val[1]?).map (fun m => m.pubkey)) h
  simpa [Fixture.ix, alloc.vec.Vec.from_val] using he

theorem found {f : Fixture} (h : f ∈ b.jobs) : b.lookup f.ix = some f := by
  have hfind : ∀ (fs : List Fixture), f ∈ fs →
      ∃ g, fs.find? (fun g => decide (g.ix = f.ix)) = some g := by
    intro fs
    induction fs with
    | nil => simp
    | cons g gs ih =>
      intro hm
      rw [List.find?_cons]
      by_cases he : g.ix = f.ix
      · simp [he]
      · simp only [decide_eq_false he]
        exact ih ((List.mem_cons.mp hm).resolve_left (fun h => he (congrArg Fixture.ix h.symm)))
  obtain ⟨g, hg⟩ := hfind b.jobs h
  have hgg := List.find?_some hg
  have he : g.ix = f.ix := of_decide_eq_true hgg
  have hgf := List.inj_on_of_nodup_map b.distinct (List.mem_of_find?_eq_some hg) h (ix_key he)
  subst g
  exact hg

def ready (f : Fixture) (st : PhysicalAccountState) : Prop :=
  (st f.payer).copied_owner = f.sys ∧ st f.key = empty f.sys ∧
  f.funding.val ≤ (st f.payer).copied_lamports.val

def applyPaid (f : Fixture) (st : PhysicalAccountState) : PhysicalAccountState :=
  fun k =>
    if k = f.key then f.fresh
    else if k = f.payer then
      { st k with copied_lamports := debit (st k).copied_lamports f.funding }
    else st k

def signed : SignedInvocationPostState :=
  fun ix _ _ st =>
    match b.lookup ix with
    | none => st
    | some f => if ready f st then applyPaid f st else st

theorem frame_at (i : solana_instruction.Instruction) (a : Infos) (s : Seeds)
    (st : PhysicalAccountState) (k : solana_pubkey.Pubkey) (hw : ¬ instructionWritable i k) :
    b.signed i a s st k = st k := by
  unfold signed
  cases he : b.lookup i with
  | none => rfl
  | some f =>
    have hh := List.find?_some he
    have hi : f.ix = i := of_decide_eq_true hh
    subst i
    have hk : k ≠ f.key := by intro h; subst k; exact hw f.target_writable
    have hp : k ≠ f.payer := by intro h; subst k; exact hw f.payer_writable
    by_cases hr : ready f st <;> simp [hr, applyPaid, hk, hp]

theorem copy_frame : CopyOwnerAndAccountFrame b.signed :=
  fun i a s _ _ _ _ st _ k hw => b.frame_at i a s st k hw

theorem signed_frame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame b.signed :=
  fun i a s st _ k hw => b.frame_at i a s st k hw

theorem owner : PoolCpiOwnerWriteRow b.pool idInvokePost b.signed idInvokePost := by
  intro i st k hown _
  refine ⟨fun _ => ⟨rfl, rfl, le_refl _⟩, ?_, fun _ => ⟨rfl, rfl, le_refl _⟩⟩
  intro a s
  have h : b.signed i a s st k = st k := by
    unfold signed
    cases he : b.lookup i with
    | none => rfl
    | some f =>
      have hm : f ∈ b.jobs := List.mem_of_find?_eq_some he
      have hne : f.sys ≠ b.pool := by rw [← (b.same f hm).2.1]; exact f.diff
      by_cases hr : ready f st
      · have hk : k ≠ f.key := by
          intro h; subst k; rw [hr.2.1] at hown; exact hne hown
        have hp : k ≠ f.payer := by
          intro h; subst k; exact hne (hr.1.symm.trans hown)
        simp [hr, applyPaid, hk, hp]
      · simp [hr]
  rw [h]; exact ⟨rfl, rfl, le_refl _⟩

def run (st : PhysicalAccountState) (fs : List Fixture) : PhysicalAccountState :=
  fold idInvokePost b.signed idInvokePost concreteWritePost st (b.entries fs)

theorem step {f : Fixture} (hf : f ∈ b.jobs) {st : PhysicalAccountState}
    (hr : ready f st) (fs : List Fixture) :
    b.run st (f :: fs) = b.run (applyPaid f st) fs := by
  change b.run (b.signed f.ix (b.infos f) (b.seeds f) st) fs = _
  simp only [signed, b.found hf, hr, ↓reduceIte]

theorem run_append (st : PhysicalAccountState) (fs gs : List Fixture) :
    b.run st (fs ++ gs) = b.run (b.run st fs) gs := by
  unfold run entries calls
  rw [List.map_append, List.map_append, fold_cat]

end Batch
end AspisE2E.PortH.L5.Sat
