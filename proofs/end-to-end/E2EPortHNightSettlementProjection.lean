import E2EPortHNightVerifierLog
import E2EPortHNightPrepareOccurrence

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32

/-- Every returned stage extends the trace by entries outside the verifier
projection, including when the stage returns a program error. -/
def PreservesVerifierLog {R A : Type} (t : Trace32 R A) : Prop :=
  ∀ initial out a, t initial = .ok (a, out) → NoVerifierAppend initial out

theorem PreservesVerifierLog.bind {R A B : Type} {t : Trace32 R A} {k : A → Trace32 R B}
    (head : PreservesVerifierLog t) (tail : ∀ a, PreservesVerifierLog (k a)) :
    PreservesVerifierLog (StateT.bind t k) := by
  intro initial out b run
  unfold StateT.bind at run
  obtain ⟨⟨a, mid⟩, first, later⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  exact (head initial mid a first).trans (tail a mid out b later)

theorem PreservesVerifierLog.plain {R A : Type} (r : Result A) :
    PreservesVerifierLog (plain32 (R := R) r) := by
  intro initial out a run
  obtain ⟨_, _, last⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  cases Result.ok_injective last
  exact NoVerifierAppend.refl _

private theorem transfer_preserves {R : Type}
    (src dst : solana_account_info.AccountInfo) (amount : U64) :
    PreservesVerifierLog (transferLamports32 (R := R) src dst amount) := by
  intro initial out answer run
  unfold transferLamports32 emit32 at run
  obtain ⟨result, _, last⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  exact ⟨[.TRANSFER_LAMPORTS src dst amount result],
    (congrArg Prod.snd (Result.ok_injective last)).symm, rfl⟩

private theorem collect_preserves {R A S : Type} (f : Result (A × (S × List (CallRecord R)))) :
    PreservesVerifierLog (liftTrace30 (collect f Entry.pool)) := by
  intro initial out result run
  rcases result with ⟨answer, state⟩
  obtain ⟨log, h, eq⟩ := liftTrace30_inv _ _ _ _ run
  obtain ⟨calls, returned, logEq⟩ := collect_inv _ _ [] log answer state h
  rw [logEq, List.nil_append] at eq
  refine ⟨(calls.map Entry.pool).map liftEntry30, eq, ?_⟩
  clear run h returned logEq eq
  induction calls with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem PreservesVerifierLog.settle {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (plan : Option pair_forest.TerminalWithdrawalPlanV1) :
    PreservesVerifierLog (settleTrace32 inst r accounts master start plan) := by
  cases plan with
  | none => apply PreservesVerifierLog.plain
  | some plan =>
    cases plan with
    | Spl p => exact collect_preserves _
    | Native p =>
      unfold settleTrace32
      repeat' first
      | apply transfer_preserves
      | apply PreservesVerifierLog.bind <;> try intro a
      | apply PreservesVerifierLog.plain

theorem PreservesVerifierLog.fee {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (plan : pair_forest.TerminalWithdrawalPlanV1) :
    PreservesVerifierLog (feeTrace32 inst r accounts master start withdrawal plan) := by
  cases plan with
  | Spl p => exact collect_preserves _
  | Native p =>
    unfold feeTrace32
    repeat' first
    | apply transfer_preserves
    | apply PreservesVerifierLog.bind <;> try intro a
    | apply PreservesVerifierLog.plain
    | split

private def OnlyWrites {R A : Type} (t : AspisRefine.Pool.Combined30.Trace R A) : Prop :=
  ∀ initial out a, t initial = .ok (a, out) →
    ∃ entries, out = initial ++ entries ∧ verifierRecords (entries.map liftEntry30) = []

private theorem OnlyWrites.bind {R A B : Type} {t : AspisRefine.Pool.Combined30.Trace R A}
    {k : A → AspisRefine.Pool.Combined30.Trace R B}
    (head : OnlyWrites t) (tail : ∀ a, OnlyWrites (k a)) :
    OnlyWrites (StateT.bind t k) := by
  intro initial out b run
  unfold StateT.bind at run
  obtain ⟨⟨a, mid⟩, first, later⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  obtain ⟨p, rfl, hp⟩ := head _ _ _ first
  obtain ⟨q, rfl, hq⟩ := tail a _ _ _ later
  refine ⟨p ++ q, List.append_assoc _ _ _, ?_⟩
  unfold verifierRecords at hp hq ⊢
  rw [List.map_append, List.filterMap_append, hp, hq]
  rfl

private theorem OnlyWrites.plain {R A : Type} (r : Result A) :
    OnlyWrites (plain (R := R) r) := by
  intro initial out a run
  obtain ⟨_, _, last⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  exact ⟨[], (congrArg Prod.snd (Result.ok_injective last)).symm.trans (List.append_nil _).symm, rfl⟩

private theorem OnlyWrites.write {R : Type} (account : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) :
    OnlyWrites (write (R := R) account start stop bytes) := by
  intro initial out a run
  unfold AspisRefine.Pool.Combined30.write emit at run
  obtain ⟨value, _, last⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  exact ⟨[.WRITE account start stop bytes value],
    (congrArg Prod.snd (Result.ok_injective last)).symm, rfl⟩

private theorem OnlyWrites.root {R : Type} (page : solana_account_info.AccountInfo)
    (w : pair_forest.RootPageWriteV1) : OnlyWrites (rootWrites (R := R) page w) := by
  cases w <;> unfold rootWrites
  all_goals
    repeat' first
    | apply OnlyWrites.write
    | apply OnlyWrites.bind <;> try intro a
    | apply OnlyWrites.plain
    | split

theorem PreservesVerifierLog.writes {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) :
    PreservesVerifierLog (terminalWrites32 (R := R) accounts layout lane verified image created) := by
  have writes : OnlyWrites (terminalWrites (R := R) accounts layout lane verified image created) := by
    unfold terminalWrites
    repeat' first
    | apply OnlyWrites.write
    | apply OnlyWrites.root
    | apply OnlyWrites.bind <;> try intro a
    | apply OnlyWrites.plain
    | split
  intro initial out answer run
  obtain ⟨log, h, eq⟩ := liftTrace30_inv _ _ _ _ run
  obtain ⟨suffix, hlog, clean⟩ := writes [] log answer h
  rw [hlog, List.nil_append] at eq
  exact ⟨suffix.map liftEntry30, eq, clean⟩

theorem prepareTrace32Reads_preservesVerifierLog {R : Type} (digest : Parts → Result DigestBytes)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime : R) (initial out : List (Entry32 R)) (answer : _)
    (run : outcome digest (prepareTrace32Reads inst pool accounts inputs rent runtime initial) =
      .ok (answer, out)) : NoVerifierAppend initial out := by
  rw [prepareTrace32Reads, outcome_bind] at run
  obtain ⟨⟨status, after, calls⟩, first, last⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  rw [outcome_lift] at last
  refine ⟨calls.map Entry32.pool, (congrArg Prod.snd (Result.ok_injective last)).symm, ?_⟩
  clear first last
  induction calls with
  | nil => rfl
  | cons _ _ ih => exact ih

#print axioms PreservesVerifierLog.settle
#print axioms PreservesVerifierLog.fee
#print axioms PreservesVerifierLog.writes
#print axioms prepareTrace32Reads_preservesVerifierLog

end AspisE2E.PortH.Night.Sha
