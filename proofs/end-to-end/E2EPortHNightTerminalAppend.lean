import E2EPortHNightSharedFeedback

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool.Combined32

/-- Returned computations can append to the log but cannot erase its prefix,
regardless of the program result they carry. -/
def TraceAppends {R A : Type} (t : Trace32 R A) : Prop :=
  ∀ initial out a, t initial = .ok (a, out) → ∃ suffix, out = initial ++ suffix

theorem TraceAppends.bind {R A B : Type} {t : Trace32 R A} {k : A → Trace32 R B}
    (ht : TraceAppends t) (hk : ∀ a, TraceAppends (k a)) :
    TraceAppends (StateT.bind t k) := by
  intro initial out b run
  unfold StateT.bind at run
  obtain ⟨⟨a, mid⟩, head, tail⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  obtain ⟨s, rfl⟩ := ht initial mid a head
  obtain ⟨u, rfl⟩ := hk a (initial ++ s) out b tail
  exact ⟨s ++ u, List.append_assoc _ _ _⟩

theorem TraceAppends.plain {R A : Type} (r : Result A) :
    TraceAppends (plain32 (R := R) r) := by
  intro initial out a run
  obtain ⟨_, _, final⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  exact ⟨[], (congrArg Prod.snd (Result.ok_injective final)).symm.trans
    (List.append_nil _).symm⟩

theorem TraceAppends.emit {R A : Type} (r : Result A) (entry : A → Entry32 R) :
    TraceAppends (emit32 r entry) := by
  intro initial out a run
  obtain ⟨value, _, final⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  exact ⟨[entry value], (congrArg Prod.snd (Result.ok_injective final)).symm⟩

theorem TraceAppends.liftTrace {R A : Type}
    (t : AspisRefine.Pool.Combined30.Trace R A) : TraceAppends (liftTrace30 t) := by
  intro initial out a run
  obtain ⟨log, _, eq⟩ := liftTrace30_inv t initial out a run
  exact ⟨log.map liftEntry30, eq⟩

theorem TraceAppends.settle {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (plan : Option pair_forest.TerminalWithdrawalPlanV1) :
    TraceAppends (settleTrace32 inst r accounts master start plan) := by
  unfold settleTrace32 transferLamports32
  split
  all_goals
    repeat' first
    | apply TraceAppends.liftTrace
    | apply TraceAppends.bind <;> try intro a
    | apply TraceAppends.plain
    | apply TraceAppends.emit

theorem TraceAppends.fee {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (plan : pair_forest.TerminalWithdrawalPlanV1) :
    TraceAppends (feeTrace32 inst r accounts master start withdrawal plan) := by
  unfold feeTrace32 transferLamports32
  split
  all_goals
    repeat' first
    | apply TraceAppends.liftTrace
    | apply TraceAppends.bind <;> try intro a
    | apply TraceAppends.plain
    | apply TraceAppends.emit
    | split

#print axioms TraceAppends.settle
#print axioms TraceAppends.fee

end AspisE2E.PortH.Night.Sha
