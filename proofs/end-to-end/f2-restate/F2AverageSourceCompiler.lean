import F2AverageInstallNative

/-! Evaluate the emitted forest compiler on the proposed invocation.
The successful-allocation model uses the existing consumer guards and
wallet laws. Allocation success in a deployment is a separate obligation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Source
open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L PTOP.R2L.Repair
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open ManySpend.Quick ManySpend.Multi F2Night F2Morning Live
open PTOP.Satisfier (walletMu walletNu)
attribute [local irreducible] compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
  compile_pool_v1_pair_forest_withdrawal_merged_c1_v1

inductive Request where
  | transfer (p : PoolV1PrivateTransferPublicV1) (w : PoolV1PairForestPrivateTransferWitnessV1)
  | withdraw (p : PoolV1WithdrawalPublicV1) (w : PoolV1PairForestWithdrawalWitnessV1)

structure Input where
  request : Request
  context : PoolV1PaymentRelationContextV1
  snapshot : PoolV1PairLiveSnapshotV1
  data : Nat → PVSim.Causal.AttemptData
  history : AspisRR.History
  store : PVSim.Prelude.Store
  mode : Update

variable (avail : Nat → Fin 16 → Bool)

def effects (x : Input) : Compile.SourceEffects where
  allocateWeights := fun _ _ => true
  allocateEvaluation := fun _ => true
  data := fun k => {x.data k with available := avail k}
  history := x.history
  earlyGuard := realModelEarlyGuard
  traceGuard := realModelTraceGuard
  guard4 := fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch
  store := x.store
  mu := walletMu
  nu := walletNu

theorem returning {T : Type} {t : Aeneas.Std.Result T} {v : T}
    (h : t.match = .ok v) : t = .ok v := by
  cases t using Aeneas.Std.Result.cases <;> simp only [Result.match.ok,Result.match.vis,
    Result.match.div] at h
  · cases h; rfl
  · contradiction
  · contradiction

def compile (x : Input) : Option Pending :=
  match x.request with
  | .transfer p w =>
    match Aeneas.Std.Result.match (compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w x.context x.snapshot) with
    | .ok (.Ok c) => some ⟨⟨effects avail x,.PrivateTransfer p,c⟩,x.mode⟩
    | _ => none
  | .withdraw p w =>
    match Aeneas.Std.Result.match (compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w x.context x.snapshot) with
    | .ok (.Ok c) => some ⟨⟨effects avail x,.Withdrawal p,c⟩,x.mode⟩
    | _ => none

theorem returned (x : Input) (p : Pending) (h : compile avail x = some p) :
    p.item.effects = effects avail x ∧
    CompileReturnAt p.item.payment x.snapshot p.item.compiled := by
  unfold compile at h
  split at h <;> split at h
  · rename_i w _ _ _ he
    cases Option.some.inj h
    exact ⟨rfl,w,x.context,returning he⟩
  · contradiction
  · rename_i w _ _ _ he
    cases Option.some.inj h
    exact ⟨rfl,w,x.context,returning he⟩
  · contradiction

theorem bound_return (H : List U8 → DeliveryDigest) (x : Input) (p : Pending)
    (h : compile avail x = some p) (r : Native.Receipt) (c : CompiledPayment)
    (he : emit H p r = some c) :
    c.effects = effects avail x ∧ c.compiled.public_statement.live_snapshot = x.snapshot ∧
      I3.CompileReturn32 c.payment c.compiled := by
  obtain ⟨ha,hc⟩ := returned avail x p h
  obtain ⟨hr,hs⟩ := compileReturnAt_snapshot _ _ _ hc
  unfold emit at he
  split at he
  · obtain ⟨hcomp,heff,hret,_⟩ := published _ _ _ he
    exact ⟨heff.trans ha,by rw [hcomp,hs],hret.mpr hr⟩
  · contradiction

#print axioms returning
#print axioms returned
#print axioms bound_return
end AspisE2E.F2Average.Source
