import CompilerRowEntry28
import CompilerRowCompose27
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem records_asset28 input out rec chg snapshot asset wp
    (h : records input out rec chg snapshot asset = ok wp) : wp.2.asset = asset := by
  unfold records at h
  repeat' first
    | (solve | cases Result.ok_injective h; rfl)
    | (simp only [lift,bind_ok,Aeneas.Std.uncurry] at h)
    | (obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h)
    | split at h

theorem copy_records_asset28 input out rec chg snapshot asset records
    (h : CopyRecords.new input out rec chg snapshot asset = ok records) : records.p.asset = asset := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w, p⟩, hp, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact records_asset28 _ _ _ _ _ _ _ hp

theorem variant_inj28 (a b : Bool)
    (h : (if a then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) =
      (if b then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer else pair_trace.PoolV1PairTraceVariantV1.Withdrawal)) :
    a = b := by
  cases a <;> cases b <;> simp_all

/-- Every compiler-side fact the packed-polynomial theorems consume except the digest cells, for ONE successful compile,
with a single tag `tr` and asset word `a`. -/
structure CompilerFacts28 (c : I1.Compilation) (tr : Bool) (a : U32) (fee : U32) : Prop where
  variant : c.trace.variant = (if tr then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer
    else pair_trace.PoolV1PairTraceVariantV1.Withdrawal)
  nz : NodeZeroRows25 c
  sched : SchedBank26 c tr
  path : PathBank26 c
  cons : absM31 (bankWord9 c 0 1014) - absM31 (bankWord9 c 1 1014) - absM31 (bankWord9 c 2 1014) = 0 ∧
    absM31 (bankWord9 c 0 1015) - absM31 (bankWord9 c 1 1015) - absM31 fee = 0
  range : ∀ j, j < 3 → ValueRangeRows22 c j
  occ : I3.OccBank27 c tr
  asset : AssetBank26 c tr a

#print axioms records_asset28
#print axioms copy_records_asset28
#print axioms variant_inj28
end I2
