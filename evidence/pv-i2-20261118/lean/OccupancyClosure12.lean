import OccupancyForest12
import OccupancyWords12
import OccupancyStorage12
import OccupancyWeight12
import TweakedEquality12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem occupancy_family12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p
    (storage : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (variant : c.trace.variant = if p.transfer then PoolV1PairTraceVariantV1.PrivateTransfer else PoolV1PairTraceVariantV1.Withdrawal)
    (inputKids : ∃ left, children w p 4#usize = ok (left,w.pair_second)) :
    FamilyPaired .occupancy c := by
  intro registry hr link hl hk weight hw hnz
  have shape := registry_occupancy_shape12 platform registry hr link hl hk
  have words := occupancy_words12 std platform c hcan w p storage inputKids
  cases he : link.kind <;> simp only [he,familyOf,reduceCtorEq] at hk
  all_goals
    simp only [ForestOccupancyShape12,he] at shape
    obtain ⟨hp,hc,ww⟩ := shape
  case InputSecondCommitment =>
    apply tweaked_tuple_equal12 platform c hcan _ _ _ _ link.producer link.consumer
      (by decide) (by decide) (by decide) (by decide) hp hc
    simpa only [show (0#usize).val=0 from rfl, show (1#usize).val=1 from rfl, show (2#usize).val=2 from rfl, show (8#usize).val=8 from rfl, show (10#usize).val=10 from rfl, show (64#usize).val=64 from rfl, show (475#usize).val=475 from rfl, show (523#usize).val=523 from rfl, show (528#usize).val=528 from rfl, show (540#usize).val=540 from rfl, show (913#usize).val=913 from rfl, show (1017#usize).val=1017 from rfl, show (1018#usize).val=1018 from rfl, Nat.zero_add, Nat.add_zero] using words.1
  case InputSelectedSide =>
    apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
      (by decide) (by decide) (by decide) (by decide) (by decide) hp hc
    intro k hk
    have ek : k=0 := by change k<1 at hk; omega
    subst k
    simpa only [show (0#usize).val=0 from rfl, show (1#usize).val=1 from rfl, show (2#usize).val=2 from rfl, show (8#usize).val=8 from rfl, show (10#usize).val=10 from rfl, show (64#usize).val=64 from rfl, show (475#usize).val=475 from rfl, show (523#usize).val=523 from rfl, show (528#usize).val=528 from rfl, show (540#usize).val=540 from rfl, show (913#usize).val=913 from rfl, show (1017#usize).val=1017 from rfl, show (1018#usize).val=1018 from rfl, Nat.zero_add, Nat.add_zero] using words.2.1
  case OutputSecondCommitment =>
    have active := private_weight_active12 p.transfer c.trace.variant link.weight _ weight variant ww hw hnz
    apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
      (by decide) (by decide) (by decide) (by decide) (by decide) hp hc
    simpa only [show (0#usize).val=0 from rfl, show (1#usize).val=1 from rfl, show (2#usize).val=2 from rfl, show (8#usize).val=8 from rfl, show (10#usize).val=10 from rfl, show (64#usize).val=64 from rfl, show (475#usize).val=475 from rfl, show (523#usize).val=523 from rfl, show (528#usize).val=528 from rfl, show (540#usize).val=540 from rfl, show (913#usize).val=913 from rfl, show (1017#usize).val=1017 from rfl, show (1018#usize).val=1018 from rfl, Nat.zero_add, Nat.add_zero] using words.2.2.1 active
  case OutputPairFirst =>
    have active := private_weight_active12 p.transfer c.trace.variant link.weight _ weight variant ww hw hnz
    apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
      (by decide) (by decide) (by decide) (by decide) (by decide) hp hc
    simpa only [show (0#usize).val=0 from rfl, show (1#usize).val=1 from rfl, show (2#usize).val=2 from rfl, show (8#usize).val=8 from rfl, show (10#usize).val=10 from rfl, show (64#usize).val=64 from rfl, show (475#usize).val=475 from rfl, show (523#usize).val=523 from rfl, show (528#usize).val=528 from rfl, show (540#usize).val=540 from rfl, show (913#usize).val=913 from rfl, show (1017#usize).val=1017 from rfl, show (1018#usize).val=1018 from rfl, Nat.zero_add, Nat.add_zero] using words.2.2.2.1 active
  case OutputPairFirstWithdrawal =>
    have active := withdrawal_weight_active12 p.transfer c.trace.variant link.weight _ weight variant ww hw hnz
    apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
      (by decide) (by decide) (by decide) (by decide) (by decide) hp hc
    simpa only [show (0#usize).val=0 from rfl, show (1#usize).val=1 from rfl, show (2#usize).val=2 from rfl, show (8#usize).val=8 from rfl, show (10#usize).val=10 from rfl, show (64#usize).val=64 from rfl, show (475#usize).val=475 from rfl, show (523#usize).val=523 from rfl, show (528#usize).val=528 from rfl, show (540#usize).val=540 from rfl, show (913#usize).val=913 from rfl, show (1017#usize).val=1017 from rfl, show (1018#usize).val=1018 from rfl, Nat.zero_add, Nat.add_zero] using words.2.2.2.2.1 active
  case OutputPairSecond =>
    have reads := words.2.2.2.2.2
    obtain ⟨out,cons,prod⟩ := tweaked_tuple_equal12 platform c hcan _ _ _ _ link.consumer link.producer
      (by decide) (by decide) (by decide) (by decide) hc hp
      (by simpa only [show (0#usize).val=0 from rfl, show (1#usize).val=1 from rfl, show (2#usize).val=2 from rfl, show (8#usize).val=8 from rfl, show (10#usize).val=10 from rfl, show (64#usize).val=64 from rfl, show (475#usize).val=475 from rfl, show (523#usize).val=523 from rfl, show (528#usize).val=528 from rfl, show (540#usize).val=540 from rfl, show (913#usize).val=913 from rfl, show (1017#usize).val=1017 from rfl, show (1018#usize).val=1018 from rfl, Nat.zero_add, Nat.add_zero] using reads)
    exact ⟨out,prod,cons⟩

theorem occupancyClosure12 (std : StdRangeInclusiveContains) (mapRow : StdArrayMapIdentityM31) : OccupancyClosure := by
  intro platform
  constructor
  · intro pub witness ctx snapshot c h
    obtain ⟨w,p,hs,hv,kids⟩ := transfer_occupancy_storage12 mapRow platform pub witness ctx snapshot c h
    exact occupancy_family12 std platform c ((I1.i1_target platform).1 pub witness ctx snapshot c h) w p hs hv kids
  · intro pub witness ctx snapshot c h
    obtain ⟨w,p,hs,hv,kids⟩ := withdrawal_occupancy_storage12 mapRow platform pub witness ctx snapshot c h
    exact occupancy_family12 std platform c ((I1.i1_target platform).2 pub witness ctx snapshot c h) w p hs hv kids

#print axioms occupancy_family12
#print axioms occupancyClosure12
end I2
