import RegistryLegacyNative10
import RegistryNativeLoop10
import CompilerRowCopyParams25
namespace I3
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

/-- The weight the emitted legacy loop attaches to a scheduled link of this kind. -/
def wOfKind25 (k : PoolV1PairCopyRowLinkKindV1) : PoolV1PairCopyWeightV1 :=
  match k with
  | .SpongeCarry f _ => if f = 27#u8 then .PrivateTransferOnly else if f = 28#u8 then .PrivateTransferOnly else .One
  | .ValueSource v => if v = 1#u8 then .PrivateTransferOnly else .One
  | .OutputSecondCommitment => .PrivateTransferOnly
  | .OutputPairFirst => .PrivateTransferOnly
  | .OutputPairFirstWithdrawal => .WithdrawalOnly
  | .AppendCurrentLeft l => .AppendCurrentLeft l
  | .AppendCurrentRight l => .AppendCurrentRight l
  | _ => .One

/-- Row of the producer tuple in the emitted legacy loop: a literal for the constant kinds. -/
def legP25 (r : PoolV1PairCopyRowLinkV1) : Usize :=
  match r.kind with
  | .OwnerOutput => 11#usize
  | .NullifierKey => 12#usize
  | .InputSaltHead => 44#usize
  | .InputSaltTail => 60#usize
  | .ConservationInput => 960#usize
  | .ConservationRecipient => 962#usize
  | .ConservationChange => 964#usize
  | .ConservationPartial => 966#usize
  | .InputSecondCommitment => 64#usize
  | .OutputSecondCommitment => 523#usize
  | .OutputPairFirst => 475#usize
  | .OutputPairFirstWithdrawal => 523#usize
  | .OutputPairSecond => 970#usize
  | _ => UScalar.cast .Usize r.producer_row

def legC25 (r : PoolV1PairCopyRowLinkV1) : Usize :=
  match r.kind with
  | .OwnerOutput => 28#usize
  | .NullifierKey => 412#usize
  | .InputSaltHead => 428#usize
  | .InputSaltTail => 428#usize
  | .ConservationInput => 966#usize
  | .ConservationRecipient => 966#usize
  | .ConservationChange => 967#usize
  | .ConservationPartial => 967#usize
  | .InputSecondCommitment => 969#usize
  | .InputSelectedSide => 969#usize
  | .OutputSecondCommitment => 970#usize
  | .OutputPairFirst => 540#usize
  | .OutputPairFirstWithdrawal => 540#usize
  | .OutputPairSecond => 528#usize
  | _ => UScalar.cast .Usize r.consumer_row

/-- A legacy registry link produced for scheduled row `r`: kind, weight and the two emitted
`tuple_cells` equations with the per-kind parameters. -/
def LegacyLink25 (r : PoolV1PairCopyRowLinkV1) (L : PoolV1PairCopyLinkV1) : Prop :=
  L.kind = r.kind ∧ L.weight = wOfKind25 r.kind ∧
  aspis_statement.pool_v1.pair_trace.tuple_cells (legP25 r) (params25 r).ps (params25 r).pc (params25 r).pt = ok L.producer ∧
  aspis_statement.pool_v1.pair_trace.tuple_cells (legC25 r) (params25 r).cs (params25 r).cc (params25 r).ct = ok L.consumer

theorem tuple_cells_eq_spec25 (row start count : Usize) (hc : count.val ≤ 16) tweak :
    tuple_cells row start count tweak ⦃ t => tuple_cells row start count tweak = ok t ∧
      t.row = UScalar.cast .U16 row ⦄ := by
  obtain ⟨t,ht,hr⟩ := legacy_tuple_cells_total10 row start count hc tweak
  rw [ht]
  exact (spec_ok t).mpr ⟨rfl,hr⟩

theorem aux_tuple_eq_spec25 (row start count : Usize) (hc : count.val ≤ 16) :
    aux_tuple row start count ⦃ t => tuple_cells row start count false = ok t ∧
      t.row = UScalar.cast .U16 row ⦄ := by
  unfold aux_tuple
  exact tuple_cells_eq_spec25 row start count hc false

attribute [local step] tuple_cells_eq_spec25 aux_tuple_eq_spec25

theorem legacy_body25
    (iter next : alloc.vec.into_iter.IntoIter PoolV1PairCopyRowLinkV1)
    (scheduled : PoolV1PairCopyRowLinkV1) (output : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (hnext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some scheduled,next))
    (shape : LegacyRowConsistent10 scheduled) (cap : output.val.length < Usize.max) :
    build_pool_v1_pair_copy_registry_v1_loop.body iter output ⦃ cf =>
      ∃ out link, cf = .cont (next,out) ∧ out.val = output.val ++ [link] ∧
        NativeRowImage10 scheduled link ∧ LegacyLink25 scheduled link ⦄ := by
  unfold build_pool_v1_pair_copy_registry_v1_loop.body
  rw [hnext]
  simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
  cases scheduled with
  | mk kind pr cr =>
    cases kind <;> simp only [LegacyRowConsistent10] at shape
    all_goals
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      try split
    all_goals
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      try split
    all_goals
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      try split
    all_goals
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      try split
    all_goals
      step* <;> simp_all [NativeRowImage10,u16_usize_roundtrip10,cast_u16_word10,u16n9,
        LegacyLink25,params25,wOfKind25,legP25,legC25]

    all_goals
      repeat' constructor
      all_goals apply UScalar.eq_of_val_eq <;> simp

#print axioms legacy_body25
end I3
