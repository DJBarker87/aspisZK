import ValidJoin49am
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
/-- A mathematical link with the exact tuple constructor equations exists
without any vector allocation. This does not assert native registry success. -/
theorem literal_link_exists49 (s : PoolV1PairCopyRowLinkV1) (id : U16) :
    ∃ link : CLink, LinkIs25 s id link ∧
      link.producer.row = s.producer_row ∧ link.consumer.row = s.consumer_row := by
  have bounds := params25_side s
  obtain ⟨p,hp,rp⟩ := registry_tuple_cells_total10 (UScalar.cast .Usize s.producer_row)
    (params25 s).ps (params25 s).pc bounds.1.1 (params25 s).pt
  obtain ⟨c,hc,rc⟩ := registry_tuple_cells_total10 (UScalar.cast .Usize s.consumer_row)
    (params25 s).cs (params25 s).cc bounds.1.2 (params25 s).ct
  exact ⟨⟨id,tagOf25 id,s.kind,wOfKind25 s.kind,p,c⟩,
    ⟨rfl,rfl,rfl,rfl,hp,hc⟩,
    rp.trans (u16_usize_roundtrip10 _),rc.trans (u16_usize_roundtrip10 _)⟩

/-- Pure schedule metadata, separated from all tuple construction. -/
def ScheduledRows49 (s : PoolV1PairCopyRowLinkV1) : Prop :=
  match s.kind with
  | .SpongeCarry f t => carryNumbers12 f.val t.val s.producer_row.val s.consumer_row.val
  | .OwnerOutput => s.producer_row = 11#u16 ∧ s.consumer_row = 28#u16
  | .NullifierKey => s.producer_row = 12#u16 ∧ s.consumer_row = 412#u16
  | .InputSaltHead => s.producer_row = 44#u16 ∧ s.consumer_row = 428#u16
  | .InputSaltTail => s.producer_row = 60#u16 ∧ s.consumer_row = 428#u16
  | .ValueSource f => (f.val,s.producer_row.val,s.consumer_row.val) ∈ [(0,44,1008),(1,460,1010),(2,508,1012)]
  | .ConservationInput => s.producer_row = 1008#u16 ∧ s.consumer_row = 1014#u16
  | .ConservationRecipient => s.producer_row = 1010#u16 ∧ s.consumer_row = 1014#u16
  | .ConservationChange => s.producer_row = 1012#u16 ∧ s.consumer_row = 1015#u16
  | .ConservationPartial => s.producer_row = 1014#u16 ∧ s.consumer_row = 1015#u16
  | .InputSecondCommitment => s.producer_row = 64#u16 ∧ s.consumer_row = 1017#u16
  | .InputSelectedSide => s.producer_row = 913#u16 ∧ s.consumer_row = 1017#u16
  | .OutputSecondCommitment => s.producer_row = 523#u16 ∧ s.consumer_row = 1018#u16
  | .OutputPairFirst => s.producer_row = 475#u16 ∧ s.consumer_row = 540#u16
  | .OutputPairFirstWithdrawal => s.producer_row = 523#u16 ∧ s.consumer_row = 540#u16
  | .OutputPairSecond => s.producer_row = 1018#u16 ∧ s.consumer_row = 528#u16
  | .AppendCurrentLeft n => n.val<20 ∧ s.producer_row.val=16*(33+n.val)+11 ∧ s.consumer_row.val=16*(34+n.val)+12
  | .AppendCurrentRight n => n.val<20 ∧ s.producer_row.val=16*(33+n.val)+11 ∧ s.consumer_row.val=16*(34+n.val)
  | _ => True
instance (s : PoolV1PairCopyRowLinkV1) : Decidable (ScheduledRows49 s) := by
  unfold ScheduledRows49
  split <;> first | (unfold carryNumbers12; infer_instance) | infer_instance

theorem scheduled_rows49 : ∀ s ∈ forestModelRows10, ScheduledRows49 s := by
  decide +kernel

#print axioms literal_link_exists49
#print axioms scheduled_rows49
end I3
