import PathFrame
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding

inductive Family where
  | carry | scalar | path | value | occupancy | append

def familyOf : PoolV1PairCopyRowLinkKindV1 → Family
  | .SpongeCarry _ _ => .carry
  | .OwnerOutput | .NullifierKey | .InputSaltHead | .InputSaltTail => .scalar
  | .PrivatePathCurrent _ | .PrivatePathLeft _ | .PrivatePathRight _ => .path
  | .ValueSource _ | .ConservationInput | .ConservationRecipient |
    .ConservationChange | .ConservationPartial => .value
  | .InputSecondCommitment | .InputSelectedSide | .OutputSecondCommitment |
    .OutputPairFirst | .OutputPairFirstWithdrawal | .OutputPairSecond => .occupancy
  | .AppendCurrentLeft _ | .AppendCurrentRight _ => .append

/-- This property ranges over returns of the concrete registry, not caller wiring. -/
def FamilyPaired (f : Family) (c : I1.Compilation) : Prop :=
  ∀ registry, build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry) →
    ∀ l ∈ registry.val, familyOf l.kind = f → ∀ weight,
      copy_weight l.weight c.public_statement.live_snapshot.next_pair_index c.trace.variant = ok weight →
      weight ≠ aspis_core.field.M31.ZERO → LinkEqual c.trace l

/-- Successful-return domain shared by the six independent cell obligations. -/
def AcceptedProperty (Q : I1.Compilation → Prop) : Prop :=
  ∀ (_platform : I1.PlatformWord64),
  (∀ p w ctx s c,
    compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c) → Q c) ∧
  (∀ p w ctx s c,
    compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c) → Q c)

/-- build_pool_v1_pair_forest_copy_registry_v1 / forest_copy_link / schedule. -/
def RegistryClosure : Prop :=
  ∃ registry, build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry) ∧
    registry.val.length = 136
/-- sponge_pre, sponge_step, rust_writer_chain, write_block: seven 16-limb carries. -/
def CarryClosure : Prop := AcceptedProperty (FamilyPaired .carry)
/-- schunk, owner_d, note_c2r/note_c3r: owner/key/salt (four links). -/
def ScalarClosure : Prop := AcceptedProperty (FamilyPaired .scalar)
/-- path_arrays, children, write_path_block, parts, merged_banks: 72 links.
PathFrameClosure is the first discharged supporting obligation for this path. -/
def PathClosure : Prop := AcceptedProperty (FamilyPaired .path)
/-- write_value_block, note_c2r, write_aux_block: three sources + four bridges. -/
def ValueClosure : Prop := AcceptedProperty (FamilyPaired .value)
/-- in_rec/out_rec, children, write_occupancy_row, entry selected-commitment check. -/
def OccupancyClosure : Prop := AcceptedProperty (FamilyPaired .occupancy)
/-- app_cur_r, app_bit_r, children, copy_weight: 40 complementary gated links. -/
def AppendClosure : Prop := AcceptedProperty (FamilyPaired .append)

/-- Conditional composition, not a discharge of the seven open cell/registry Props. -/
theorem closures_suffice
    (registry : RegistryClosure) (carry : CarryClosure) (scalar : ScalarClosure)
    (path : PathClosure) (value : ValueClosure) (occupancy : OccupancyClosure)
    (append : AppendClosure) : I2Target := by
  intro platform
  have combine (c : I1.Compilation)
      (hc : FamilyPaired .carry c) (hs : FamilyPaired .scalar c)
      (hp : FamilyPaired .path c) (hv : FamilyPaired .value c)
      (ho : FamilyPaired .occupancy c) (ha : FamilyPaired .append c) : RegistryPaired c := by
    obtain ⟨r, hr, hn⟩ := registry
    refine ⟨r, hr, hn, ?_⟩
    intro l hl weight hw hnz
    cases he : familyOf l.kind with
    | carry => exact hc r hr l hl he weight hw hnz
    | scalar => exact hs r hr l hl he weight hw hnz
    | path => exact hp r hr l hl he weight hw hnz
    | value => exact hv r hr l hl he weight hw hnz
    | occupancy => exact ho r hr l hl he weight hw hnz
    | append => exact ha r hr l hl he weight hw hnz
  constructor
  · intro p w ctx s c h
    exact combine c ((carry platform).1 p w ctx s c h) ((scalar platform).1 p w ctx s c h)
      ((path platform).1 p w ctx s c h) ((value platform).1 p w ctx s c h)
      ((occupancy platform).1 p w ctx s c h) ((append platform).1 p w ctx s c h)
  · intro p w ctx s c h
    exact combine c ((carry platform).2 p w ctx s c h) ((scalar platform).2 p w ctx s c h)
      ((path platform).2 p w ctx s c h) ((value platform).2 p w ctx s c h)
      ((occupancy platform).2 p w ctx s c h) ((append platform).2 p w ctx s c h)

#print axioms closures_suffice
end I2
