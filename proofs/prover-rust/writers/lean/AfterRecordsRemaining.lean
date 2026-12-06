import InvReturns
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder

/-- First open writer obligation: copies pre/absorb and round words into the block. -/
def BlockWriterClosure : Prop :=
  ∀ pre ab rounds out,
    CanonArray pre → CanonArray ab → (∀ d ∈ rounds.val, CanonArray d) →
    aspis_r0_block_writer_copies.write_block pre ab rounds = ok out → CanonArray out

def WriterInputsClosure : Prop :=
  ∀ (_platform : PlatformWord64) w p, NativeRecordsCanonical w p →
    (∀ h out, schunk w p h = ok out → CanonArray out) ∧
    (∀ h out, sponge_pre w p h = ok out → CanonArray out) ∧
    (∀ h left right, children w p h = ok (left, right) → CanonArray left ∧ CanonArray right)

def CanonOcc (r : aspis_r0_writer_copies.OccRecord) : Prop :=
  CanonM r.occupied ∧ CanonM r.inverse ∧ CanonArray r.commitment ∧ r.selected.val ≤ 1

def OccupancyClosure : Prop :=
  ∀ (_platform : PlatformWord64) w p, NativeRecordsCanonical w p →
    (∀ r, in_rec w = ok r → CanonOcc r) ∧ (∀ r, out_rec w p = ok r → CanonOcc r)

def AuxWriterClosure : Prop :=
  ∀ values input output out,
    CanonArray values → CanonOcc input → CanonOcc output →
    aspis_r0_writer_copies.write_aux_block values input output = ok out → CanonArray out

def PathArraysClosure : Prop :=
  ∀ (_platform : PlatformWord64) w p cur left right,
    NativeRecordsCanonical w p → path_arrays w p = ok (cur, left, right) →
    (∀ d ∈ cur.val, CanonArray d) ∧ (∀ d ∈ left.val, CanonArray d) ∧
    (∀ d ∈ right.val, CanonArray d)

def PathWriterClosure : Prop :=
  ∀ bits cur left right out,
    (∀ b ∈ bits.val, b.val ≤ 1) → (∀ d ∈ cur.val, CanonArray d) →
    (∀ d ∈ left.val, CanonArray d) → (∀ d ∈ right.val, CanonArray d) →
    aspis_r0_writer_copies.write_path_block bits cur left right = ok out → CanonArray out

def CanonParts (pt : Parts) : Prop :=
  (∀ block ∈ pt.blocks.val, CanonArray block) ∧ CanonArray pt.path ∧ CanonArray pt.aux

def PartsClosure : Prop :=
  ∀ (_platform : PlatformWord64) w p pt,
    NativeRecordsCanonical w p → parts w p = ok pt → CanonParts pt

def CopyCellClosure : Prop :=
  ∀ pt c r out, CanonParts pt → copy_cell pt c r = ok out → CanonM out

def MergedLoopClosure : Prop :=
  ∀ iter pt stable late stable' late', CanonParts pt → CanonArray stable → CanonArray late →
    merged_banks_loop iter pt stable late = ok (stable', late') →
    CanonArray stable' ∧ CanonArray late'

def MergeCopyClosure : Prop :=
  ∀ stable late out, CanonArray stable → CanonArray late →
    aspis_r0_writer_copies.merge_copy stable late = ok out → CanonArray out

/-- Open source obligations only; no theorem assumes this conjunction. -/
def RemainingAfterRecords : Prop :=
  BlockWriterClosure ∧ WriterInputsClosure ∧ OccupancyClosure ∧ AuxWriterClosure ∧
  PathArraysClosure ∧ PathWriterClosure ∧ PartsClosure ∧ CopyCellClosure ∧
  MergedLoopClosure ∧ MergeCopyClosure ∧ FlatClosure ∧ ColumnsClosure ∧ EntryComposition

#print axioms records_closed
#print axioms tree_parent_closure
#print axioms transfer_value_bounds
#print axioms withdrawal_value_bounds
#print axioms tree_cur_return
#print axioms app_cur_return
#print axioms inv_return
end I1
