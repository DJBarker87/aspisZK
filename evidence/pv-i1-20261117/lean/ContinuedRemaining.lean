import EmptyRoots
import CoreReduce
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_tree_profile

/-- Open guard-transport obligation, not an assumption of the accepted prefix. -/
def TransferValueBounds : Prop :=
  ∀ (_platform : PlatformWord64) p w ctx s c,
    compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c) →
    CanonM w.input.pair.value ∧ CanonM w.recipient.value ∧ CanonM w.change.value

def WithdrawalValueBounds : Prop :=
  ∀ (_platform : PlatformWord64) p w ctx s c,
    compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c) →
    CanonM w.input.pair.value ∧ CanonM p.amount ∧ CanonM w.change.value

def RawConversionClosure : Prop :=
  ∀ d out, CanonDigest d → raw d = ok out → CanonArray out

def ColumnsClosure : Prop :=
  ∀ (flat : Array U32 16384#usize) bank,
    CanonArray flat → columns flat = ok bank → BankShape bank

/-- The pending composition statement. No source closure is asserted here. -/
def EntryComposition : Prop :=
  TransferValueBounds → WithdrawalValueBounds → RecordsClosure → FlatClosure →
    ColumnsClosure → I1Target

/-- Named open work, each conjunct is a source obligation, not an axiom. -/
def RemainingI1 : Prop :=
  TreeParentClosure ∧ TransferValueBounds ∧ WithdrawalValueBounds ∧
  RecordsClosure ∧ FlatClosure ∧ RawConversionClosure ∧ ColumnsClosure ∧ EntryComposition
end I1
