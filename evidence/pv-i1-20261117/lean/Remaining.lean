import Entries
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_tree_profile

def CanonArray {n : Usize} (a : Array U32 n) : Prop := ∀ x ∈ a.val, CanonM x

def NativeRecordsCanonical (w : RW) (p : RP) : Prop :=
  CanonM w.input_value ∧ CanonM w.output_value ∧ CanonM w.change_value ∧
  CanonArray w.sk ∧ CanonArray w.salt ∧
  (∀ b ∈ w.bits.val, b.val ≤ 1) ∧
  (∀ d ∈ w.sibs.val, CanonArray d) ∧
  CanonArray w.pair_first ∧ CanonM w.pair_occupied ∧ CanonArray w.pair_second ∧
  CanonM w.pair_inverse ∧ CanonArray w.recipient_owner ∧ CanonArray w.recipient_salt ∧
  CanonArray w.change_owner ∧ CanonArray w.change_salt ∧ CanonM p.asset ∧
  (∀ d ∈ p.frontier.val, CanonArray d) ∧ (∀ d ∈ p.empty.val, CanonArray d)

/-- Unproved source obligations, not hypotheses of any theorem in this package.
The value bounds must come from returning-entry guards, not from the digest scan. -/
def RecordsClosure : Prop :=
  ∀ (_platform : PlatformWord64) input rec chg snapshot asset out w p,
    ScanBounds input rec chg snapshot asset →
    CanonM input.pair.value → CanonM out → CanonM chg.value →
    records input out rec chg snapshot asset = ok (w, p) →
    NativeRecordsCanonical w p

def FlatClosure : Prop :=
  ∀ (_platform : PlatformWord64) w p valid stable late merged,
    NativeRecordsCanonical w p →
    merged_banks w p = ok (valid, stable, late, merged) →
    CanonArray stable ∧ CanonArray late ∧ CanonArray merged

#print axioms RecordsClosure
#print axioms FlatClosure
end I1

