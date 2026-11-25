import ValidJoin46d
noncomputable section
namespace I3
open PTOP.EarlyRows PTOP.TraceModelP
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- Full model helper sensitivity, independent of all compiled trace values. -/
theorem model_helper_index_sensitive46 {F : Type} [Field F]
    (pre : Columns F 10) (lambda chi : F) :
    PTOP.TraceValidityP.helperR pre 0 .privateTransfer lambda chi (physicalRow 539) ≠
      PTOP.TraceValidityP.helperR pre 1 .privateTransfer lambda chi (physicalRow 539) := by
  have active : R0P.CopyActiveRow 539 := by decide
  simp only [PTOP.TraceValidityP.helperR, PTOP.TraceReadGeometryP.row_physical,
    if_pos active]
  exact row539_helper_index_sensitive46 _ lambda chi

/-- No fixed candidate helper can match this row for every independent
model index. This is the omitted-binding readback sub-obligation; it does
not assert a counterexample to the guarded ModelCopyJoin44 proposition. -/
theorem no_index_free_model_helper46 {F : Type} [Field F]
    (pre : Columns F 10) (lambda chi candidate : F) :
    ¬ ∀ index : Nat, PTOP.TraceValidityP.helperR pre index .privateTransfer lambda chi
      (physicalRow 539) = candidate := by
  intro h
  exact model_helper_index_sensitive46 pre lambda chi ((h 0).trans (h 1).symm)

/-- The fixed registry of any compilation is one such candidate. In
particular CompileReturn32 cannot remove the independent-index quantifier
from this readback: the negative statement holds for every compilation.
No public or input binding is assumed or silently added here. -/
theorem no_index_free_registry_readback46 (base : Subfield QM31Exact)
    (compiled : I1.Compilation) (R : Aeneas.Std.alloc.vec.Vec CLink)
    (lambda : ProverAspis.aspis_core.field.QM31) (chi : QM31Exact) :
    ¬ ∀ index : Nat,
      PTOP.TraceValidityP.helperR (preOf39 (canonicalEmbedding42 base) compiled)
        index .privateTransfer (PVQM31.absQM31 lambda) chi (physicalRow 539) =
      regP chi compiled.trace compiled.public_statement.live_snapshot.next_pair_index lambda R.val 136 539 -
      regC chi compiled.trace compiled.public_statement.live_snapshot.next_pair_index lambda R.val 136 539 :=
  no_index_free_model_helper46 _ _ _ _

#print axioms model_helper_index_sensitive46
#print axioms no_index_free_model_helper46
#print axioms no_index_free_registry_readback46
end I3
