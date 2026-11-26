import ComposeCheckZeroWitnessFinal
import ComposeCheckZeroWitnessSatisfiable
import ComposeCheckZeroFixture

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open FieldInstance54 FieldInstanceVb FixtureEnv
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The same finite-field public record supplies every witness field, for any
permitted layout. No test equality is a premise of this supplier. -/
theorem witness_fixture_valid (pivot : Fin 10 → Bool)
    (layout : TraceLayoutObligation23 pivot (pub pivot)
      (TraceModelP.elig pivot (pub pivot)) (TraceModelP.depR pivot (pub pivot))) :
    witnessValid_added pivot (pub pivot) baseF layout words54 tower54 balancedCopyPre
      0 R0P.Variant.privateTransfer offCubeTerminal := by
  apply witnessValid_offCube_balanced
  · exact pivot_excluded pivot
  · exact words_nodes_injective baseF words54
  · intro l x; rfl

/-- Same finite fields and public-record fixture as instW, with a nonzero
typed pre and a terminal nonzero on actual length-ten claim arguments.
All validSpend_added fields and both allocation callbacks are supplied. -/
def instW_offCube_self_check_zero_witness (pivot : Fin 10 → Bool)
    (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :=
  ComposeReplayX.compose_finalW_self_check_zero_witness pivot
    (pub pivot) baseF words54 ext54 tower54 balancedCopyPre 0 R0P.Variant.privateTransfer
    offCubeTerminal (fun _ _ => true) (fun _ => true) (fun _ => data) publicInput history domain qp (fun _ => (0,0))
    (fun _ => true) (fun _ => true) (fun _ => true)
    (terminal_shape pivot hpi)
    (insert pivot (pub pivot).inactive) (family pivot) (code_card pivot hpi)
    ([] : PVSim.Prelude.Store) (fun _ _ => 0)
    (Pi := Unit) (fun _ => ())
    public_guard (fun _ => rfl) (balancedCopyPre_typed baseF) (geometry pivot) chart
    (fun c _ C => degree_offCubeTerminal 10 _ _ (fun _ _ => rfl) _ _ _ _ C)
    (validCov_offCubeTerminal _ _ _ _ _ _ _ _ _)
    (by apply witness_fixture_valid)
    ⟨fun _ _ => rfl,fun _ => rfl⟩ (fun _ => True)

def instW_offCube_last_witness :=
  instW_offCube_self_check_zero_witness TraceModelP.lastRow TraceLayoutFixtureP.last_image

theorem witness_fixture_nondegenerate (U : Fin 3 → Fin 17 → QM31) (ch : SemanticChallenges22 QM31) :
    (balancedCopyPre : Columns QM31 10) ≠ 0 ∧ offCubeTerminal U (List.replicate 10 2) ch ≠ 0 :=
  ⟨fixture_pre_nonzero,fixture_terminal_nonzero U ch⟩

#print axioms witness_fixture_valid
#print axioms instW_offCube_self_check_zero_witness
#print axioms instW_offCube_last_witness
#print axioms witness_fixture_nondegenerate
end PTOP.ComposeCheckZero
end
