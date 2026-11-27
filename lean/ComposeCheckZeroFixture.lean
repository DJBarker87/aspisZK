import ComposeCheckZeroSatisfiable
import ComposeCheckZeroFinal
import ComposeCheckZeroFixtureEnv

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

theorem words_nodes_injective {F : Type} [Field F] (base : Subfield F)
    (words : CanonicalWords18 base) : Function.Injective (fun i : Fin 28 => (i.val : F)) := by
  intro i j he
  have hd : words.decode ⟨i.val,by change i.val < 2147483647; omega⟩ =
      words.decode ⟨j.val,by change j.val < 2147483647; omega⟩ := by
    apply Subtype.ext
    rw [words.value,words.value]
    exact he
  have hv := congrArg Fin.val (words.decode.injective hd)
  exact Fin.ext hv

/-- Same finite fields and public-record fixture as instW, with a nonzero
typed pre and a terminal nonzero on actual length-ten claim arguments.
All validSpend_added fields and both allocation callbacks are supplied. -/
def instW_offCube_self_check_zero (pivot : Fin 10 → Bool)
    (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :=
  ComposeReplayX.compose_finalW_self_check_zero pivot
    (pub pivot) baseF words54 ext54 tower54 balancedCopyPre 0 R0P.Variant.privateTransfer
    offCubeTerminal (fun _ _ => true) (fun _ => true) (fun _ => data) publicInput history domain qp (fun _ => (0,0))
    (fun _ => true) (fun _ => true) (fun _ => true)
    (terminal_shape pivot hpi)
    (insert pivot (pub pivot).inactive) (family pivot) (code_card pivot hpi)
    ([] : PVSim.Prelude.Store) (fun _ _ => 0)
    (Pi := Unit) (fun _ => ())
    public_guard (fun _ => rfl) (balancedCopyPre_typed baseF) (geometry pivot) chart
    (fun c _ C => degree_offCubeTerminal 10 _ _ (fun _ _ => rfl) _ _ _ _ C)
    (by
      apply validSpend_offCube_balanced
      · exact pivot_excluded pivot
      · exact words_nodes_injective baseF words54
      · intro l x; rfl)
    ⟨fun _ _ => rfl,fun _ => rfl⟩ (fun _ => True)

def instW_offCube_last := instW_offCube_self_check_zero TraceModelP.lastRow TraceLayoutFixtureP.last_image

theorem fixture_pre_nonzero : (balancedCopyPre : Columns QM31 10) ≠ 0 :=
  balancedCopyPre_nonzero baseF words54

theorem fixture_terminal_nonzero (U : Fin 3 → Fin 17 → QM31) (ch : SemanticChallenges22 QM31) :
    offCubeTerminal U (List.replicate 10 2) ch ≠ 0 :=
  offCubeTerminal_nonzero U ch baseF words54

#print axioms words_nodes_injective
#print axioms instW_offCube_self_check_zero
#print axioms instW_offCube_last
#print axioms fixture_pre_nonzero
#print axioms fixture_terminal_nonzero
end PTOP.ComposeCheckZero
end
