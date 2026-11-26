import ComposeCheckZeroWitness
import ComposeCheckZeroSatisfiable

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Witness-level supplier for the earlier nonzero pre/nonzero terminal model.
The only new environment choices are explicit in the premise names. -/
theorem witnessValid_offCube_balanced
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (index : Nat) (variant : R0P.Variant)
    (hpivot : pivot ∉ g.inactive) (nodes_injective_added : Function.Injective g.nodes)
    (weight_zero_added : ∀ l x, g.w l x = 0) :
    witnessValid_added pivot g base layout words tower balancedCopyPre index variant offCubeTerminal := by
  refine ⟨nodes_injective_added,?_,?_,?_,?_,?_⟩
  · intro lambda chi _
    exact balancedCopyPre_helper_total index variant lambda chi
  · intro mat alpha
    exact degree_offCubeTerminal 10 alpha g.w weight_zero_added _ _ _ _ _
  · intro mat
    exact offCube_initial _ _ _ _ _ _
  · intro ready
    exact (padding23_field_facts pivot g base layout words tower hpivot ready).1
  · intro ready
    exact (padding23_field_facts pivot g base layout words tower hpivot ready).2

#print axioms witnessValid_offCube_balanced
end PTOP.ComposeCheckZero
end
