import ComposeCheckZeroHelperBalanced
import ComposeCheckZeroRaw

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open EarlyRows ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Native callback balance for the explicit typed pre, conditional only on
its ordinary successful return. Pole refusal is retained. -/
theorem balancedCopyPre_native_helper_zero
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (index : Nat) (variant : R0P.Variant) (lambda chi : Q4) (raw : List Q4)
    (success : helper23 pivot g layout (canonicalRep22 base words tower)
      balancedCopyPre index variant lambda chi = .ok raw) :
    raw.length = 1024 ∧ Semantic.sum raw = Semantic.zero := by
  let rep := canonicalRep22 base words tower
  letI : Fintype F := Fintype.ofEquiv Q4 rep
  have hr : raw = List.ofFn (fun k => rep.symm
      (TraceValidityP.helperR balancedCopyPre index variant (rep lambda) (rep chi) (layout.phys k))) := by
    unfold helper23 at success
    split at success
    · exact (Except.ok.inj success).symm
    · cases success
  constructor
  · rw [hr]
    exact List.length_ofFn
  · apply rep.injective
    rw [hr,helper_raw_sum rep (ComposeFinal52P.addLaw52 base words tower),
      balancedCopyPre_helper_total,rep_zero_of_add rep (ComposeFinal52P.addLaw52 base words tower)]

#print axioms balancedCopyPre_native_helper_zero
end PTOP.ComposeCheckZero
end
