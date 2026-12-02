import ComposeCheckZeroPadNative

noncomputable section
namespace PTOP.Satisfier
open scoped BigOperators
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ProtocolRecords PTOP.EarlyRows PVSim.Causal
set_option autoImplicit false

variable {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (hpivot : pivot ∉ g.inactive)

include hpivot

/-- The exact support premise, for every parsed or defaulted ready input. -/
theorem padding_support : ∀ (ready : Ready21) i,
    (padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).active i = true →
    canonicalRep22 base words tower
      ((padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).values i) = 0 := by
  intro ready
  exact (ComposeCheckZero.padding23_field_facts pivot g base layout words tower hpivot ready).1

/-- The exact total premise; no concrete 1024-cell sum is reduced. -/
theorem padding_total : ∀ ready : Ready21,
    (∑ i, canonicalRep22 base words tower
      ((padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).values i)) = 0 := by
  intro ready
  exact (ComposeCheckZero.padding23_field_facts pivot g base layout words tower hpivot ready).2

#print axioms padding_support
#print axioms padding_total
end PTOP.Satisfier
end
