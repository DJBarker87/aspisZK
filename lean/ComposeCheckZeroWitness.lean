import ComposeCheckZeroPadNative
import ComposeCheckZeroRoundsNative

/-! Witness arithmetic interface. No field mentions a test's computed output.
Original composition premises (including typed pre and validCov) remain external. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- ADDED witness facts. `material_degree_added` and `material_cube_added`
quantify over the columns selected from every material, including parse defaults.
They are explicitly stronger than the original passing-issued-record premises.
Padding support and total concern the input mask, before application to a helper.
The public interpolation nodes are witness-polynomial input data. -/
structure witnessValid_added
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F) : Prop where
  nodes_distinct_added : Function.Injective g.nodes
  helper_balance_added : ∀ lambda chi, helperClear23 pre index variant lambda chi →
    ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0
  material_degree_added : ∀ (mat : Material4) alpha,
    Degree27 10 alpha (oracle23 g (canonicalRep22 base words tower) terminal
      (arithmeticColumns23 pivot g base layout words tower (canonicalRep22 base words tower)
        pre index variant (restrictMaterial21 mat)))
  material_cube_added : ∀ mat : Material4,
    let z := arithmeticColumns23 pivot g base layout words tower (canonicalRep22 base words tower)
      pre index variant (restrictMaterial21 mat)
    row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
      cube 10 (oracle23 g (canonicalRep22 base words tower) terminal z)
  padding_support_added : ∀ (ready : Ready21) i,
    (padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).active i = true →
    canonicalRep22 base words tower
      ((padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).values i) = 0
  padding_total_added : ∀ ready : Ready21,
    (∑ i, canonicalRep22 base words tower
      ((padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).values i)) = 0

/-- Generic transfer from helper inputs to a successful native helper list.
It uses the field sum of helperR, never a native/helper test equality premise. -/
theorem witness_helper_native
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : _root_.Equiv Q4 F)
    (addLaw_added : ∀ a b, rep (Semantic.add a b) = rep a + rep b)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (balance_added : ∀ lambda chi, helperClear23 pre index variant lambda chi →
      ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0)
    (lambda chi : Q4) (raw : List Q4)
    (success : helper23 pivot g layout rep pre index variant lambda chi = .ok raw) :
    raw.length = 1024 ∧ Semantic.sum raw = Semantic.zero := by
  letI : Fintype F := Fintype.ofEquiv Q4 rep
  have clear : helperClear23 pre index variant (rep lambda) (rep chi) := by
    unfold helper23 at success
    split at success
    · assumption
    · cases success
  have hr : raw = List.ofFn (fun k => rep.symm
      (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k))) := by
    unfold helper23 at success
    rw [if_pos clear] at success
    exact (Except.ok.inj success).symm
  constructor
  · rw [hr]; exact List.length_ofFn
  · apply rep.injective
    rw [hr,helper_raw_sum rep addLaw_added,balance_added _ _ clear,rep_zero_of_add rep addLaw_added]

#print axioms witness_helper_native
end PTOP.ComposeCheckZero
end
