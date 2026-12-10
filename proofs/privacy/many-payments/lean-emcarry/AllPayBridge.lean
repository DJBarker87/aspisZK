import PinnedInstanceInterface
import V1OriginalHypotheses
import R2LInterfaces

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace ManySpend.OnePayment.AllPayModel
open PTOP.R2L
open V1Close ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable (m : ModelData F E)
def protocol : PublicProtocol m.pivot F E where
  g := m.g
  base := m.base
  words := m.words
  ext := m.ext
  tower := m.tower
  index := m.index
  variant := m.variant
  terminal := m.terminal
  domain := m.domain
  queryPoint := m.queryPoint
  foldPoint := m.foldPoint
  earlyGuard := m.earlyGuard
  traceGuard := m.traceGuard
  guard4 := m.guard4
  terminalShape := m.terminalShape
  Code := m.Code
  hfacts := m.hfacts
  hcode := m.hcode

def witness : ManySpend.Witness F := ⟨m.pre, m.index, m.variant, m.data⟩
def wallet : WalletStore := ⟨m.store, m.history⟩
def ready : AspisRR.Public → Nat → Fin 16 → Bool := fun _ t => (m.data t).available

def record : AspisData m.pivot F E where
  g := m.g
  base := m.base
  words := m.words
  ext := m.ext
  tower := m.tower
  pre := m.pre
  index := m.index
  variant := m.variant
  terminal := m.terminal
  allocateWeights := m.allocateWeights
  allocateEvaluation := m.allocateEvaluation
  data := m.data
  publicInput := m.publicInput
  history := m.history
  domain := m.domain
  queryPoint := m.queryPoint
  foldPoint := m.foldPoint
  earlyGuard := m.earlyGuard
  traceGuard := m.traceGuard
  guard4 := m.guard4
  terminalShape := m.terminalShape
  Code := m.Code
  hfacts := m.hfacts
  hcode := m.hcode
  store := m.store
  s := m.s

/-- Only the call-input equality needs transport; all other fields are projections. -/
theorem record_binding (hi : m.instance_added) :
    candidateData (protocol m) m.allocateWeights m.allocateEvaluation (witness m)
      m.publicInput (wallet m) = record m := by
  unfold candidateData record protocol witness wallet ManySpend.input
  rw [hi]
  rfl

/-- Literal original predicates, without a concrete compiler reduction. -/
theorem original_of_model
    (h0 : m.instance_added)
    (h1 : m.guard)
    (h2 : m.w26)
    (h3 : m.hpre)
    (h4 : m.geometry)
    (h5 : m.chart)
    (h6 : m.degree)
    (h7 : m.valid)
    (h8 : m.nodes_distinct_added)
    (h9 : m.helper_balance_added)
    (h10 : m.material_degree_added)
    (h11 : m.material_cube_clear_added)
    (h12 : m.padding_support_added)
    (h13 : m.padding_total_added)
    (h14 : m.weights_total)
    (h15 : m.evaluation_total)
    : OriginalHypotheses (candidateData (protocol m) m.allocateWeights m.allocateEvaluation
        (witness m) m.publicInput (wallet m)) := by
  rw [record_binding m h0]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- Polymorphic repackaging of the 6 unconditional witness facts into `witnessValidTotal_added`
without unfolding any concrete `ModelData` constructor. -/
theorem witnessTotal_of_model
    (h8 : m.nodes_distinct_added)
    (h9 : ∀ lambda chi, ∑ r, PTOP.TraceValidityP.helperR m.pre m.index m.variant lambda chi r = 0)
    (h10 : m.material_degree_added)
    (h11 : ∀ mat : PVSim.Causal.Material4,
      let z := PTOP.ComposeArithmetic23P.arithmeticColumns23 m.pivot m.g m.base
        (PTOP.ComposeArithmetic25P.layout25 m.pivot m.g m.terminalShape.toSelectedShape.toPublicShape
          m.hfacts.pv_notin (PTOP.ComposeFinal53.countShape_of_family m.pivot m.g m.hfacts m.hcode))
        m.words m.tower (PTOP.ComposeArithmetic22P.canonicalRep22 m.base m.words m.tower)
        m.pre m.index m.variant (PVSim.Causal.restrictMaterial21 mat)
      PTOP.EarlyRows.row14 m.g.w (PTOP.LateRowsPivot.extraCoefficients m.g.order m.g.first) z.1 =
        PTOP.EarlyRows.cube 10
          (PTOP.ComposeArithmetic23P.oracle23 m.g
            (PTOP.ComposeArithmetic22P.canonicalRep22 m.base m.words m.tower) m.terminal z))
    (h12 : m.padding_support_added)
    (h13 : m.padding_total_added) :
    PTOP.ComposeCheckZero.witnessValidTotal_added m.pivot (protocol m).g (protocol m).base
      (protocolLayout (protocol m)) (protocol m).words (protocol m).tower
      (witness m).pre (witness m).index (witness m).variant (protocol m).terminal :=
  ⟨h8, h9, h10, h11, h12, h13⟩

end ManySpend.OnePayment.AllPayModel
end
#print axioms ManySpend.OnePayment.AllPayModel.record_binding
#print axioms ManySpend.OnePayment.AllPayModel.original_of_model
#print axioms ManySpend.OnePayment.AllPayModel.witnessTotal_of_model
