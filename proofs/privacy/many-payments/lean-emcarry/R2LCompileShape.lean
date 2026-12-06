import R2LInterfaces
import SatNativeDomain
import SatNativeWeights
import SatNativeShift
import SatNodes
import TracePhysFixtureP

noncomputable section
namespace PTOP.R2L.Compile
open PTOP.SpecAttempt PTOP.ComposeArithmetic22P PTOP.TraceModelP
open PTOP.EarlyRows PTOP.ComposeFinal53 PTOP.LinkModelPivot
open PTOP.Satisfier
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.decEq Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

def maskPivot : Fin 10 → Bool := physicalRow 0
def wideEmbedding : F →+* E := algebraMap FieldInstance54.QM31 FieldInstance54.WideE

def interpolationNode (n : Nat) : E :=
  wideEmbedding (2*(Native.queryPoint n).1*(Native.queryPoint n).1-1)

def nativeFoldPoint (n : Nat) : E × E :=
  (interpolationNode (4*(n/4)), interpolationNode (4*(n/4)+3))

def inactiveCode : Finset (Fin 10 → Bool) := R0P.copyInactiveRows.image physicalRow

/-- Static layout with arbitrary dynamic operands. No exported challenge,
query, compiled cell or fixture public byte is used here. Attachment of the
dynamic fields to the issued source record remains a separate obligation. -/
def publicTemplate (raw : Public F E (SemanticChallenges22 F) 10 64 22) :
    Public F E (SemanticChallenges22 F) 10 64 22 :=
  { raw with
    order := PTOP.TracePhysP.coefficientChart
    first := fun i => ⟨i.val, by omega⟩
    inactive := inactiveCode.erase maskPivot
    shift := Native.shift
    embedding := wideEmbedding
    node := interpolationNode
    nodes := nodes
    w := Native.weights }

theorem pivot_mem : maskPivot ∈ inactiveCode := PTOP.TraceLayoutFixtureP.zero_image

theorem template_family (raw : Public F E (SemanticChallenges22 F) 10 64 22) :
    FamilyInactiveFacts maskPivot (publicTemplate raw).inactive inactiveCode := by
  constructor
  · exact Finset.notMem_erase _ _
  · exact Finset.insert_erase pivot_mem

theorem template_code_card : inactiveCode.card = 810 := by
  rw [inactiveCode, Finset.card_image_of_injective _ PTOP.TraceReadsP.physical_injective]
  exact PTOP.TraceLayoutFixtureP.inactive_count

theorem template_all_inactive (raw : Public F E (SemanticChallenges22 F) 10 64 22) :
    allInactive maskPivot (publicTemplate raw) = inactiveCode :=
  (template_family raw).insert_pv

theorem template_terminal_shape (raw : Public F E (SemanticChallenges22 F) 10 64 22) :
    PTOP.TraceReadsP.TerminalShape maskPivot (publicTemplate raw) := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [template_all_inactive]
    exact PTOP.TraceLayoutFixtureP.last_image
  · exact Native.shift_boolean
  · intro b hb
    rw [template_all_inactive] at hb
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hb
    have heq : j = b := PTOP.TraceReadsP.physical_injective he
    subst j
    exact (Finset.mem_filter.mp hj).2

theorem template_w26 (raw : Public F E (SemanticChallenges22 F) 10 64 22) :
    ∀ x, (publicTemplate raw).w 26 x = 0 := Native.weights26

theorem template_nodes (raw : Public F E (SemanticChallenges22 F) 10 64 22) :
    Function.Injective (publicTemplate raw).nodes := nodes_injective

theorem template_geometry (raw : Public F E (SemanticChallenges22 F) 10 64 22) :
    PTOP.ComposeFinal52P.GeoPoint52 (publicTemplate raw) base Native.queryPoint :=
  Native.geometry _

theorem template_chart :
    PTOP.ComposeFinal52P.ChartPoint52 Native.domain Native.queryPoint := Native.chart

/-- Every dynamic field of the template is overwritten by the existing issue
map. Thus arbitrary raw operands do not select an exported challenge fixture. -/
theorem issued_template_independent
    (a b : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv PVSim.Causal.Q4 F)
    (extension : _root_.Equiv PVSim.Causal.E5 E)
    (q : Nat → F × F) (f : Nat → E × E) (c : PVSim.Causal.PublicChallenges7) :
    challengeOf22 (publicTemplate a) rep extension q f c =
      challengeOf22 (publicTemplate b) rep extension q f c := rfl

#print axioms issued_template_independent
#print axioms template_family
#print axioms template_code_card
#print axioms template_terminal_shape
#print axioms template_w26
#print axioms template_nodes
#print axioms template_geometry
#print axioms template_chart
end PTOP.R2L.Compile
end
