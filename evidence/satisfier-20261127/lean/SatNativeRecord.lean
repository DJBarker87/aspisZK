import SatIssuedData
import SatNativeDomain
import SatNativeWeights
import SatNodes
import TracePhysFixtureP
import SatNativeShift
import ComposeFinal53

noncomputable section
namespace PTOP.Satisfier.Native
open PTOP.SpecAttempt PTOP.ComposeArithmetic22P PTOP.TraceModelP
open PTOP.EarlyRows PTOP.ComposeFinal53 PTOP.LinkModelPivot
open Payment
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.decEq Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- Mask-only balancing uses the first physical copy-inactive row, row zero. -/
def pivot : Fin 10 → Bool := physicalRow 0

/-- The code's complete copy-inactive schedule in physical Boolean coordinates. -/
def code : Finset (Fin 10 → Bool) := R0P.copyInactiveRows.image physicalRow


def embedding : F →+* E := algebraMap FieldInstance54.QM31 FieldInstance54.WideE

def node (n : Nat) : E :=
  embedding (2*(queryPoint n).1*(queryPoint n).1-1)

/-- The line-fold block coordinates, in the native stored order. -/
def foldPoint (n : Nat) : E × E := (node (4*(n/4)), node (4*(n/4)+3))

/-- All challenge operands are decoded from the retained native fixture export.
Only inactive rows erase the separate mask pivot, as required by the target. -/
def g : Public F E (SemanticChallenges22 F) 10 64 22 where
  order := PTOP.TracePhysP.coefficientChart
  first := fun i => ⟨i.val, by omega⟩
  inactive := code.erase pivot
  alpha := fun i => ([issuedQ15,issuedQ16,issuedQ17,issuedQ18,issuedQ19,
    issuedQ20,issuedQ21,issuedQ22,issuedQ23,issuedQ24] : List F).getD i.val 0
  shift := shift
  zx := fun i => if i = 0 then issuedQ25 else issuedQ27
  zy := fun i => if i = 0 then issuedQ26 else issuedQ28
  embedding := embedding
  gamma := issuedE0
  kappa := issuedE1
  alpha0 := issuedE2
  alpha1 := issuedE3
  node := node
  queries := fun i => issuedQueries.getD i.val 0
  cx := fun i => (queryPoint (issuedQueries.getD i.val 0)).1
  cy := fun i => (queryPoint (issuedQueries.getD i.val 0)).2
  lx := fun i => (foldPoint (issuedQueries.getD i.val 0)).1
  ly := fun i => (foldPoint (issuedQueries.getD i.val 0)).2
  nodes := nodes
  w := weights
  challenge := ⟨issuedQ0,issuedQ1,issuedQ2,
    fun i => ([issuedQ3,issuedQ4,issuedQ5,issuedQ6,issuedQ7,
      issuedQ8,issuedQ9,issuedQ10,issuedQ11,issuedQ12] : List F).getD i.val 0,issuedQ13⟩
  eta := issuedQ14


theorem pivot_mem : pivot ∈ code := PTOP.TraceLayoutFixtureP.zero_image

theorem family : FamilyInactiveFacts pivot g.inactive code := by
  constructor
  · change pivot ∉ code.erase pivot
    exact Finset.notMem_erase _ _
  · change insert pivot (code.erase pivot) = code
    exact Finset.insert_erase pivot_mem

theorem code_card : code.card = 810 := by
  rw [code, Finset.card_image_of_injective _ PTOP.TraceReadsP.physical_injective]
  exact PTOP.TraceLayoutFixtureP.inactive_count

theorem all_inactive : allInactive pivot g = code := family.insert_pv

/-- Exact inactive schedule and native polynomial shifts satisfy the public shape. -/
theorem terminal_shape : PTOP.TraceReadsP.TerminalShape pivot g := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [all_inactive]
    exact PTOP.TraceLayoutFixtureP.last_image
  · exact shift_boolean
  · intro b hb
    rw [all_inactive] at hb
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hb
    have heq : j = b := PTOP.TraceReadsP.physical_injective he
    subst j
    exact (Finset.mem_filter.mp hj).2

theorem native_nodes : Function.Injective g.nodes := nodes_injective

theorem w26 : ∀ x, g.w 26 x = 0 := weights26

theorem native_geometry : PTOP.ComposeFinal52P.GeoPoint52 g base queryPoint := geometry g

theorem native_chart : PTOP.ComposeFinal52P.ChartPoint52 domain queryPoint := chart

#print axioms terminal_shape
#print axioms family
#print axioms code_card
#print axioms native_nodes
#print axioms w26
#print axioms native_geometry
#print axioms native_chart
end PTOP.Satisfier.Native
end
