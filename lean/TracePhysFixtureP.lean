import TracePhysLayoutP
import TraceLayoutFixtureP
/- Pass 36 pivot port of lean/TracePhysFixture.lean (sha256 4343ee35d19d6196): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! One joint public fixture on 1024 rows, per proof. Physical inactive rows
and public shifts use the accepted copy-selector fixture. Coefficients use
S2. No environment draw, success, rank or emission attachment is asserted. -/
noncomputable section
namespace PTOP.TracePhysFixtureP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open TraceLayoutP TracePhysP TracePhysLayoutP
attribute [local instance] Classical.propDecidable Classical.decEq

/- ADDED premise `hpi : pivot ∈ R0P.copyInactiveRows.image physicalRow` in every theorem below that reads the
fixture's inactive set (the same premise as in TraceLayoutFixtureP: the pivot is itself an inactive row of the
810-row set).  Pivot-free statements (`s2_chart`, `chart_not_physical`, `zero_excluded`) carry no extra premise.
Column family: the pivot here is the balancing pivot of the mask/padding family; the physical dependent row
`depR` of the trace family is a separate cell. -/
/-- Physical inactive data is independent of the coefficient chart. -/
def pub : Public ℚ ℚ Unit 10 64 22 :=
  { TraceLayoutFixtureP.pub pivot with order := coefficientChart }

theorem s2_chart : S2Chart (pub pivot) := coefficient_chart

theorem chart_not_physical : ¬ PhysicalOrder (pub pivot) := physical_order_false (pub pivot) (s2_chart pivot)

theorem all_inactive (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    allInactive pivot (pub pivot) = R0P.copyInactiveRows.image physicalRow :=
  TraceLayoutFixtureP.all_inactive pivot hpi

theorem selected_shape (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) : SelectedShape pivot (pub pivot) :=
  ⟨⟨(TraceLayoutFixtureP.shape pivot hpi).lastInactive⟩,(TraceLayoutFixtureP.shape pivot hpi).shiftedPoint⟩

theorem terminal_shape (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) : TerminalShape pivot (pub pivot) :=
  ⟨selected_shape pivot hpi,(TraceLayoutFixtureP.terminal_shape pivot hpi).inactiveCopy⟩

theorem zero_excluded : pivot ∉ (pub pivot).inactive := TraceLayoutFixtureP.hzero pivot

theorem count_shape (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) : CountShape (pub pivot) :=
  ⟨(TraceLayoutFixtureP.count_shape pivot hpi).inactiveCard⟩

theorem inactive_card (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) : (pub pivot).inactive.card = 809 :=
  (count_shape pivot hpi).inactiveCard

/-- One joint inhabitant at the protocol dimensions. -/
theorem public_satisfier (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    S2Chart (pub pivot) ∧ CountShape (pub pivot) ∧ SelectedShape pivot (pub pivot) ∧
    TerminalShape pivot (pub pivot) ∧ pivot ∉ (pub pivot).inactive ∧
    traceCount pivot (pub pivot) = 3787 ∧ paddingCount pivot (pub pivot) = 809 ∧
    ConcreteSources2.PublicReadSupport (pub pivot) (elig pivot (pub pivot)) (depR pivot (pub pivot)) ReadSel :=
  ⟨s2_chart pivot,count_shape pivot hpi,selected_shape pivot hpi,terminal_shape pivot hpi,zero_excluded pivot,
    (counts pivot (pub pivot) (selected_shape pivot hpi).toPublicShape (zero_excluded pivot) (count_shape pivot hpi)).1,
    (counts pivot (pub pivot) (selected_shape pivot hpi).toPublicShape (zero_excluded pivot) (count_shape pivot hpi)).2,
    publicReadSupport pivot (pub pivot) (selected_shape pivot hpi)⟩

def layout_instance23 (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    TraceLayoutObligation23 pivot (pub pivot) (elig pivot (pub pivot)) (depR pivot (pub pivot)) :=
  layout23 pivot (pub pivot) (selected_shape pivot hpi).toPublicShape (zero_excluded pivot) (count_shape pivot hpi)

/-- Public premises for the onto lane in the two-chart formulation. -/
theorem fixture_public (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    TerminalShape pivot (pub pivot) ∧ pivot ∉ (pub pivot).inactive ∧
    CountShape (pub pivot) ∧ S2Chart (pub pivot) :=
  ⟨terminal_shape pivot hpi,zero_excluded pivot,count_shape pivot hpi,s2_chart pivot⟩

/-- Public argument attachment only; the actual issued client data remains open. -/
def PublicShapesAttachment23 {F E Ch C : Type} [Field F] [Field E]
    (issued : C → Public F E Ch 10 64 22) : Prop :=
  ∀ j, TerminalShape pivot (issued j) ∧ pivot ∉ (issued j).inactive ∧
    CountShape (issued j) ∧ S2Chart (issued j)

theorem fixture_attachment (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    PublicShapesAttachment23 pivot (fun _ : Unit => pub pivot) :=
  fun _ => fixture_public pivot hpi

#print axioms pub
#print axioms s2_chart
#print axioms chart_not_physical
#print axioms all_inactive
#print axioms selected_shape
#print axioms terminal_shape
#print axioms zero_excluded
#print axioms count_shape
#print axioms inactive_card
#print axioms public_satisfier
#print axioms layout_instance23
#print axioms fixture_public
#print axioms PublicShapesAttachment23
#print axioms fixture_attachment
end PTOP.TracePhysFixtureP
