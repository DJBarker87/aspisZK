import TracePhysLayout
import TraceLayoutFixture

/-! One joint public fixture on 1024 rows, per proof. Physical inactive rows
and public shifts use the accepted copy-selector fixture. Coefficients use
S2. No environment draw, success, rank or emission attachment is asserted. -/
noncomputable section
namespace PTOP.TracePhysFixture
open ProtocolRecords EarlyRows LateRows SpecAttempt TypedSpec LinkModel TraceModel TraceReads
open TraceLayout TracePhys TracePhysLayout
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Physical inactive data is independent of the coefficient chart. -/
def pub : Public ℚ ℚ Unit 10 64 22 :=
  { TraceLayoutFixture.pub with order := coefficientChart }

theorem s2_chart : S2Chart pub := coefficient_chart

theorem chart_not_physical : ¬ PhysicalOrder pub := physical_order_false pub s2_chart

theorem all_inactive : allInactive pub = R0P.copyInactiveRows.image physicalRow :=
  TraceLayoutFixture.all_inactive

theorem selected_shape : SelectedShape pub :=
  ⟨⟨TraceLayoutFixture.shape.lastInactive⟩,TraceLayoutFixture.shape.shiftedPoint⟩

theorem terminal_shape : TerminalShape pub :=
  ⟨selected_shape,TraceLayoutFixture.terminal_shape.inactiveCopy⟩

theorem zero_excluded : zeroRow ∉ pub.inactive := TraceLayoutFixture.hzero

theorem count_shape : CountShape pub := ⟨TraceLayoutFixture.count_shape.inactiveCard⟩

theorem inactive_card : pub.inactive.card = 809 := count_shape.inactiveCard

/-- One joint inhabitant at the protocol dimensions. -/
theorem public_satisfier : S2Chart pub ∧ CountShape pub ∧ SelectedShape pub ∧
    TerminalShape pub ∧ zeroRow ∉ pub.inactive ∧
    traceCount pub = 3787 ∧ paddingCount pub = 809 ∧
    ConcreteSources2.PublicReadSupport pub (elig pub) (depR pub) ReadSel :=
  ⟨s2_chart,count_shape,selected_shape,terminal_shape,zero_excluded,
    (counts pub selected_shape.toPublicShape zero_excluded count_shape).1,
    (counts pub selected_shape.toPublicShape zero_excluded count_shape).2,
    publicReadSupport pub selected_shape⟩

def layout_instance23 : TraceLayoutObligation23 pub (elig pub) (depR pub) :=
  layout23 pub selected_shape.toPublicShape zero_excluded count_shape

/-- Public premises for the onto lane in the two-chart formulation. -/
theorem fixture_public : TerminalShape pub ∧ zeroRow ∉ pub.inactive ∧
    CountShape pub ∧ S2Chart pub :=
  ⟨terminal_shape,zero_excluded,count_shape,s2_chart⟩

/-- Public argument attachment only; the actual issued client data remains open. -/
def PublicShapesAttachment23 {F E Ch C : Type} [Field F] [Field E]
    (issued : C → Public F E Ch 10 64 22) : Prop :=
  ∀ j, TerminalShape (issued j) ∧ zeroRow ∉ (issued j).inactive ∧
    CountShape (issued j) ∧ S2Chart (issued j)

theorem fixture_attachment : PublicShapesAttachment23 (fun _ : Unit => pub) :=
  fun _ => fixture_public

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
end PTOP.TracePhysFixture
