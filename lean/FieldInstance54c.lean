import TracePhysFixture

/-! Field pass 54 (FieldInstance54c).  NEW file.  The public-record fixture of TracePhysFixture is field-independent:
every field-valued component of TracePhysFixture.pub is 0, an identity embedding or a natural-number cast, and the shift
is the decode-of-Boolean-coordinates map.  Here the same record is defined for an ARBITRARY pair of fields (F, E) with a
ring hom F -> E and an arbitrary challenge value, and the public-record facts (terminalShape, zero-row exclusion,
count shape, w26) are re-proved for it; the proofs are those of TraceReadToy / TraceLayoutFixture / TracePhysFixture with the
rational field replaced by a general field.  The record is a fixture (the row sets are the physical copy-inactive rows of the
accepted fixture), NOT the issued public record of the frozen R1 client. -/
noncomputable section
namespace FieldInstance54
open PTOP
open ProtocolRecords EarlyRows LateRows SpecAttempt TypedSpec LinkModel TraceModel TraceReads
open TraceLayout TracePhys TracePhysLayout
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Generic
variable {F E Ch : Type} [Field F] [Field E]

def decodeG (x : List F) : TraceRows := fun i => decide (x.getD i.val 0 = 1)

theorem decodeG_point (r : TraceRows) : decodeG (MaskValidity2.point r : List F) = r := by
  funext i
  have he := congrFun (TraceReadGeometry.point_coordinates (F := F) r) i
  change decide ((MaskValidity2.point r : List F).getD i.val 0 = 1) = r i
  rw [he]
  cases hr : r i <;> simp [R0P.Sumcheck.ofBool, hr]

def fixtureShiftG (j : Fin 2) (x : List F) : List F :=
  MaskValidity2.point (physicalRow (shifted (R0P.rowOf (decodeG x)) ⟨j.val + 1, by omega⟩))

/-- The fixture public record over arbitrary fields. -/
def pubG (emb : F →+* E) (ch : Ch) : Public F E Ch 10 64 22 where
  order := TracePhysFixture.pub.order
  first := fun _ => 0
  inactive := TracePhysFixture.pub.inactive
  alpha := fun _ => 0
  shift := fixtureShiftG
  zx := fun _ => 0
  zy := fun _ => 0
  embedding := emb
  gamma := 0
  kappa := 0
  alpha0 := 0
  alpha1 := 0
  node := fun _ => 0
  queries := fun _ => 0
  cx := fun _ => 0
  cy := fun _ => 0
  lx := fun _ => 0
  ly := fun _ => 0
  nodes := fun i => i.val
  w := fun _ _ => 0
  challenge := ch
  eta := 0

variable (emb : F →+* E) (ch : Ch)

theorem allInactiveG : allInactive (pubG emb ch) = allInactive TracePhysFixture.pub := rfl

theorem selectedShapeG : SelectedShape (pubG emb ch) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [allInactiveG]; exact TracePhysFixture.selected_shape.lastInactive
  · intro b p
    fin_cases p
    · rfl
    · change fixtureShiftG 0 (MaskValidity2.point (physicalRow b)) = _
      simp only [fixtureShiftG, decodeG_point, TraceReadGeometry.row_physical]
      rfl
    · change fixtureShiftG 1 (MaskValidity2.point (physicalRow b)) = _
      simp only [fixtureShiftG, decodeG_point, TraceReadGeometry.row_physical]
      rfl

theorem terminalShapeG : TerminalShape (pubG emb ch) :=
  ⟨selectedShapeG emb ch, fun b hb => TracePhysFixture.terminal_shape.inactiveCopy b (by rwa [allInactiveG] at hb)⟩

theorem zeroExcludedG : zeroRow ∉ (pubG emb ch).inactive := TracePhysFixture.zero_excluded

theorem countShapeG : CountShape (pubG emb ch) := ⟨TracePhysFixture.inactive_card⟩

theorem w26G : ∀ x, (pubG emb ch).w 26 x = 0 := fun _ => rfl

/-- The four public-record facts compose_final52 takes about g, for the fixture over any pair of fields. -/
theorem publicFactsG : TerminalShape (pubG emb ch) ∧ zeroRow ∉ (pubG emb ch).inactive ∧
    CountShape (pubG emb ch) ∧ (∀ x, (pubG emb ch).w 26 x = 0) :=
  ⟨terminalShapeG emb ch, zeroExcludedG emb ch, countShapeG emb ch, w26G emb ch⟩

end Generic

#print axioms publicFactsG
#print axioms selectedShapeG
end FieldInstance54
end
