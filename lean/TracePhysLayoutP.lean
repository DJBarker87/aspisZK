import TracePhysP
/- Pass 36 pivot port of lean/TracePhysLayout.lean (sha256 01f8373fcfa8f505): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Public placement against the physical chart, per proof. The structure
field block is transcribed verbatim from ComposeArithmetic23P at 892d415d3b7.
Its original module is not imported. -/
noncomputable section
namespace PTOP.TracePhysLayoutP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open TraceLayoutP TracePhysP
attribute [local instance] Classical.propDecidable Classical.decEq
local infix:25 " ≃ₑ " => _root_.Equiv
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)

structure TraceLayoutObligation23 where
  phys : Fin 1024 ≃ₑ TraceRows
  dependent : TraceDependentCells pivot c elig dep
  position : TraceDraw18 elig dep ≃ₑ Fin 3803
  columnMajor : ∀ x y : TraceDraw18 elig dep,
    x.1.val < y.1.val → (position x).val < (position y).val
  withinLane : ∀ x y : TraceDraw18 elig dep, x.1 = y.1 →
    (phys.symm x.2.val).val < (phys.symm y.2.val).val →
    (position x).val < (position y).val
  paddingOrder : Fin 809 ≃ₑ PaddingRows18 pivot c
  paddingIncreasing : ∀ i j : Fin 809, i.val < j.val →
    (phys.symm (paddingOrder i).val).val < (phys.symm (paddingOrder j).val).val

/-- OPEN type equality, to be attached when the original module is imported. -/
def StructureEqualityPending23 (original : Type) : Prop :=
  TraceLayoutObligation23 pivot c (TraceModelP.elig pivot c) (depR pivot c) = original

variable (h : TraceModelP.PublicShape pivot c)

theorem column_major23 (x y : TraceDraw18 (TraceModelP.elig pivot c) (depR pivot c))
    (hl : x.1.val < y.1.val) :
    (positionR pivot c h x).val < (positionR pivot c h y).val := column_major pivot c h x y hl

theorem within_lane23 (x y : TraceDraw18 (TraceModelP.elig pivot c) (depR pivot c))
    (hl : x.1 = y.1)
    (hr : (physEquiv.symm x.2.val).val < (physEquiv.symm y.2.val).val) :
    (positionR pivot c h x).val < (positionR pivot c h y).val :=
  (within_lane pivot c h x y hl).mpr hr

theorem padding_increasing23 (hz : pivot ∉ c.inactive) (hc : CountShape c)
    (i j : Fin 809) (hij : i.val < j.val) :
    (physEquiv.symm (paddingOrderR pivot c hz hc i).val).val <
      (physEquiv.symm (paddingOrderR pivot c hz hc j).val).val :=
  padding_physical_increasing pivot c hz hc i j hij

def layout23 (hz : pivot ∉ c.inactive) (hc : CountShape c) :
    TraceLayoutObligation23 pivot c (TraceModelP.elig pivot c) (depR pivot c) where
  phys := physEquiv
  dependent l := ⟨dep_in_inactive pivot c l,dep_not_eligible pivot c l⟩
  position := positionR pivot c h
  columnMajor := column_major23 pivot c h
  withinLane := within_lane23 pivot c h
  paddingOrder := paddingOrderR pivot c hz hc
  paddingIncreasing := padding_increasing23 pivot c hz hc

#print axioms TraceLayoutObligation23
#print axioms StructureEqualityPending23
#print axioms column_major23
#print axioms within_lane23
#print axioms padding_increasing23
#print axioms layout23
end PTOP.TracePhysLayoutP
