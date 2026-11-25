import TraceReadsP
import TraceReadToyP
import Mathlib.Data.Finset.Sort
/- Pass 36 pivot port of lean/TraceLayout.lean (sha256 df439d0ce5380a07): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Public draw positions, per proof. Source pin aee17fea8c4.
No theorem here fixes any sampled value or compares attempts. -/
noncomputable section
namespace PTOP.TraceLayoutP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open scoped BigOperators
set_option maxRecDepth 2048
attribute [local instance] Classical.propDecidable Classical.decEq
local infix:25 " ≃ₑ " => _root_.Equiv
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22)

-- Verbatim layout declarations from ComposeArithmetic18P at 592f73c0dad.
abbrev TraceDraw18 (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows) :=
  Σ l : Fin 16, {r : TraceRows // r ∈ elig l ∨ r = dep l}
abbrev PaddingRows18 := (allInactive pivot c).erase pivot

structure TraceLayoutObligation18 (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows) where
  dependent : TraceDependentCells pivot c elig dep
  position : TraceDraw18 elig dep ≃ₑ Fin 3803
  columnMajor : ∀ x y : TraceDraw18 elig dep,
    x.1.val < y.1.val → (position x).val < (position y).val
  paddingOrder : Fin 809 ≃ₑ PaddingRows18 pivot c
  paddingIncreasing : ∀ i j : Fin 809, i.val < j.val →
    (c.order.symm (paddingOrder i).val).val < (c.order.symm (paddingOrder j).val).val

/-- OPEN equality to attach after importing the original structure.
The field block above is a verbatim transcription; the original is not imported. -/
def StructureEqualityPending (original : Type) : Prop :=
  TraceLayoutObligation18 pivot c (elig pivot c) (depR pivot c) = original

abbrev RawDraw := Σ l : Fin 16, {j : Fin 1024 // TraceLinkP.eligible j.val l.val}

/-- Ordered lane-major inventory, then physical row increasing within a lane.
TRANSCRIPTION TO ATTACH: pair_forest_hiding.rs:334-350 (outer column loop,
inner row loop); state_only_hiding.rs:831-839 samples in this cell order,
and :1176-1190 applies mask index to cell index. No value is transcribed. -/
def inventory : Finset (Fin 16384) := Finset.univ.filter fun n =>
  TraceLinkP.eligible (n.val%1024) (n.val/1024)

def rawInventory : RawDraw ≃ₑ inventory where
  toFun x := ⟨⟨1024*x.1.val+x.2.val.val,by have := x.1.isLt; have := x.2.val.isLt; omega⟩,by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    have he : (1024*x.1.val+x.2.val.val)%1024=x.2.val.val := by have := x.2.val.isLt; omega
    have hf : (1024*x.1.val+x.2.val.val)/1024=x.1.val := by have := x.2.val.isLt; omega
    change TraceLinkP.eligible ((1024*x.1.val+x.2.val.val)%1024) ((1024*x.1.val+x.2.val.val)/1024)
    rw [he,hf]; exact x.2.property⟩
  invFun n := ⟨⟨n.val.val/1024,by have := n.val.isLt; omega⟩,
    ⟨⟨n.val.val%1024,Nat.mod_lt _ (by omega)⟩,(Finset.mem_filter.mp n.property).2⟩⟩
  left_inv x := by
    rcases x with ⟨l,j,hj⟩
    simp only
    have ha : (1024*l.val+j.val)/1024=l.val := by have := j.isLt; omega
    have hb : (1024*l.val+j.val)%1024=j.val := by have := j.isLt; omega
    have hl : (⟨(1024*l.val+j.val)/1024,by have := l.isLt; have := j.isLt; omega⟩ : Fin 16)=l := Fin.ext ha
    apply Sigma.ext hl
    apply (Subtype.heq_iff_coe_eq (by intro r; change TraceLinkP.eligible r.val ((1024*l.val+j.val)/1024) ↔ TraceLinkP.eligible r.val l.val; rw [ha])).mpr
    exact Fin.ext hb
  right_inv n := by apply Subtype.ext; apply Fin.ext; simp only; omega

theorem draw_mem (h : TraceModelP.PublicShape pivot c) (l : Fin 16) (r : TraceRows) :
    (r∈elig pivot c l ∨ r=depR pivot c l) ↔ r∈eligR c l := by
  have he := raw_schedule_support pivot c h l r
  change (r∈eligR c l ↔ r∈insert (depR pivot c l) (elig pivot c l)) at he
  rw [he,Finset.mem_insert]; exact or_comm

def rowDraw (h : TraceModelP.PublicShape pivot c) (l : Fin 16) :
    {r : TraceRows // r∈elig pivot c l ∨ r=depR pivot c l} ≃ₑ
      {j : Fin 1024 // TraceLinkP.eligible j.val l.val} where
  toFun r := ⟨R0P.rowOf r.val,by
    have hm := (draw_mem pivot c h l r.val).mp r.property
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    rw [← he,TraceReadGeometryP.row_physical]
    exact (Finset.mem_filter.mp hj).2⟩
  invFun j := ⟨physicalRow j.val,(draw_mem pivot c h l _).mpr
    (Finset.mem_image.mpr ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩,rfl⟩)⟩
  left_inv r := by apply Subtype.ext; exact R0P.rowBits_rowOf r.val
  right_inv j := by apply Subtype.ext; exact TraceReadGeometryP.row_physical j.val

def rawDraw (h : TraceModelP.PublicShape pivot c) : TraceDraw18 (elig pivot c) (depR pivot c) ≃ₑ RawDraw :=
  Equiv.sigmaCongrRight (rowDraw pivot c h)

theorem raw_card : Fintype.card RawDraw=3803 := by
  rw [Fintype.card_sigma]
  have he (l : Fin 16) : Fintype.card {j : Fin 1024 // TraceLinkP.eligible j.val l.val} = (eligR counterPublic l).card := by
    rw [eligR,Finset.card_image_of_injective _ physical_injective,← Fintype.card_subtype]
  simp_rw [he]; exact TraceReadsP.raw_count counterPublic

theorem inventory_card : inventory.card=3803 := by
  rw [← Fintype.card_coe,← Fintype.card_congr rawInventory]
  exact raw_card

/-- Rank in the increasing packed inventory is exactly the nested-loop
position. It counts preceding eligible cells; the dependent draw is retained. -/
def positionR (h : TraceModelP.PublicShape pivot c) : TraceDraw18 (elig pivot c) (depR pivot c) ≃ₑ Fin 3803 :=
  (rawDraw pivot c h).trans (rawInventory.trans (inventory.orderIsoOfFin (inventory_card)).symm.toEquiv)

theorem positionR_order (h : TraceModelP.PublicShape pivot c)
    (x y : TraceDraw18 (elig pivot c) (depR pivot c)) :
    (positionR pivot c h x).val < (positionR pivot c h y).val ↔
      1024*x.1.val+(R0P.rowOf x.2.val).val < 1024*y.1.val+(R0P.rowOf y.2.val).val := by
  change (inventory.orderIsoOfFin (inventory_card)).symm (rawInventory (rawDraw pivot c h x)) <
      (inventory.orderIsoOfFin (inventory_card)).symm (rawInventory (rawDraw pivot c h y)) ↔ _
  rw [OrderIso.lt_iff_lt]
  rfl

theorem column_major (h : TraceModelP.PublicShape pivot c) (x y : TraceDraw18 (elig pivot c) (depR pivot c))
    (hl : x.1.val<y.1.val) : (positionR pivot c h x).val<(positionR pivot c h y).val := by
  rw [positionR_order]
  have := (R0P.rowOf x.2.val).isLt
  have := (R0P.rowOf y.2.val).isLt
  omega

/-- Separate within-lane order theorem; the structure does not specify it. -/
theorem within_lane (h : TraceModelP.PublicShape pivot c) (x y : TraceDraw18 (elig pivot c) (depR pivot c))
    (hl : x.1=y.1) :
    (positionR pivot c h x).val<(positionR pivot c h y).val ↔ (R0P.rowOf x.2.val).val<(R0P.rowOf y.2.val).val := by
  rw [positionR_order]
  have hv := congrArg Fin.val hl
  omega

/-- Public physical row chart required to compare the client's row scan to
c.order. This is argument data, not an assumption about draws. -/
def PhysicalOrder : Prop := ∀ j : Fin 1024, c.order j=physicalRow j

def paddingInventory : Finset (Fin 1024) := Finset.univ.filter fun j =>
  physicalRow j∈PaddingRows18 pivot c

def paddingRowsEquiv : paddingInventory pivot c ≃ₑ PaddingRows18 pivot c where
  toFun j := ⟨physicalRow j.val,(Finset.mem_filter.mp j.property).2⟩
  invFun r := ⟨R0P.rowOf r.val,by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    simpa only [show physicalRow (R0P.rowOf r.val)=r.val from R0P.rowBits_rowOf _] using r.property⟩
  left_inv j := by apply Subtype.ext; exact TraceReadGeometryP.row_physical j.val
  right_inv r := by apply Subtype.ext; exact R0P.rowBits_rowOf r.val

theorem padding_card (hz : pivot∉c.inactive) (hc : CountShape c) :
    (paddingInventory pivot c).card=809 := by
  rw [← Fintype.card_coe,Fintype.card_congr (paddingRowsEquiv pivot c),Fintype.card_coe]
  change ((insert pivot c.inactive).erase pivot).card=809
  rw [Finset.erase_insert hz]; exact hc.inactiveCard

/-- TRANSCRIPTION TO ATTACH: state_only_hiding.rs:894-948, rows 0..1023
in increasing physical order, drawing only inactive non-dependent rows.
The first inactive-row scan is :287-316; the padding dependent row is pivot; rejected shapes are not modeled. -/
def paddingOrderR (hz : pivot∉c.inactive) (hc : CountShape c) : Fin 809 ≃ₑ PaddingRows18 pivot c :=
  ((paddingInventory pivot c).orderIsoOfFin (padding_card pivot c hz hc)).toEquiv.trans (paddingRowsEquiv pivot c)

theorem padding_physical_increasing (hz : pivot∉c.inactive) (hc : CountShape c)
    (i j : Fin 809) (hij : i.val<j.val) :
    (R0P.rowOf (paddingOrderR pivot c hz hc i).val).val <
      (R0P.rowOf (paddingOrderR pivot c hz hc j).val).val := by
  change (R0P.rowOf (physicalRow _)).val < (R0P.rowOf (physicalRow _)).val
  rw [TraceReadGeometryP.row_physical,TraceReadGeometryP.row_physical]
  exact ((paddingInventory pivot c).orderIsoOfFin (padding_card pivot c hz hc)).strictMono hij

theorem padding_increasing (hz : pivot∉c.inactive) (hc : CountShape c) (ho : PhysicalOrder c)
    (i j : Fin 809) (hij : i.val<j.val) :
    (c.order.symm (paddingOrderR pivot c hz hc i).val).val <
      (c.order.symm (paddingOrderR pivot c hz hc j).val).val := by
  have he (r : TraceRows) : c.order.symm r=R0P.rowOf r := by
    apply c.order.injective
    rw [c.order.apply_symm_apply,ho]
    exact (R0P.rowBits_rowOf r).symm
  rw [he,he]
  exact padding_physical_increasing pivot c hz hc i j hij

def layout (h : TraceModelP.PublicShape pivot c) (hz : pivot∉c.inactive)
    (hc : CountShape c) (ho : PhysicalOrder c) : TraceLayoutObligation18 pivot c (elig pivot c) (depR pivot c) where
  dependent l := ⟨dep_in_inactive pivot c l,dep_not_eligible pivot c l⟩
  position := positionR pivot c h
  columnMajor := column_major pivot c h
  paddingOrder := paddingOrderR pivot c hz hc
  paddingIncreasing := padding_increasing pivot c hz hc ho

theorem positionR_bijective (h : TraceModelP.PublicShape pivot c) : Function.Bijective (positionR pivot c h) :=
  (positionR pivot c h).bijective

theorem paddingOrderR_bijective (hz : pivot∉c.inactive) (hc : CountShape c) :
    Function.Bijective (paddingOrderR pivot c hz hc) := (paddingOrderR pivot c hz hc).bijective

/-- The exact index in the client's sorted, lane-major inventory. -/
theorem positionR_index (h : TraceModelP.PublicShape pivot c) (x : TraceDraw18 (elig pivot c) (depR pivot c)) :
    (positionR pivot c h x).val=(inventory.sort (·≤·)).idxOf (rawInventory (rawDraw pivot c h x)).val := by
  exact Finset.orderIsoOfFin_symm_apply inventory inventory_card _

#print axioms draw_mem
#print axioms raw_card
#print axioms inventory_card
#print axioms positionR_order
#print axioms column_major
#print axioms within_lane
#print axioms padding_card
#print axioms padding_physical_increasing
#print axioms padding_increasing
#print axioms positionR_bijective
#print axioms paddingOrderR_bijective
#print axioms positionR_index
#print axioms layout
end PTOP.TraceLayoutP
