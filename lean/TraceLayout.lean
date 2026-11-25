import TraceReads
import TraceReadToy
import Mathlib.Data.Finset.Sort

/-! Public draw positions, per proof. Source pin aee17fea8c4.
No theorem here fixes any sampled value or compares attempts. -/
noncomputable section
namespace PTOP.TraceLayout
open ProtocolRecords EarlyRows LateRows SpecAttempt TypedSpec LinkModel TraceModel TraceReads
open scoped BigOperators
set_option maxRecDepth 2048
attribute [local instance] Classical.propDecidable Classical.decEq
local infix:25 " ≃ₑ " => _root_.Equiv
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22)

-- Verbatim layout declarations from ComposeArithmetic18 at 592f73c0dad.
abbrev TraceDraw18 (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows) :=
  Σ l : Fin 16, {r : TraceRows // r ∈ elig l ∨ r = dep l}
abbrev PaddingRows18 := (allInactive c).erase zeroRow

structure TraceLayoutObligation18 (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows) where
  dependent : TraceDependentCells c elig dep
  position : TraceDraw18 elig dep ≃ₑ Fin 3803
  columnMajor : ∀ x y : TraceDraw18 elig dep,
    x.1.val < y.1.val → (position x).val < (position y).val
  paddingOrder : Fin 809 ≃ₑ PaddingRows18 c
  paddingIncreasing : ∀ i j : Fin 809, i.val < j.val →
    (c.order.symm (paddingOrder i).val).val < (c.order.symm (paddingOrder j).val).val

/-- OPEN equality to attach after importing the original structure.
The field block above is a verbatim transcription; the original is not imported. -/
def StructureEqualityPending (original : Type) : Prop :=
  TraceLayoutObligation18 c (elig c) (depR c) = original

abbrev RawDraw := Σ l : Fin 16, {j : Fin 1024 // TraceLink.eligible j.val l.val}

/-- Ordered lane-major inventory, then physical row increasing within a lane.
TRANSCRIPTION TO ATTACH: pair_forest_hiding.rs:334-350 (outer column loop,
inner row loop); state_only_hiding.rs:831-839 samples in this cell order,
and :1176-1190 applies mask index to cell index. No value is transcribed. -/
def inventory : Finset (Fin 16384) := Finset.univ.filter fun n =>
  TraceLink.eligible (n.val%1024) (n.val/1024)

def rawInventory : RawDraw ≃ₑ inventory where
  toFun x := ⟨⟨1024*x.1.val+x.2.val.val,by have := x.1.isLt; have := x.2.val.isLt; omega⟩,by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    have he : (1024*x.1.val+x.2.val.val)%1024=x.2.val.val := by have := x.2.val.isLt; omega
    have hf : (1024*x.1.val+x.2.val.val)/1024=x.1.val := by have := x.2.val.isLt; omega
    change TraceLink.eligible ((1024*x.1.val+x.2.val.val)%1024) ((1024*x.1.val+x.2.val.val)/1024)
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
    apply (Subtype.heq_iff_coe_eq (by intro r; change TraceLink.eligible r.val ((1024*l.val+j.val)/1024) ↔ TraceLink.eligible r.val l.val; rw [ha])).mpr
    exact Fin.ext hb
  right_inv n := by apply Subtype.ext; apply Fin.ext; simp only; omega

theorem draw_mem (h : TraceModel.PublicShape c) (l : Fin 16) (r : TraceRows) :
    (r∈elig c l ∨ r=depR c l) ↔ r∈eligR c l := by
  have he := raw_schedule_support c h l r
  change (r∈eligR c l ↔ r∈insert (depR c l) (elig c l)) at he
  rw [he,Finset.mem_insert]; exact or_comm

def rowDraw (h : TraceModel.PublicShape c) (l : Fin 16) :
    {r : TraceRows // r∈elig c l ∨ r=depR c l} ≃ₑ
      {j : Fin 1024 // TraceLink.eligible j.val l.val} where
  toFun r := ⟨R0P.rowOf r.val,by
    have hm := (draw_mem c h l r.val).mp r.property
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    rw [← he,TraceReadGeometry.row_physical]
    exact (Finset.mem_filter.mp hj).2⟩
  invFun j := ⟨physicalRow j.val,(draw_mem c h l _).mpr
    (Finset.mem_image.mpr ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩,rfl⟩)⟩
  left_inv r := by apply Subtype.ext; exact R0P.rowBits_rowOf r.val
  right_inv j := by apply Subtype.ext; exact TraceReadGeometry.row_physical j.val

def rawDraw (h : TraceModel.PublicShape c) : TraceDraw18 (elig c) (depR c) ≃ₑ RawDraw :=
  Equiv.sigmaCongrRight (rowDraw c h)

theorem raw_card : Fintype.card RawDraw=3803 := by
  rw [Fintype.card_sigma]
  have he (l : Fin 16) : Fintype.card {j : Fin 1024 // TraceLink.eligible j.val l.val} = (eligR counterPublic l).card := by
    rw [eligR,Finset.card_image_of_injective _ physical_injective,← Fintype.card_subtype]
  simp_rw [he]; exact TraceReads.raw_count counterPublic

theorem inventory_card : inventory.card=3803 := by
  rw [← Fintype.card_coe,← Fintype.card_congr rawInventory]
  exact raw_card

/-- Rank in the increasing packed inventory is exactly the nested-loop
position. It counts preceding eligible cells; the dependent draw is retained. -/
def positionR (h : TraceModel.PublicShape c) : TraceDraw18 (elig c) (depR c) ≃ₑ Fin 3803 :=
  (rawDraw c h).trans (rawInventory.trans (inventory.orderIsoOfFin (inventory_card)).symm.toEquiv)

theorem positionR_order (h : TraceModel.PublicShape c)
    (x y : TraceDraw18 (elig c) (depR c)) :
    (positionR c h x).val < (positionR c h y).val ↔
      1024*x.1.val+(R0P.rowOf x.2.val).val < 1024*y.1.val+(R0P.rowOf y.2.val).val := by
  change (inventory.orderIsoOfFin (inventory_card)).symm (rawInventory (rawDraw c h x)) <
      (inventory.orderIsoOfFin (inventory_card)).symm (rawInventory (rawDraw c h y)) ↔ _
  rw [OrderIso.lt_iff_lt]
  rfl

theorem column_major (h : TraceModel.PublicShape c) (x y : TraceDraw18 (elig c) (depR c))
    (hl : x.1.val<y.1.val) : (positionR c h x).val<(positionR c h y).val := by
  rw [positionR_order]
  have := (R0P.rowOf x.2.val).isLt
  have := (R0P.rowOf y.2.val).isLt
  omega

/-- Separate within-lane order theorem; the structure does not specify it. -/
theorem within_lane (h : TraceModel.PublicShape c) (x y : TraceDraw18 (elig c) (depR c))
    (hl : x.1=y.1) :
    (positionR c h x).val<(positionR c h y).val ↔ (R0P.rowOf x.2.val).val<(R0P.rowOf y.2.val).val := by
  rw [positionR_order]
  have hv := congrArg Fin.val hl
  omega

/-- Public physical row chart required to compare the client's row scan to
c.order. This is argument data, not an assumption about draws. -/
def PhysicalOrder : Prop := ∀ j : Fin 1024, c.order j=physicalRow j

def paddingInventory : Finset (Fin 1024) := Finset.univ.filter fun j =>
  physicalRow j∈PaddingRows18 c

def paddingRowsEquiv : paddingInventory c ≃ₑ PaddingRows18 c where
  toFun j := ⟨physicalRow j.val,(Finset.mem_filter.mp j.property).2⟩
  invFun r := ⟨R0P.rowOf r.val,by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    simpa only [show physicalRow (R0P.rowOf r.val)=r.val from R0P.rowBits_rowOf _] using r.property⟩
  left_inv j := by apply Subtype.ext; exact TraceReadGeometry.row_physical j.val
  right_inv r := by apply Subtype.ext; exact R0P.rowBits_rowOf r.val

theorem padding_card (hz : zeroRow∉c.inactive) (hc : CountShape c) :
    (paddingInventory c).card=809 := by
  rw [← Fintype.card_coe,Fintype.card_congr (paddingRowsEquiv c),Fintype.card_coe]
  change ((insert zeroRow c.inactive).erase zeroRow).card=809
  rw [Finset.erase_insert hz]; exact hc.inactiveCard

/-- TRANSCRIPTION TO ATTACH: state_only_hiding.rs:894-948, rows 0..1023
in increasing physical order, drawing only inactive non-dependent rows.
The first inactive-row scan is :287-316; the padding dependent row is zeroRow; rejected shapes are not modeled. -/
def paddingOrderR (hz : zeroRow∉c.inactive) (hc : CountShape c) : Fin 809 ≃ₑ PaddingRows18 c :=
  ((paddingInventory c).orderIsoOfFin (padding_card c hz hc)).toEquiv.trans (paddingRowsEquiv c)

theorem padding_physical_increasing (hz : zeroRow∉c.inactive) (hc : CountShape c)
    (i j : Fin 809) (hij : i.val<j.val) :
    (R0P.rowOf (paddingOrderR c hz hc i).val).val <
      (R0P.rowOf (paddingOrderR c hz hc j).val).val := by
  change (R0P.rowOf (physicalRow _)).val < (R0P.rowOf (physicalRow _)).val
  rw [TraceReadGeometry.row_physical,TraceReadGeometry.row_physical]
  exact ((paddingInventory c).orderIsoOfFin (padding_card c hz hc)).strictMono hij

theorem padding_increasing (hz : zeroRow∉c.inactive) (hc : CountShape c) (ho : PhysicalOrder c)
    (i j : Fin 809) (hij : i.val<j.val) :
    (c.order.symm (paddingOrderR c hz hc i).val).val <
      (c.order.symm (paddingOrderR c hz hc j).val).val := by
  have he (r : TraceRows) : c.order.symm r=R0P.rowOf r := by
    apply c.order.injective
    rw [c.order.apply_symm_apply,ho]
    exact (R0P.rowBits_rowOf r).symm
  rw [he,he]
  exact padding_physical_increasing c hz hc i j hij

def layout (h : TraceModel.PublicShape c) (hz : zeroRow∉c.inactive)
    (hc : CountShape c) (ho : PhysicalOrder c) : TraceLayoutObligation18 c (elig c) (depR c) where
  dependent l := ⟨dep_in_inactive c l,dep_not_eligible c l⟩
  position := positionR c h
  columnMajor := column_major c h
  paddingOrder := paddingOrderR c hz hc
  paddingIncreasing := padding_increasing c hz hc ho

theorem positionR_bijective (h : TraceModel.PublicShape c) : Function.Bijective (positionR c h) :=
  (positionR c h).bijective

theorem paddingOrderR_bijective (hz : zeroRow∉c.inactive) (hc : CountShape c) :
    Function.Bijective (paddingOrderR c hz hc) := (paddingOrderR c hz hc).bijective

/-- The exact index in the client's sorted, lane-major inventory. -/
theorem positionR_index (h : TraceModel.PublicShape c) (x : TraceDraw18 (elig c) (depR c)) :
    (positionR c h x).val=(inventory.sort (·≤·)).idxOf (rawInventory (rawDraw c h x)).val := by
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
end PTOP.TraceLayout
