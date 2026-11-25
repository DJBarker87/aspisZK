import TraceReads

/-! A moving-pair fixture with EXACTLY TraceReads.ReadSel, TraceModel.eligR,
elig and depR. Only two rows are inactive; no protocol count is claimed.
Off the Boolean cube, this fixture's shifts are defined by decoding Boolean
coordinates. It is a public model fixture, not a source attachment. -/
noncomputable section
namespace PTOP.TraceReadToy
open ProtocolRecords EarlyRows LateRows SpecAttempt TypedSpec LinkModel TraceModel TraceReads
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev base : Subfield ℚ := ⊤
def free : TraceRows := physicalRow 1021

def decode (x : List ℚ) : TraceRows := fun i => decide (x.getD i.val 0=1)

theorem decode_point (r : TraceRows) : decode (MaskValidity2.point r)=r := by
  funext i
  have he := congrFun (TraceReadGeometry.point_coordinates (F:=ℚ) r) i
  change decide ((MaskValidity2.point r : List ℚ).getD i.val 0=1)=r i
  rw [he]
  cases hr : r i <;> norm_num [R0P.Sumcheck.ofBool,hr]

def fixtureShift (j : Fin 2) (x : List ℚ) : List ℚ :=
  MaskValidity2.point (physicalRow (shifted (R0P.rowOf (decode x)) ⟨j.val+1,by omega⟩))

def pub : Public ℚ ℚ Unit 10 64 22 :=
  { counterPublic with inactive := {free,lastRow},shift := fixtureShift }

theorem shape : SelectedShape pub := by
  refine ⟨⟨?_⟩,?_⟩
  · change lastRow∈insert zeroRow ({free,lastRow}:Finset TraceRows)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · intro b p
    fin_cases p
    · rfl
    · change fixtureShift 0 (MaskValidity2.point (physicalRow b)) = _
      simp only [fixtureShift,decode_point,TraceReadGeometry.row_physical]
      rfl
    · change fixtureShift 1 (MaskValidity2.point (physicalRow b)) = _
      simp only [fixtureShift,decode_point,TraceReadGeometry.row_physical]
      rfl

theorem terminal_shape : TerminalShape pub := by
  refine ⟨shape,?_⟩
  intro b hb
  have hs : physicalRow b=zeroRow ∨ physicalRow b=free ∨ physicalRow b=lastRow := by
    simpa only [allInactive,pub,Finset.mem_insert,Finset.mem_singleton] using hb
  rcases hs with hs | hs | hs
  · have he : b=0 := physical_injective (hs.trans physical_zero.symm)
    subst b
    change (6144:ℕ).testBit 0≠true
    decide
  · have he : b=1021 := physical_injective hs
    subst b
    change (1749:ℕ).testBit 13≠true
    decide
  · have he : b=1023 := physical_injective hs
    subst b
    change (1749:ℕ).testBit 15≠true
    decide

theorem free_ne_last : free≠lastRow := by
  intro he
  have hh := congrArg Fin.val (physical_injective he)
  norm_num [free,lastRow] at hh

theorem free_ne_zero : free≠zeroRow := by
  rw [← physical_zero]
  intro he
  have hh := congrArg Fin.val (physical_injective he)
  norm_num [free] at hh

theorem hzero : zeroRow∉pub.inactive := by
  simp only [pub,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨Ne.symm free_ne_zero,Ne.symm lastRow_ne_zero⟩

theorem free_eligible (l : Fin 16) : free∈elig pub l := by
  apply Finset.mem_erase.mpr
  refine ⟨?_,?_⟩
  · rw [depR_eq_last pub shape.toPublicShape]
    exact free_ne_last
  · exact Finset.mem_image.mpr ⟨1021,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by norm_num [TraceLink.eligible]⟩,rfl⟩

def unitDraw : BIndependent pub base (elig pub) :=
  (fun _ r => if r.val=free then 1 else 0,0)

theorem unit_column (l : Fin 16) :
    eligibleColumn (elig pub l) (unitDraw.1 l) =
      fun r => if r=free then (1:base) else 0 := by
  funext r
  change (if hr:r∈elig pub l then (if r=free then (1:base) else 0) else 0)=_
  by_cases he : r=free
  · subst r
    simp only [free_eligible,dif_pos,ite_eq_left rfl]
  · split_ifs <;> rfl

theorem erase_dependent : (allInactive pub).erase lastRow={zeroRow,free} := by
  apply Finset.ext
  intro s
  simp only [allInactive,show pub.inactive={free,lastRow} from rfl,
    Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  have hz := lastRow_ne_zero
  have hf := free_ne_last
  aesop

theorem moving_pair :
    ConcreteSources2.bSource2 pub base (elig pub) (depR pub) unitDraw (uLane 0) free=1 ∧
    ConcreteSources2.bSource2 pub base (elig pub) (depR pub) unitDraw (uLane 0) lastRow= -1 := by
  have he := ConcreteSources2.trace_eq pub base (elig pub) (depR pub) unitDraw (0:Fin 16)
  rw [unit_column,depR_eq_last pub shape.toPublicShape] at he
  constructor
  · change ConcreteSources2.bSource2 pub base (elig pub) (depR pub) unitDraw
      (uLane (⟨(0:Fin 16).val,by omega⟩:Fin 17)) free=1
    rw [he]
    simp only [balanceAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    simp [free_ne_last]
  · change ConcreteSources2.bSource2 pub base (elig pub) (depR pub) unitDraw
      (uLane (⟨(0:Fin 16).val,by omega⟩:Fin 17)) lastRow= -1
    rw [he]
    simp only [balanceAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    simp [erase_dependent,Ne.symm free_ne_zero]

/-- All PUBLIC/source premises of S4 hold with the SAME catalogue. This does
not assert DecomposePending or compiled-witness correspondence for a terminal. -/
theorem source_satisfier : SelectedShape pub ∧ zeroRow∉pub.inactive ∧
    TraceReads.TraceDependentCells2 pub ∧
    ConcreteSources2.PublicReadSupport pub (elig pub) (depR pub) ReadSel :=
  ⟨shape,hzero,TraceReads.dependent_cells pub shape,publicReadSupport pub shape⟩

/-- Insert a forbidden selected access at the actual dependent row. -/
def violatingRead (r : TraceRows) (p : Fin 3) (l : Fin 16) : Prop :=
  ReadSel r p l ∨ (r=lastRow ∧ p=0 ∧ l=0)

theorem readSupport_fails : ¬ (∀ (b : BIndependent pub base (elig pub)) r p l s,
    violatingRead r p l → MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point r) p) s≠0 →
    ConcreteSources2.bSource2 pub base (elig pub) (depR pub) b (uLane ⟨l.val,by omega⟩) s=0) := by
  intro hs
  have hb : MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point lastRow) 0) lastRow≠(0:ℚ) := by
    change MaskValidity2.basis (MaskValidity2.point lastRow : List ℚ) lastRow≠0
    rw [MaskValidity2.basis_point,ite_eq_left rfl]
    exact one_ne_zero
  have hh := hs unitDraw lastRow 0 0 lastRow (Or.inr ⟨rfl,rfl,rfl⟩) hb
  change ConcreteSources2.bSource2 pub base (elig pub) (depR pub) unitDraw (uLane 0) lastRow=0 at hh
  rw [moving_pair.2] at hh
  exact neg_ne_zero.mpr one_ne_zero hh

#print axioms decode_point
#print axioms shape
#print axioms terminal_shape
#print axioms free_ne_last
#print axioms free_ne_zero
#print axioms hzero
#print axioms free_eligible
#print axioms unit_column
#print axioms erase_dependent
#print axioms moving_pair
#print axioms source_satisfier
#print axioms readSupport_fails
end PTOP.TraceReadToy
