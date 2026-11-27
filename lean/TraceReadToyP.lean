import TraceReadsP
/- Pass 36 pivot port of lean/TraceReadToy.lean (sha256 3e539361109e5c23): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! A moving-pair fixture with EXACTLY TraceReadsP.ReadSel, TraceModelP.eligR,
elig pivot and depR. Only two rows are inactive; no protocol count is claimed.
Off the Boolean cube, this fixture's shifts are defined by decoding Boolean
coordinates. It is a public model fixture, not a source attachment. -/
noncomputable section
namespace PTOP.TraceReadToyP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev base : Subfield ℚ := ⊤
def free : TraceRows := physicalRow 1021

def decode (x : List ℚ) : TraceRows := fun i => decide (x.getD i.val 0=1)

theorem decode_point (r : TraceRows) : decode (MaskValidity2.point r)=r := by
  funext i
  have he := congrFun (TraceReadGeometryP.point_coordinates (F:=ℚ) r) i
  change decide ((MaskValidity2.point r : List ℚ).getD i.val 0=1)=r i
  rw [he]
  cases hr : r i <;> norm_num [R0P.Sumcheck.ofBool,hr]

def fixtureShift (j : Fin 2) (x : List ℚ) : List ℚ :=
  MaskValidity2.point (physicalRow (shifted (R0P.rowOf (decode x)) ⟨j.val+1,by omega⟩))

def pub : Public ℚ ℚ Unit 10 64 22 :=
  { counterPublic with inactive := {free,lastRow},shift := fixtureShift }

/-! ADDED premise `hp0 : pivot = physicalRow 0` in the fixture facts below: the fixture's pivot is the
first inactive row 0 (mask-only family; the old model's all-false vector).  The trace dependent row is
lastRow (a separate cell), so the old facts `lastRow ≠ zeroRow` hold through `pivot_ne_last`. -/
theorem pivot_ne_last (hp0 : pivot = physicalRow 0) : pivot ≠ lastRow := by
  rw [hp0]
  intro he
  have hh := congrArg Fin.val (physical_injective he)
  norm_num [lastRow] at hh

theorem shape : SelectedShape pivot pub := by
  refine ⟨⟨?_⟩,?_⟩
  · change lastRow∈insert pivot ({free,lastRow}:Finset TraceRows)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · intro b p
    fin_cases p
    · rfl
    · change fixtureShift 0 (MaskValidity2.point (physicalRow b)) = _
      simp only [fixtureShift,decode_point,TraceReadGeometryP.row_physical]
      rfl
    · change fixtureShift 1 (MaskValidity2.point (physicalRow b)) = _
      simp only [fixtureShift,decode_point,TraceReadGeometryP.row_physical]
      rfl

theorem terminal_shape (hp0 : pivot = physicalRow 0) : TerminalShape pivot pub := by
  refine ⟨shape pivot,?_⟩
  intro b hb
  have hs : physicalRow b=pivot ∨ physicalRow b=free ∨ physicalRow b=lastRow := by
    simpa only [LinkModelPivot.allInactive,pub,Finset.mem_insert,Finset.mem_singleton] using hb
  rcases hs with hs | hs | hs
  · have he : b=0 := physical_injective (hs.trans hp0)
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

theorem free_ne_zero (hp0 : pivot = physicalRow 0) : free≠pivot := by
  rw [hp0]
  intro he
  have hh := congrArg Fin.val (physical_injective he)
  norm_num [free] at hh

theorem hzero (hp0 : pivot = physicalRow 0) : pivot∉pub.inactive := by
  simp only [pub,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨Ne.symm (free_ne_zero pivot hp0),Ne.symm (lastRow_ne_zero pivot (pivot_ne_last pivot hp0))⟩

theorem free_eligible (l : Fin 16) : free∈elig pivot pub l := by
  apply Finset.mem_erase.mpr
  refine ⟨?_,?_⟩
  · rw [depR_eq_last pivot pub (shape pivot).toPublicShape]
    exact free_ne_last
  · exact Finset.mem_image.mpr ⟨1021,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by norm_num [TraceLinkP.eligible]⟩,rfl⟩

def unitDraw : BIndependent pivot pub base (elig pivot pub) :=
  (fun _ r => if r.val=free then 1 else 0,0)

theorem unit_column (l : Fin 16) :
    eligibleColumn (elig pivot pub l) ((unitDraw pivot).1 l) =
      fun r => if r=free then (1:base) else 0 := by
  funext r
  change (if hr:r∈elig pivot pub l then (if r=free then (1:base) else 0) else 0)=_
  by_cases he : r=free
  · subst r
    simp only [free_eligible pivot,dif_pos,ite_eq_left rfl]
  · split_ifs <;> rfl

theorem erase_dependent (hp0 : pivot = physicalRow 0) : (allInactive pivot pub).erase lastRow={pivot,free} := by
  apply Finset.ext
  intro s
  simp only [LinkModelPivot.allInactive,show pub.inactive={free,lastRow} from rfl,
    Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  have hz := lastRow_ne_zero pivot (pivot_ne_last pivot hp0)
  have hf := free_ne_last
  aesop

theorem moving_pair (hp0 : pivot = physicalRow 0) :
    ConcreteSources2Pivot.bSource2 pivot pub base (elig pivot pub) (depR pivot pub) (unitDraw pivot) (uLane 0) free=1 ∧
    ConcreteSources2Pivot.bSource2 pivot pub base (elig pivot pub) (depR pivot pub) (unitDraw pivot) (uLane 0) lastRow= -1 := by
  have he := ConcreteSources2Pivot.trace_eq pivot pub base (elig pivot pub) (depR pivot pub) (unitDraw pivot) (0:Fin 16)
  rw [unit_column,depR_eq_last pivot pub (shape pivot).toPublicShape] at he
  constructor
  · change ConcreteSources2Pivot.bSource2 pivot pub base (elig pivot pub) (depR pivot pub) (unitDraw pivot)
      (uLane (⟨(0:Fin 16).val,by omega⟩:Fin 17)) free=1
    rw [he]
    simp only [balanceAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    simp [free_ne_last]
  · change ConcreteSources2Pivot.bSource2 pivot pub base (elig pivot pub) (depR pivot pub) (unitDraw pivot)
      (uLane (⟨(0:Fin 16).val,by omega⟩:Fin 17)) lastRow= -1
    rw [he]
    simp only [balanceAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    simp [erase_dependent pivot hp0,Ne.symm (free_ne_zero pivot hp0)]

/-- All PUBLIC/source premises of S4 hold with the SAME catalogue. This does
not assert DecomposePending or compiled-witness correspondence for a terminal. -/
theorem source_satisfier (hp0 : pivot = physicalRow 0) : SelectedShape pivot pub ∧ pivot∉pub.inactive ∧
    TraceReadsP.TraceDependentCells2 pivot pub ∧
    ConcreteSources2.PublicReadSupport pub (elig pivot pub) (depR pivot pub) ReadSel :=
  ⟨shape pivot,hzero pivot hp0,TraceReadsP.dependent_cells pivot pub (pivot_ne_last pivot hp0) (shape pivot),publicReadSupport pivot pub (shape pivot)⟩

/-- Insert a forbidden selected access at the actual dependent row. -/
def violatingRead (r : TraceRows) (p : Fin 3) (l : Fin 16) : Prop :=
  ReadSel r p l ∨ (r=lastRow ∧ p=0 ∧ l=0)

theorem readSupport_fails (hp0 : pivot = physicalRow 0) : ¬ (∀ (b : BIndependent pivot pub base (elig pivot pub)) r p l s,
    violatingRead r p l → MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point r) p) s≠0 →
    ConcreteSources2Pivot.bSource2 pivot pub base (elig pivot pub) (depR pivot pub) b (uLane ⟨l.val,by omega⟩) s=0) := by
  intro hs
  have hb : MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point lastRow) 0) lastRow≠(0:ℚ) := by
    change MaskValidity2.basis (MaskValidity2.point lastRow : List ℚ) lastRow≠0
    rw [MaskValidity2.basis_point,ite_eq_left rfl]
    exact one_ne_zero
  have hh := hs (unitDraw pivot) lastRow 0 0 lastRow (Or.inr ⟨rfl,rfl,rfl⟩) hb
  change ConcreteSources2Pivot.bSource2 pivot pub base (elig pivot pub) (depR pivot pub) (unitDraw pivot) (uLane 0) lastRow=0 at hh
  rw [(moving_pair pivot hp0).2] at hh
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
end PTOP.TraceReadToyP
