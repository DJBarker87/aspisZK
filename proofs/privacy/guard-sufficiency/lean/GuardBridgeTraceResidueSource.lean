import GuardBridgeTraceBaseField
import GuardBridgeTraceObservation

/-! The trace-source construction with a residue field as scalar carrier.
It keeps the headline's arbitrary linear tower k and baseRead. Native field,
raw-weight and Boolean callback identifications are still open. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardBridgeTraceResidueSource
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedGuardBridgePivot
open LinkModel LinkModelPivot ConcreteSources2Pivot GuardBridgeTraceCoordinates
open GuardBridgeTraceObservation GuardBridgeTraceBaseField
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
variable {f K E Ch : Type} [Field f] [Field K] [Field E] [Algebra f K]

/-- Pure scalar action on the already accepted additive coordinate map. -/
theorem trace_smul (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f)
    (a : f) (y : LaneRecord K 22) :
    traceCoordinates k baseRead (a • y)=a • traceCoordinates k baseRead y := by
  have hf : flat (a • y)=a • flat y := (flatLinear.restrictScalars f).map_smul a y
  change encode k baseRead (flat (a • y)) = a • encode k baseRead (flat y)
  rw [hf]
  funext r
  change (encode k baseRead (a • flat y)) r=a • (encode k baseRead (flat y)) r
  simp only [encode,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split_ifs <;> simp only [Pi.smul_apply,map_smul]

/-- Linear upgrade of the existing additive map, with the same toFun. -/
def traceLinear (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f) :
    LaneRecord K 22 →ₗ[f] (Fin 112 → f) where
  toFun := traceCoordinates k baseRead
  map_add' := (traceCoordinates k baseRead).map_add
  map_smul' := trace_smul k baseRead

/-- Scalar embedding acts pointwise on a source column. -/
def liftColumn : Column f 10 →ₗ[f] Column K 10 where
  toFun v r := algebraMap f K (v r)
  map_add' v w := by funext r; exact map_add _ _ _
  map_smul' a v := by
    funext r
    change algebraMap f K (a*v r)=a • algebraMap f K (v r)
    simp only [map_mul,Algebra.smul_def]

/-- The same 112 coordinates as the headline, now over its residue scalar field. -/
def observation (c : SpecAttempt.Public K E Ch 10 64 22)
    (k : K ≃ₗ[f] (Fin 4 → f)) (baseRead : K →ₗ[f] f) :
    Column f 10 →ₗ[f] (Fin 112 → f) :=
  (traceLinear k baseRead).comp (((own c).restrictScalars f).comp liftColumn)

/-- Pure scalar embedding commutes with the exact balancing decoder. -/
theorem lift_balance (I : Finset TraceRows) (d : TraceRows) (v : Column f 10) :
    liftColumn (K:=K) (balanceAt I d v)=balanceAt I d (liftColumn (K:=K) v) := by
  funext r
  simp only [liftColumn,LinearMap.coe_mk,AddHom.coe_mk,balanceAt,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split_ifs <;> simp only [map_neg,map_sum]

variable (p : Nat) [Fact p.Prime] [Algebra (ZMod p) K]

/-- The actual independent source uses scalarLift, whose subfield membership
is established by scalar_mem rather than an added field premise. -/
def source (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (elig : Fin 16 → Finset TraceRows) (i : Fin 16)
    (u : TraceRows → ZMod p) : BIndependent pivot c base elig :=
  traceSource pivot c base elig i (fun r => scalarLift p base (u r))

/-- Pure source coefficient core, isolated from the observation transpose. -/
theorem source_entries (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
    (i : Fin 16) (u : TraceRows → ZMod p) :
    bSource2 pivot c base elig dep (source p pivot c base elig i u) (uLane ⟨i.val,by omega⟩) =
      liftColumn (balanceAt (allInactive pivot c) (dep i)
        (eligibleColumn (elig i) (fun r => u r))) := by
  rw [source,traceSource_entries]
  have coe_sum (s : Finset TraceRows) (v : TraceRows → base) :
      ((∑ r∈s, v r : base) : K) = ∑ r∈s, (v r : K) := map_sum base.subtype v s
  funext r
  change (↑((balanceAt (allInactive pivot c) (dep i)
    (eligibleColumn (elig i) (fun r => scalarLift p base (u r)))) r) : K) =
    algebraMap (ZMod p) K ((balanceAt (allInactive pivot c) (dep i)
      (eligibleColumn (elig i) (fun r => u r))) r)
  simp only [balanceAt,eligibleColumn,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split_ifs with hr
  · simp only [map_neg,map_sum,Subfield.coe_neg,coe_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp [scalarLift]
  all_goals simp [scalarLift]

/-- Actual decoded trace-source observation is a balanced-column sum, with
exactly the headline's tower/reader types for f=ZMod p. No scalar-base premise
has been added. AddedPivotExcluded is displayed and remains a geometry input. -/
theorem source_coordinates (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (k : K ≃ₗ[ZMod p] (Fin 4 → ZMod p))
    (baseRead : K →ₗ[ZMod p] ZMod p) (AddedPivotExcluded : pivot∉c.inactive)
    (i : Fin 16) (u : TraceRows → ZMod p) :
    traceCoordinates k baseRead
      (laneU (sU pivot c (bSource2 pivot c base (TraceModelP.elig pivot c)
        (TraceModelP.depR pivot c) (source p pivot c base (TraceModelP.elig pivot c) i u)))
        ⟨i.val,by omega⟩) =
      ∑ r∈TraceModelP.elig pivot c i, u r • GuardSufficiencyOwn.balancedColumn
        (fun s => observation c k baseRead (Pi.single s 1))
        (allInactive pivot c : Set TraceRows) (TraceModelP.depR pivot c i) r := by
  have hm := ConcreteSources2Pivot.maskBalanced pivot c base (TraceModelP.elig pivot c)
    (TraceModelP.depR pivot c) AddedPivotExcluded
    (fun l => ⟨TraceModelP.dep_in_inactive pivot c l,TraceModelP.dep_not_eligible pivot c l⟩)
    (source p pivot c base (TraceModelP.elig pivot c) i u) ⟨i.val,by omega⟩
  rw [own_lane,MaskValidity2Pivot.balanced_fixed pivot c.inactive _ hm,source_entries]
  change observation c k baseRead
    (balanceAt (allInactive pivot c) (TraceModelP.depR pivot c i)
      (eligibleColumn (TraceModelP.elig pivot c i) (fun r => u r))) = _
  exact GuardBridgeTraceTranspose.observation_transpose _ _ _
    (TraceModelP.dep_in_inactive pivot c i) _ _

#print axioms trace_smul
#print axioms lift_balance
#print axioms source_entries
#print axioms source_coordinates
end PTOP.GuardBridgeTraceResidueSource
