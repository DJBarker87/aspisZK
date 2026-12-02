import GuardBridgeTraceObservation
import GuardBridgeTraceRowEquiv

/-! Exact reindexing of the model transpose to MSB-first physical rows.
The raw columns here are DEFINED by model unit observations. Their native
Weights::raw identification remains open, and is not a theorem premise hidden
inside a structure. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardBridgeTracePhysical
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedGuardBridgePivot
open LinkModel LinkModelPivot GuardBridgeTraceObservation GuardBridgeTraceRaw
attribute [local instance] Classical.propDecidable Classical.decEq
variable {f : Type*} [Field f]

/-- Pure finite sum transport, isolated from source evaluation. -/
theorem sum_pullback {X Y V : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [AddCommMonoid V] (e : _root_.Equiv X Y) (s : Finset Y) (h : Y → V) :
    ∑ y∈s, h y = ∑ x, if e x∈s then h (e x) else 0 := by
  have hs : (∑ y, if y∈s then h y else 0) = ∑ y∈s, h y := by simp
  rw [← hs]
  exact (Fintype.sum_equiv e (fun x => if e x∈s then h (e x) else 0)
    (fun y => if y∈s then h y else 0) (by intro x; rfl)).symm

/-- Common model observation columns in a fixed physical chart. -/
def rawOf (T : Column f 10 →ₗ[f] (Fin 112 → f))
    (e : _root_.Equiv (Fin 1024) TraceRows) (r : Fin 1024) : Fin 112 → f :=
  T (Pi.single (e r) 1)

def inactiveOf (e : _root_.Equiv (Fin 1024) TraceRows) (I : Finset TraceRows) : Set (Fin 1024) :=
  {r | e r∈I}

def eligibleRowsOf (e : _root_.Equiv (Fin 1024) TraceRows) (rows : Finset TraceRows) :
    Finset (Fin 1024) := Finset.univ.filter (fun r => e r∈rows)

/-- The model decoder is exactly a raw eligibleMap after reindexing. -/
theorem transpose_physical (T : Column f 10 →ₗ[f] (Fin 112 → f))
    (e : _root_.Equiv (Fin 1024) TraceRows) (I : Finset TraceRows)
    (d : TraceRows) (hd : d∈I) (rows : Finset TraceRows) (u : Fin 1024 → f) :
    T (balanceAt I d (eligibleColumn rows (fun r => u (e.symm r)))) =
      eligibleMap (rawOf T e) (inactiveOf e I) (e.symm d) (eligibleRowsOf e rows) u := by
  rw [GuardBridgeTraceTranspose.observation_transpose T I d hd rows (fun r => u (e.symm r))]
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_pullback e rows]
  simp only [eligibleMap,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro r _
  simp [eligibleRowsOf,GuardSufficiencyOwn.balancedColumn,rawOf,inactiveOf,mul_comm] <;>
    (by_cases hi : e r∈I <;> simp [hi])

variable {K E Ch : Type} [Field K] [Field E]

/-- Exact AddedTraceCoordinates shape on model raw columns and the actual
BIndependent source, in the specified MSB-first chart. Native columns and
inactive binding have not been identified with these model definitions. -/
theorem trace_coordinates_physical (pivot : TraceRows)
    (c : SpecAttempt.Public K E Ch 10 64 22) (base : Subfield K)
    (k : K ≃ₗ[base] (Fin 4 → base)) (baseRead : K →ₗ[base] base)
    (AddedPivotExcluded : pivot∉c.inactive) (i : Fin 16) (u : Fin 1024 → base) :
    GuardBridgeTraceCoordinates.traceCoordinates k baseRead
      (laneU (sU pivot c (ConcreteSources2Pivot.bSource2 pivot c base (TraceModelP.elig pivot c)
        (TraceModelP.depR pivot c) (traceSource pivot c base (TraceModelP.elig pivot c) i
          (fun r => u (GuardBridgeTraceRowEquiv.physEquiv.symm r))))) ⟨i.val,by omega⟩) =
      eligibleMap (rawOf (traceObservation c base k baseRead) GuardBridgeTraceRowEquiv.physEquiv)
        (inactiveOf GuardBridgeTraceRowEquiv.physEquiv (allInactive pivot c))
        (GuardBridgeTraceRowEquiv.physEquiv.symm (TraceModelP.depR pivot c i))
        (eligibleRowsOf GuardBridgeTraceRowEquiv.physEquiv (TraceModelP.elig pivot c i)) u := by
  rw [traceSource_coordinates pivot c base k baseRead AddedPivotExcluded]
  rw [← GuardBridgeTraceTranspose.observation_transpose _ _ _
    (TraceModelP.dep_in_inactive pivot c i)]
  exact transpose_physical _ _ _ _ (TraceModelP.dep_in_inactive pivot c i) _ _

#print axioms sum_pullback
#print axioms transpose_physical
#print axioms trace_coordinates_physical
end PTOP.GuardBridgeTracePhysical
