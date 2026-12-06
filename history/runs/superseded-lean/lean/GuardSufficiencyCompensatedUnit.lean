import GuardSufficiencyCompensatedSource

/-! One typed M-cell source and the exact native Cramer compensators.
The scalar carrier is the base subfield. No raw observation or semantic
projection equality is inferred from the source-column identity. -/
noncomputable section
set_option maxRecDepth 2048
namespace PTOP.GuardSufficiencyCompensatedUnit
open PTOP.TypedSpecPivot
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.GuardSufficiencySourceSlots PTOP.GuardSufficiencyCompensatedSource
open PTOP.GuardSufficiencyGDSource PTOP.GuardSufficiencyGDBalance
variable {K E Ch : Type} [Field K] [Field E] [Algebra K E]
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

def unitA (base : Subfield K) (lane : Fin 10) (row : Fin 10 → Bool) (z : base) :
    PTOP.ConcreteSources.A base 10 :=
  (Pi.single lane (Pi.single row z),0,0)

theorem unit_source (base : Subfield K) (lane : Fin 10) (row : Fin 10 → Bool) (z : base) :
    PTOP.ConcreteSources.aSource base 10 (unitA base lane row z) =
      Pi.single (mLane lane) (Pi.single row (z:K)) := by
  funext k r
  by_cases hl : k=mLane lane
  · subst k
    have hm : 16 ≤ 16+lane.val ∧ 16+lane.val<26 := by omega
    by_cases hr : r=row <;>
      simp [PTOP.ConcreteSources.aSource,unitA,mLane,hm,Pi.single_apply,Fin.ext_iff,hr,eq_comm]
  · by_cases hm : 16 ≤ k.val ∧ k.val<26
    · have hn : (⟨k.val-16,by omega⟩ : Fin 10) ≠ lane := by
        intro h
        apply hl
        apply Fin.ext
        change k.val=16+lane.val
        have hv : k.val-16=lane.val := congrArg Fin.val h
        omega
      simp [PTOP.ConcreteSources.aSource,unitA,hm,Pi.single_apply,hl,Ne.symm hl,hn,Ne.symm hn]
    · simp [PTOP.ConcreteSources.aSource,unitA,hm,Pi.single_apply,hl,Ne.symm hl]

theorem unit_projected (base : Subfield K) (lane : Fin 10) (row : Fin 10 → Bool) (z : base) :
    aColumns (PTOP.ConcreteSources.aSource base 10 (unitA base lane row z)) =
      Pi.single (mLane lane) (Pi.single row (z:K)) := by
  rw [unit_source]
  funext k r
  by_cases hk : k=mLane lane
  · subst k
    have ha : aLane (mLane lane) := Or.inl (by dsimp [mLane]; omega)
    simp [aColumns,ha]
  · simp [aColumns,Pi.single_apply,hk,Ne.symm hk]

/-- Generic sparse batch core, before specializing to1024 physical rows. -/
theorem batch_single {n r : ℕ} (order : _root_.Equiv (Fin r) (Fin n → Bool))
    (embedding : K →+* E) (gamma : E) (lane : Fin 29)
    (row : Fin n → Bool) (z : K) :
    batchedLift order embedding gamma (Pi.single lane (Pi.single row z)) =
      Pi.single (order.symm row) (gamma^lane.val*embedding z) := by
  funext j
  have he : order j=row ↔ j=order.symm row := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  change (∑ l : Fin 29,gamma^l.val*embedding
    ((Pi.single lane (Pi.single row z) : Columns K n) l (order j))) = _
  rw [Finset.sum_eq_single lane]
  · by_cases hj : j=order.symm row <;> simp [Pi.single_apply,he,hj,eq_comm]
  · intro k _ hk
    simp [Pi.single_apply,hk,Ne.symm hk]
  · simp

theorem unbalanced_unit (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (lane : Fin 10) (row : Fin 10 → Bool) (z : base) :
    unbalancedQ (PTOP.ConcreteSources.aSource base 10) c (unitA base lane row z) =
      Pi.single (c.order.symm row) (c.gamma^(mLane lane).val*c.embedding (z:K)) := by
  change batchedLift c.order c.embedding c.gamma (aColumns
    (PTOP.ConcreteSources.aSource base 10 (unitA base lane row z)))=_
  rw [unit_projected]
  exact batch_single c.order c.embedding c.gamma (mLane lane) row (z:K)

def nativeUnitA (base : Subfield K) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (pair : E ≃ₗ[K] (Fin 2 → K)) (lane : Fin 10) (row : Fin 10 → Bool) (z : base) :
    PTOP.ConcreteSources.A base 10 :=
  (Pi.single lane (Pi.single row z),
    -Pi.single row (splitA pair c.gamma (c.gamma^(mLane lane).val)*(z:K)),
    -Pi.single row (splitB pair c.gamma (c.gamma^(mLane lane).val)*(z:K)))

theorem splitA_mul (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma z : E) (a : K) :
    splitA pair gamma (z*algebraMap K E a)=splitA pair gamma z*a := by
  change splitALinear pair gamma (z*algebraMap K E a)=splitALinear pair gamma z*a
  rw [mul_comm,← Algebra.smul_def,map_smul]
  simp [smul_eq_mul,mul_comm]

theorem splitB_mul (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma z : E) (a : K) :
    splitB pair gamma (z*algebraMap K E a)=splitB pair gamma z*a := by
  change splitBLinear pair gamma (z*algebraMap K E a)=splitBLinear pair gamma z*a
  rw [mul_comm,← Algebra.smul_def,map_smul]
  simp [smul_eq_mul,mul_comm]

/-- ONE source equation on one base scalar, for every physical row and M lane.
It matches native compensated_column's a_lane*z and b_lane*z source values. -/
def NativeUnitSourceEquation (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K)) : Prop :=
  ∀ (lane : Fin 10) (row : Fin 10 → Bool) (z : base),
    compensatedA pivot base c pair (unitA base lane row z)=nativeUnitA base c pair lane row z

theorem native_unit_source_test (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedEmbedding : c.embedding=algebraMap K E) : NativeUnitSourceEquation pivot base c pair := by
  intro lane row z
  unfold compensatedA
  rw [unbalanced_unit,AddedEmbedding]
  apply Prod.ext
  · simp [unitA,gdA,nativeUnitA]
  · apply Prod.ext
    · funext r
      by_cases hr : r=row
      · subst r
        simpa [unitA,gdA,nativeUnitA] using congrArg Neg.neg
          (splitA_mul pair c.gamma (c.gamma^(mLane lane).val) (z:K))
      · simp [unitA,gdA,nativeUnitA,Pi.single_apply,hr,Ne.symm hr,splitA,
          PTOP.GuardSufficiencyCompensation.coefficientA]
    · funext r
      by_cases hr : r=row
      · subst r
        simpa [unitA,gdA,nativeUnitA] using congrArg Neg.neg
          (splitB_mul pair c.gamma (c.gamma^(mLane lane).val) (z:K))
      · simp [unitA,gdA,nativeUnitA,Pi.single_apply,hr,Ne.symm hr,splitB,
          PTOP.GuardSufficiencyCompensation.coefficientB]

#print axioms unit_source
#print axioms batch_single
#print axioms unbalanced_unit
#print axioms native_unit_source_test
end PTOP.GuardSufficiencyCompensatedUnit
