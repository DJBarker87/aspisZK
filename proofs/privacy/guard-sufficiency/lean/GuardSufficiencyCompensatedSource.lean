import GuardSufficiencyNativeCompensation

/-! Compensation on the actual canonical source. The native residual
projection and its local elimination chart are separate attachments. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
namespace PTOP.GuardSufficiencyCompensatedSource
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.GuardSufficiencySourceSlots
open PTOP.GuardSufficiencyNativeCompensation PTOP.GuardSufficiencyGDBalance
open PTOP.GuardSufficiencyGDOwnZero PTOP.GuardSufficiencyPhysicalDetection
open PTOP.GuardSufficiencySectionDecoder
variable {K E Ch A : Type} [Field K] [Field E] [Algebra K E] [AddCommGroup A]
open scoped BigOperators

def sourceQHom (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) : A →+ (Fin 1024 → E) :=
  (batchedLift c.order c.embedding c.gamma).comp
    (aProject.comp ((balanceColumnsAt pivot c.inactive).comp aSource))

def unbalancedQ (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) : A →+ (Fin 1024 → E) :=
  (batchedLift c.order c.embedding c.gamma).comp (aProject.comp aSource)

theorem sourceQ_balance (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (a : A) :
    sourceQ pivot aSource c a =
      balanceCoefficients c.order pivot c.inactive (unbalancedQ aSource c a) := by
  unfold sourceQ sourceC
  rw [← balance_a]
  exact batch_balance c.order pivot c.inactive c.embedding c.gamma (aColumns (aSource a))

def compensatedA (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (a : PTOP.ConcreteSources.A base 10) : PTOP.ConcreteSources.A base 10 :=
  a - gdA base c.order pair c.gamma
    (unbalancedQ (PTOP.ConcreteSources.aSource base 10) c a)

/-- All canonical source columns are compensated by the native G/D formula.
The scalar preflight g163 precedes this larger, purely symbolic extension. -/
theorem compensated_coefficients_zero (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedDet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (c.gamma^27)) (pair (c.gamma^28)) ≠ 0)
    (a : PTOP.ConcreteSources.A base 10) :
    sourceQ pivot (PTOP.ConcreteSources.aSource base 10) c (compensatedA pivot base c pair a)=0 := by
  have h := map_sub (sourceQHom pivot (PTOP.ConcreteSources.aSource base 10) c) a
    (gdA base c.order pair c.gamma (unbalancedQ (PTOP.ConcreteSources.aSource base 10) c a))
  change sourceQ pivot _ c (compensatedA pivot base c pair a) =
    sourceQ pivot _ c a - sourceQ pivot _ c _ at h
  rw [h,gd_source_coefficients pivot base c pair AddedEmbedding AddedDet,sourceQ_balance,sub_self]

/-- Zero coefficient data gives zero aggregate slots, including both rounds. -/
theorem honestSlots_zero {n nq : ℕ} (w : Vec E (4*(4*n))) (a0 a1 : E)
    (cx cy : Fin nq → E) (node : ℕ → E) (queries : Fin nq → ℕ) :
    honestSlots 0 w a0 a1 0 cx cy node queries=0 := by
  unfold honestSlots
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact map_zero (roundMap w)
    · apply Prod.ext
      · exact map_zero (row30Map w a0)
      · apply Prod.ext
        · exact map_zero (row31Map a0 a1)
        · apply Prod.ext
          · funext i
            exact map_zero (fibreL (cx i) (cy i))
          · ext i k
            simp [foldedOpenings,q1,fold,lineEval]

/-- Actual aggregate slots vanish, not only the final coefficient array. -/
theorem compensated_slots_zero (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedDet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (c.gamma^27)) (pair (c.gamma^28)) ≠ 0)
    (a : PTOP.ConcreteSources.A base 10) :
    slotsMap c.embedding c.gamma (sL pivot (PTOP.ConcreteSources.aSource base 10) c
      (compensatedA pivot base c pair a))=0 := by
  rw [source_slots,compensated_coefficients_zero pivot base c pair AddedEmbedding AddedDet]
  have hp : rawParts pivot c 0=0 := by funext i; simp [rawParts]
  rw [hp]
  exact honestSlots_zero _ _ _ _ _ _ _

variable {f : Type} [Field f] [Algebra f K] [Algebra f E] [IsScalarTower f K E]

theorem compensated_own_unchanged (baseRead : K →ₗ[f] f) (pivot : Fin 10 → Bool)
    (base : Subfield K) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (pair : E ≃ₗ[K] (Fin 2 → K)) (a : PTOP.ConcreteSources.A base 10) :
    mOwn (decodeOwn baseRead (sL pivot (PTOP.ConcreteSources.aSource base 10) c
      (compensatedA pivot base c pair a))) =
    mOwn (decodeOwn baseRead (sL pivot (PTOP.ConcreteSources.aSource base 10) c a)) := by
  unfold compensatedA
  rw [map_sub,map_sub,map_sub,gd_source_mOwn_zero,sub_zero]

#print axioms sourceQ_balance
#print axioms compensated_coefficients_zero
#print axioms compensated_slots_zero
#print axioms compensated_own_unchanged
end PTOP.GuardSufficiencyCompensatedSource
