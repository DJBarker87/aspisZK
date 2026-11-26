import GuardSufficiencyColumnProjection
import GuardSufficiencyGDBalance
import GuardSufficiencyPQSource
import GuardSufficiencySourceStructure
import ConcreteSources

/-! Literal sL slot equation, followed by the actual canonical G/D source.
The raw functionals are the specification's seven functionals. Their native
weights.raw binding, local chart and selected tail searches remain open. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
namespace PTOP.GuardSufficiencySourceSlots
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.GuardSufficiencyGDSource PTOP.GuardSufficiencyGDBalance
open PTOP.GuardSufficiencyColumnProjection
open PTOP.GuardSufficiencyPQBlock PTOP.GuardSufficiencyPQSource
open scoped BigOperators
variable {K E Ch A : Type} [Field K] [Field E] [Algebra K E] [AddCommGroup A]

def sourceC (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (a : A) : Columns K 10 :=
  aColumns (balanceColumnsAt pivot c.inactive (aSource a))

def sourceQ (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (a : A) : Fin 1024 → E :=
  batchedLift c.order c.embedding c.gamma (sourceC pivot aSource c a)

def rawParts (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (q : Fin 1024 → E) : Fin 7 → E := fun i => ∑ j,
  q j*c.embedding (rawVector c.order
    (functionals c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy i) j)

/-- All seven raw parts, both rounds, final coefficients, original circle
fibres and folded line openings of the SAME specified producer. -/
theorem source_slots (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (a : A) :
    slotsMap c.embedding c.gamma (sL pivot aSource c a) =
      honestSlots (sourceQ pivot aSource c a) (weights pivot c) c.alpha0 c.alpha1
        (rawParts pivot c (sourceQ pivot aSource c a))
        (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.node c.queries := by
  let C := sourceC pivot aSource c a
  unfold sL fullL
  change slotsMap c.embedding c.gamma
    (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C) = _
  simp only [sourceQ]
  unfold slotsMap
  dsimp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [column_claims pivot c C,column_late pivot c C]
  unfold PTOP.LateRowsPivot.lateMap
  dsimp only [foldStack,honestSlots,ownRecordFun,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.comp_apply,AddMonoidHom.prod_apply,
    Prod.fst,Prod.snd]
  apply Prod.ext
  · funext i
    simpa [rawParts,C] using (seven_prepared c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma C i).symm
  · apply Prod.ext (by rfl)
    apply Prod.ext (by rfl)
    apply Prod.ext (by rfl)
    apply Prod.ext
    · funext i s
      exact (original_batch c.order c.embedding c.gamma c.cx c.cy C i s).symm
    · rfl

/-- Literal selected-PQ equation on sL. This discharges neither the native
raw-functionals binding nor the native table's equality to coefficientPQ. -/
theorem source_selected (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (AddedGeometry : geo pivot c) (a : A) :
    selectedPQ (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.lx c.ly
      (slotsMap c.embedding c.gamma (sL pivot aSource c a)) =
    coefficientPQ c.alpha0 c.alpha1 (sourceQ pivot aSource c a) (weights pivot c)
      (rawParts pivot c (sourceQ pivot aSource c a)) (fun i => c.embedding (c.cx i)) c.lx := by
  rw [source_slots]
  rcases AddedGeometry with ⟨hz,hg,hn,hcircle,hcx,hcy,hlx,hly,hlz,h2,h4,hNodes⟩
  exact selected_PQ_equation _ _ _ _ _ _ _ _ _ _ _ hg hcircle hcx hcy hlx hly hlz h2 h4

/-- G/D source in the canonical source carrier already used by instance23.
No alternate source decoder is introduced. -/
def gdA (base : Subfield K) (order : _root_.Equiv (Fin 1024) (Fin 10 → Bool))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) (q : Fin 1024 → E) :
    PTOP.ConcreteSources.A base 10 :=
  (0,(fun row => splitA pair gamma (q (order.symm row))),
     (fun row => splitB pair gamma (q (order.symm row))))

theorem gdA_source (base : Subfield K) (order : _root_.Equiv (Fin 1024) (Fin 10 → Bool))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) (q : Fin 1024 → E) :
    PTOP.ConcreteSources.aSource base 10 (gdA base order pair gamma q) =
      gdColumns order pair gamma q := by
  funext l row
  by_cases hm : 16 ≤ l.val ∧ l.val<26
  · have h27 : l.val ≠ 27 := by omega
    have h28 : l.val ≠ 28 := by omega
    simp [PTOP.ConcreteSources.aSource,gdA,gdColumns,hm,Fin.ext_iff,h27,h28]
  · by_cases h27 : l.val=27
    · simp [PTOP.ConcreteSources.aSource,gdA,gdColumns,hm,Fin.ext_iff,h27]
    · by_cases h28 : l.val=28
      · simp [PTOP.ConcreteSources.aSource,gdA,gdColumns,hm,Fin.ext_iff,h27,h28]
      · simp [PTOP.ConcreteSources.aSource,gdA,gdColumns,hm,Fin.ext_iff,h27,h28]

/-- The actual canonical source, balance, a-projection and coefficient batch.
The only ADDED equations are the embedding binding and the tested determinant. -/
theorem gd_source_coefficients (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedDet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (c.gamma^27)) (pair (c.gamma^28)) ≠ 0) (q : Fin 1024 → E) :
    sourceQ pivot (PTOP.ConcreteSources.aSource base 10) c (gdA base c.order pair c.gamma q) =
      balanceCoefficients c.order pivot c.inactive q := by
  unfold sourceQ sourceC
  rw [gdA_source,AddedEmbedding]
  exact gd_balanced_batch c.order pivot c.inactive pair c.gamma AddedDet q

#print axioms source_slots
#print axioms source_selected
#print axioms gdA_source
#print axioms gd_source_coefficients
end PTOP.GuardSufficiencySourceSlots
