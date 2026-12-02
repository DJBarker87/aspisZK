import GuardModelFamilyCore
import GuardSufficiencyColumnSparse

/-! Sparse coefficient support of the actual two-fold free-channel sources.
Only finite sums over three channels reduce; all coefficient lengths remain
symbolic in the underlying wire identities. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyFoldSource PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencyColumnSparse
variable {E : Type*} [Field E]

theorem family0_explicit (a0 a1 : E) (ch : Fin 3) (v : Four (B E)) :
    familyDirection0 a0 a1 ch v =
      (-(a0^(ch.val+1) • v),Pi.single ch v) := by
  classical
  simp [familyDirection0,foldCoordinates,foldShear,weighted,Pi.single_apply,ite_smul,smul_ite]

theorem family1_explicit (a0 a1 : E) (ch : Fin 3) (v : B E) :
    familyDirection1 a0 a1 ch v =
      ((-(a1^(ch.val+1) • v),Pi.single ch v),0) := by
  classical
  simp [familyDirection1,foldCoordinates,foldShear,weighted,Pi.single_apply,ite_smul,smul_ite]

theorem channel_single {V : Type*} [AddCommGroup V] (ch : Fin 3) (v : V) (a : Fin 4) :
    channel (0,Pi.single ch v) a =
      if a.val=ch.val+1 then v else 0 := by
  classical
  fin_cases a <;> fin_cases ch <;> simp [channel,Pi.single_apply]

#print axioms family0_explicit
#print axioms family1_explicit
#print axioms channel_single
end PTOP.GuardModel
