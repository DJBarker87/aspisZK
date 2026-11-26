import AspisPrivacyCertificate63_68ah16

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem fallback_inverse_false68 :
    qpow4 (fallbackDen68 false) (2147483647^4-2) = limbs68 214748365 644245094 0 0 := by
  rw [fallback_den_false68]
  exact fallbackPower_false_step12368

theorem fallback_inverse_true68 :
    qpow4 (fallbackDen68 true) (2147483647^4-2) = limbs68 1784063338 2048369017 561649569 1519757658 := by
  rw [fallback_den_true68]
  exact fallbackPower_true_step12368

theorem fallback_map_false68 : circleMap4 (fallbackParameter4 false) =
    (limbs68 429496729 1288490188 0 0,limbs68 0 0 429496730 1288490188) := by
  change (qm4 (qs4 qone4 (qm4 (fallbackParameter4 false) (fallbackParameter4 false)))
      (qpow4 (fallbackDen68 false) (2147483647^4-2)),
    qm4 (qa4 (fallbackParameter4 false) (fallbackParameter4 false))
      (qpow4 (fallbackDen68 false) (2147483647^4-2))) = _
  rw [fallback_inverse_false68]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [fallbackParameter4,qone4,qa4,qs4,qn4,Semantic.add,qm4,ca4,cm4,fs4,fa4,fn4,fm4,f4,limbs68]

theorem fallback_map_true68 : circleMap4 (fallbackParameter4 true) =
    (limbs68 1420643028 1949254387 1123299138 892031669,
      limbs68 627725989 561649569 396458520 693802409) := by
  change (qm4 (qs4 qone4 (qm4 (fallbackParameter4 true) (fallbackParameter4 true)))
      (qpow4 (fallbackDen68 true) (2147483647^4-2)),
    qm4 (qa4 (fallbackParameter4 true) (fallbackParameter4 true))
      (qpow4 (fallbackDen68 true) (2147483647^4-2))) = _
  rw [fallback_inverse_true68]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [fallbackParameter4,qone4,qa4,qs4,qn4,Semantic.add,qm4,ca4,cm4,fs4,fa4,fn4,fm4,f4,limbs68]

theorem fallback_den_nonzero68 (second : Bool) : fallbackDen68 second ≠ Semantic.zero := by
  cases second <;> intro equal_added
  all_goals
    have first_added := congrArg Fin.val (congrFun equal_added 0)
    norm_num [fallback_den_false68,fallback_den_true68,limbs68,Semantic.zero,f4] at first_added

theorem fallback_try68 (second : Bool) :
    circleTry4 (fallbackParameter4 second) = some (circleMap4 (fallbackParameter4 second)) := by
  have den_added : qa4 qone4 (qm4 (fallbackParameter4 second) (fallbackParameter4 second)) ≠ Semantic.zero :=
    fallback_den_nonzero68 second
  have subfield_added : ¬(fallbackParameter4 second 2 = 0 ∧ fallbackParameter4 second 3 = 0) := by
    cases second <;> norm_num [fallbackParameter4]
  simp [circleTry4,den_added,subfield_added]

theorem fallback_circles_distinct68 :
    circleMap4 (fallbackParameter4 false) ≠ circleMap4 (fallbackParameter4 true) := by
  rw [fallback_map_false68,fallback_map_true68]
  intro equal_added
  have first_added := congrArg (fun z : Circle4 => (z.1 0).val) equal_added
  norm_num [limbs68,f4] at first_added

#print axioms fallback_inverse_false68
#print axioms fallback_inverse_true68
#print axioms fallback_map_false68
#print axioms fallback_map_true68
#print axioms fallback_den_nonzero68
#print axioms fallback_try68
#print axioms fallback_circles_distinct68
end PTOP.AspisPrivacyCertificate62
