import AspisPinnedSecondFoldCertificates
import AspisPinnedSymbolicCertificates
import AspisPinnedMatchingRead

/-! Local reconstruction at a selected fibre. All hypotheses describe a
single decoded fibre and bounded coordinate certificates, not acceptance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower
open AspisV5FriConcreteEncoderCommutation AspisV5FriDegreeThreeCorrelatedAgreement

/-- Reconstruct the actual second-fold channels from certified evaluations. -/
theorem second_channels (V : Fin 262144 → WideExact) (i : Fin 65536)
    (c : Fin 4 → WideExact)
    (hv : (fun t => V (AspisR1.childIndex i t)) =
      radix4Evaluate (SecondFoldRestoration.x0 i) (SecondFoldRestoration.x1 i)
        (SecondFoldRestoration.x2 i) c) :
    (fun s => SecondFoldRestoration.channels V s i) = c := by
  change SecondFoldRestoration.transform i (fun t => V (AspisR1.childIndex i t)) = c
  rw [hv]
  exact SecondFoldRestoration.channel_encode_decode c i

/-- The four-channel curve is a symbolic Horner evaluation. -/
theorem second_curve_horner (V : Fin 262144 → WideExact) (i : Fin 65536)
    (c : Fin 4 → WideExact) (alpha : WideExact)
    (hc : (fun s => SecondFoldRestoration.channels V s i) = c) :
    curveValue (SecondFoldRestoration.channels V) alpha i =
      horner alpha (List.ofFn c) := by
  rw [horner_ofFn]
  change AspisV5FunctionalBatching.batchedDiscrepancy
    (fun s => SecondFoldRestoration.channels V s i) alpha = _
  rw [hc]
  simp only [AspisV5FunctionalBatching.batchedDiscrepancy,Fin.sum_univ_succ,
    Fin.val_zero,Fin.val_succ,pow_zero,mul_one]
  ring

#print axioms second_channels
#print axioms second_curve_horner
end AspisRefine.PinnedArithmetic
