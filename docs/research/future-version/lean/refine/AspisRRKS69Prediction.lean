import AspisRRKS68Chain

/-! Prediction at a recorded frame in an evaluated oracle log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS69
open FS FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1

/-- If a recorded frame names the answer at a recorded input, that input is
before the frame's first read unless the targeted collision event occurs. -/
theorem prediction_in_cut_or_hit {O : Type} {B : Nat}
    (P : Program Bytes State O) (H : Bytes → State) (iv : State)
    (pred : Fin B → Bytes → Option State) (Q : Nat) (j : Fin B)
    (frame input : Bytes)
    (budget : firstReads emptyTable (eval H P).1 ≤ Q)
    (inputRead : Read (eval H P).1 input)
    (frameRead : Read (eval H P).1 frame)
    (target : pred j frame = some (H input)) :
    Read (BinRawByteCutRecovery.cut (eval H P).1 frame) input ∨
      hitsBad (AllAddressCollision.bad iv pred Q) emptyTable (eval H P).1 := by
  by_cases bad : hitsBad (AllAddressCollision.bad iv pred Q) emptyTable (eval H P).1
  · exact Or.inr bad
  · left
    apply (BinRawByteCutRecovery.read_cut_iff _ _ _).2
    exact AllAddressCollisionTrace.parsed_target_after iv pred H (eval H P).1 Q
      (FS.eval_consistent H P) budget bad j input frame inputRead frameRead target

#print axioms prediction_in_cut_or_hit
end AspisRR.RoundKS69
end
