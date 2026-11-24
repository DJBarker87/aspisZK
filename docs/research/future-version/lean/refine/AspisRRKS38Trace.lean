import AspisRRKS32Node

/-! Value equality does not determine a digest program's query trace. -/
set_option autoImplicit false
namespace AspisRR.RoundKS38
open Aeneas Aeneas.Std AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS31 AspisRR.RoundKS32

theorem same_value_different_trace (H : Oracle) (left right : Slice U8) :
    (nodeCall left right).run (dig H) =
      (DigCode.done (bytesOf (H (flatten (parts left right))))).run (dig H) ∧
    DigCode.trace H (nodeCall left right) ≠
      DigCode.trace H (DigCode.done (bytesOf (H (flatten (parts left right))))) := by
  constructor
  · simp [nodeCall, DigCode.run, dig]
  · simp [nodeCall, DigCode.trace, DigCode.program,
      AspisV8R19.MemoizedProgramLaw.eval]

#print axioms same_value_different_trace
end AspisRR.RoundKS38
