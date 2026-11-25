import AspisRRKS115Adjacent

/-! Composition from any earlier row to the row-31 query frame. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS115
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

/-- Composition of adjacent first-read orders, not merely row indices. -/
theorem rows_before (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (lo hi : Nat) (order : lo < hi) (bound : hi ≤ 31) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H lo) (frame D P H hi) := by
  induction hi generalizing lo with
  | zero => omega
  | succ n ih =>
    have last := adjacent_before D P H iv Q ha budget clean n (by omega)
    by_cases eq : lo = n
    · subst lo
      exact last
    · exact before_trans _ (ih lo (by omega) (by omega)) last

#print axioms rows_before
end AspisRR.RoundKS115
end
