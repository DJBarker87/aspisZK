import AspisRRKS40Terminal
import AspisRRKS22Details

/-! Shared parsed values for terminal authentication and arithmetic acceptance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS47
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14 AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem terminal_arithmetic (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q i, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D P H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D P H)) i = true ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) P)).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H =
                AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS40.terminal_auth D P H iv Q ha budget
  obtain ⟨p',q',i,hp',hq',_,hi,hverify⟩ := AspisRR.RoundKS22.accepted_details separatedNode D P H ha
  have psame : p' = p := Option.some.inj (hp'.symm.trans hp)
  have qsame : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst p'; subst q'
  exact ⟨p,q,i,hp,hq,hi,hverify,paths⟩

#print axioms terminal_arithmetic
end AspisRR.RoundKS47
end
