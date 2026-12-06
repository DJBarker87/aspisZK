import AspisCollisionModelLog

/-! Reverse-direction Bad coverage on an ACCEPTED model run. No source
acceptance, emitted read bound, or bare-Bad coverage premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConv
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open OraclePortCompactDraft OraclePortSelectedDraft
open AspisR33.Run AspisRefine

/-- Leaf collision using the actual canonical model transcript's queries.
Agreement with Stage2.Bad on a raw source image is a separate carrier join. -/
def reachedBad (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) : Prop :=
  ∃ p q, AspisOneTx.parseSummed (input (canon P) H).stored = some p ∧
    queries (AspisOneTx.take33 (reached40 D (canon P) H)) = some q ∧
    Collision.LeafDupColl H p q

theorem model_accepted_bad_covered (D : LiteralByteProtocol.Decoder) (P : Prover)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (H : Bytes → State) (accept : (run40 D (canon P) H).2.2 = true)
    (bad : reachedBad D P H) :
    RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D P)) := by
  obtain ⟨guard,len,p,q,i,hp,hq',hm,_,_⟩ :=
    AspisR33.accepted_detailsSR33 _ _ _ H (accepted40 D (canon P) H accept)
  obtain ⟨bp,bq,hbp,hbq,hbad⟩ := bad
  have ep : bp = p := Option.some.inj (hbp.symm.trans (AspisOneTx.parsedS _ _ p hp).1)
  have eq : bq = q := Option.some.inj (hbq.symm.trans hq')
  subst bp
  subst bq
  exact Collision.leafDupColl_in_exp D P Q hq H p q ⟨guard,len⟩ hp hq' hm hbad

#check reachedBad
#check model_accepted_bad_covered
#print axioms model_accepted_bad_covered
end AspisBlitzRustConv
