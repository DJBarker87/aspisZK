import AspisCollisionLeaves
import AspisR33Run

/-! Read coverage without assuming model acceptance: terminal arithmetic can
reject after all successful merged slots have already been queried. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Collision
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredAdmissionC4
open AspisOneTx (take33)
open AspisR33.Run

/-- Admission and parser/query alignment suffice for log inclusion.
In particular, no arithmeticSR33 success premise is needed. -/
theorem merged_reads_in_exp (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (guard : OraclePortAdmission.Guard (take33 (reached40 D (canon P) H)) ∧
      (reached40 D (canon P) H).rounds.length = 40)
    (parsed : AspisOneTx.parseReachedS (input (canon P) H).stored
      (reached40 D (canon P) H) = some p)
    (query : queries (take33 (reached40 D (canon P) H)) = some q)
    (a : Bytes) (read : Read (eval H (AspisOneTx.verifyMergedAll p q)).1 a) :
    Read (eval H (AspisR33.exp D P)).1 a := by
  have hd : Read (eval H (AspisR33.dV_aspisR33 (input (canon P) H).stored
      (reached40 D (canon P) H) (terminal40 (canon P) H))).1 a := by
    simpa only [AspisR33.dV_aspisR33, if_pos guard, parsed, query,
      eval_bind, eval, List.append_nil] using read
  have hr := decision_read40 D (canon P) H a hd
  obtain ⟨tail,ht⟩ := AspisR33.HitMass.projected_trace D AspisR33.dV_aspisR33 P H
  change Read (eval H (AspisR33.HitMass.projected D AspisR33.dV_aspisR33 P)).1 a
  rw [ht]
  simp only [Read, List.map_append, List.mem_append]
  exact Or.inl hr

/-- Collision containment on the actual R33 model log, even if terminal
arithmetic rejects. The source caller must supply admission/alignment and
successful merged authentication; model acceptance is not assumed. -/
theorem leafDupColl_in_exp (D : LiteralByteProtocol.Decoder) (P : Prover)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (guard : OraclePortAdmission.Guard (take33 (reached40 D (canon P) H)) ∧
      (reached40 D (canon P) H).rounds.length = 40)
    (parsed : AspisOneTx.parseReachedS (input (canon P) H).stored
      (reached40 D (canon P) H) = some p)
    (query : queries (take33 (reached40 D (canon P) H)) = some q)
    (accepted : (eval H (AspisOneTx.verifyMergedAll p q)).2 = true)
    (collision : LeafDupColl H p q) :
    RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D P)) := by
  apply leafDupColl_subset H p q (eval H (AspisR33.exp D P)).1 (Q+1111)
    (FS.eval_consistent H _) (AspisR33.projected_first_reads D P Q hq H) ?_ ?_ collision
  · intro k
    exact AspisOneTx.short_accepted H _ accepted _
      (AspisOneTx.merged_member p q k.val k.isLt)
  · intro k a read
    exact merged_reads_in_exp D P H p q guard parsed query a
      (AspisOneTx.short_read H _ accepted _
        (AspisOneTx.merged_member p q k.val k.isLt) a read)

#print axioms merged_reads_in_exp
#print axioms leafDupColl_in_exp
end AspisRefine.Collision
end
