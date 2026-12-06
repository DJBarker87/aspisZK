import AspisRRKSC2Reads
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS4 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem original_length_nodeC (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (HitMass.original D (decision separatedNode) P)).1.length ≤
      (eval H P).1.length + 1111 := by
  rw [HitMass.original_eval, List.length_append]
  exact Nat.add_le_add_left (verifier_reads_nodeC D _ H) _

theorem camp_length_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      (eval H (camp D (decision separatedNode) A n L h)).1.length ≤
        advReads D (decision separatedNode) A H n L h + n * 1111 := by
  intro n
  induction n with
  | zero => intro L h; simp [camp, eval, advReads]
  | succ n ih =>
      intro L h
      rw [camp_log_succ, List.length_append]
      have h1 := original_length_nodeC D (A L h) H
      have h2 := ih (L ++ (eval H (HitMass.original D (decision separatedNode) (A L h))).1)
        (h ++ [(eval H (HitMass.original D (decision separatedNode) (A L h))).2])
      simp only [advReads]
      nlinarith

theorem budget_of_adv_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    ∀ H : Bytes → State,
      (eval H (camp D (decision separatedNode) A k [] [])).1.length ≤ Q + k * 1111 := by
  intro H
  have h1 := camp_length_nodeC D A H k [] []
  have h2 := hadv H
  omega

theorem pre_budget_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q i : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q)
    (hi : i < k) : ∀ H : Bytes → State,
      (eval H (pre D (decision separatedNode) A i [] [])).1.length ≤ Q + k * 1111 :=
  AspisRR.RoundKS17.pre_budget D (decision separatedNode) A k (Q + k * 1111)
    (budget_of_adv_nodeC D A k Q hadv) i hi

#print axioms original_length_nodeC
#print axioms camp_length_nodeC
#print axioms budget_of_adv_nodeC
#print axioms pre_budget_nodeC
end AspisRR.RoundKSC2
end
