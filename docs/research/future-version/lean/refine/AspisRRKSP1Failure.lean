import AspisRRKS93FailureRead

/-! A large nodeC extraction failure has a collision or a charged read. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSP1
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem failure_collision_or_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (failure : 1/(2:ℚ)^126 < AspisRR.RoundKS83.failureObservable (input (canon P) H).statement
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
      (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2) :
    hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ∨
    BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))) ∨
    ∃ a, a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst := by
  classical
  by_cases hc : hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1
  · exact Or.inl hc
  by_cases hb : BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))
  · exact Or.inr (Or.inl hb)
  · obtain ⟨n, hn, hbad, hn40, a, ha, hm, heq⟩ :=
      AspisRR.RoundKS93.failure_has_charged_read D P H iv Q budget hc hb failure
    exact Or.inr (Or.inr ⟨a, hm⟩)

#print axioms failure_collision_or_read
end AspisRR.RoundKSP1
end
