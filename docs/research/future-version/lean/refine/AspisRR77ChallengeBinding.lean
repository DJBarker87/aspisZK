import AspisRR77ChainBinding

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1

/-- Row-31 absorb cannot be confused with a different squeeze-producing
phase. This is byte framing and arithmetic, independent of hash values. -/
theorem phase64 (x y : Public) (c1 c2 s t : State) (p q : Nat → Bytes)
    (n : Nat) (hn : ChallengePhase n)
    (eq : producingInput x c1 p 64 s = producingInput y c2 q n t) : n = 64 := by
  change RawTranscriptFrameBytes.absorb s 31 (p 31) = producingInput y c2 q n t at eq
  unfold producingInput at eq
  split_ifs at eq <;> simp only [ChallengePhase] at hn
  all_goals first | omega | skip
  all_goals
    have marker := congrArg (fun a : Bytes => (a.drop 32).take 2) eq
    simp [RawTranscriptFrameBytes.absorb,RawTranscriptFrameBytes.rowZero,
      Fixed.advanceInput,RawTranscriptFrameBytes.label,List.append_assoc,
      List.drop_append,bytes_length] at marker <;>
      simp only [Fin.ext_iff] at marker <;> omega

/-- The first Q22 squeeze binds against ANY squeeze in an honest chained
call, not a caller-assumed matching phase. Both actual local logs must be
included in the same consistent, bounded shared view. -/
theorem first_query_binding {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (L R : List (Bytes × State))
    (leftMem : ∀ a ∈ L, a ∈ v.1) (rightMem : ∀ a ∈ R, a ∈ v.1)
    (c1 c2 : State) (p q : Nat → Bytes) (j k n : Nat) (s t : State)
    (leftChain : ChainAt x L c1 p 64 j s)
    (rightChain : ChainAt y R c2 q n k t)
    (phase : ChallengePhase n) (same : Fixed.challengeInput s = Fixed.challengeInput t) :
    x = y ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr coll
  have states : s = t := by
    have take := congrArg (fun a : Bytes => a.take 32) same
    simp [Fixed.challengeInput,bytes_length] at take
    exact List.ofFn_injective take
  have phaseEq : n = 64 := by
    cases leftChain with
    | step m a b u s prior earlier bound read =>
      cases rightChain with
      | start k t readR => simp [ChallengePhase] at phase
      | step n a b w t priorR earlierR boundR readR =>
        have va : s = H (producingInput x c1 p 64 u) :=
          consistent _ (leftMem _ (List.mem_of_getElem? read))
        have vb : t = H (producingInput y c2 q (n+1) w) :=
          consistent _ (rightMem _ (List.mem_of_getElem? readR))
        have ha : (producingInput x c1 p 64 u,H (producingInput x c1 p 64 u)) ∈ v.1 := by
          simpa [va] using leftMem _ (List.mem_of_getElem? read)
        have hb : (producingInput y c2 q (n+1) w,H (producingInput y c2 q (n+1) w)) ∈ v.1 := by
          simpa [vb] using rightMem _ (List.mem_of_getElem? readR)
        have eq := (Round50.recorded_equal_or_collision iv Q H v consistent budget
          _ _ ha hb (va.symm.trans (states.trans vb))).resolve_right coll
        exact phase64 x y c1 c2 u w p q (n+1) phase eq
  subst n
  have bound := chain_binding iv Q H v consistent budget x y L R leftMem rightMem
    c1 c2 p q 64 j k s t leftChain rightChain states
  rcases bound with ⟨pub,tag⟩ | collision
  · left
    cases x
    cases y
    simp only [UnifiedSampler.Public.mk.injEq]
    exact ⟨pub,tag (by omega)⟩
  · exact False.elim (coll collision)

#print axioms phase64
#print axioms first_query_binding
end AspisRR.Round77
end
