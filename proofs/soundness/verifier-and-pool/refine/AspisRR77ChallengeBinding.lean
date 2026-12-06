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
      | resume32 n a b w t priorR selected earlierR readR =>
        have va : s = H (producingInput x c1 p 64 u) :=
          consistent _ (leftMem _ (List.mem_of_getElem? read))
        have vb : t = H (producingInput y c2 q 73 w) :=
          consistent _ (rightMem _ (List.mem_of_getElem? readR))
        have eq := (Round50.recorded_equal_or_collision iv Q H v consistent budget
          _ _ (by simpa [va] using leftMem _ (List.mem_of_getElem? read))
          (by simpa [vb] using rightMem _ (List.mem_of_getElem? readR))
          (va.symm.trans (states.trans vb))).resolve_right coll
        have impossible := phase64 x y c1 c2 u w p q 73 phase eq
        omega
  subst n
  have bound := chain_binding iv Q H v consistent budget x y L R leftMem rightMem
    c1 c2 p q 64 j k s t (by omega) leftChain rightChain states
  rcases bound with ⟨pub,tag⟩ | collision
  · left
    cases x
    cases y
    simp only [UnifiedSampler.Public.mk.injEq]
    exact ⟨pub,tag (by omega)⟩
  · exact False.elim (coll collision)

theorem phase_advance (y : Public) (c2 s t : State) (q : Nat → Bytes)
    (n : Nat) (hn : ChallengePhase n)
    (eq : Fixed.advanceInput s = producingInput y c2 q n t) : 65 ≤ n ∧ n ≤ 71 := by
  unfold producingInput at eq
  split_ifs at eq <;> simp only [ChallengePhase] at hn
  all_goals first | omega | skip
  all_goals
    have marker := congrArg (fun a : Bytes => (a.drop 32).take 2) eq
    simp [RawTranscriptFrameBytes.absorb,RawTranscriptFrameBytes.rowZero,
      Fixed.advanceInput,List.append_assoc,bytes_length] at marker

theorem query_advance (x : Public) (c s : State) (p : Nat → Bytes)
    (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 72) :
    producingInput x c p n s = Fixed.advanceInput s := by
  simp [producingInput,show n ≠ 0 by omega,show n ≠ 1 by omega,
    show n ≠ 55 by omega,show ¬ n ≤ 54 by omega,show ¬ n ≤ 64 by omega,
    show ¬ (73 ≤ n ∧ n % 2 = 1) by omega]

theorem linear_predecessor (x : Public) (L : List (Bytes × State))
    (c : State) (p : Nat → Bytes) (n k : Nat) (t : State)
    (nonzero : n ≠ 0) (notResume : n ≠ 73) (chain : ChainAt x L c p n k t) :
    ∃ j s, ChainAt x L c p (n-1) j s ∧ L[k]? = some (producingInput x c p n s,t) := by
  cases chain with
  | start j s read => contradiction
  | step n j k s t prior earlier bound read =>
    exact ⟨j,s,by simpa using prior,read⟩
  | resume32 n j k s t prior selected earlier read => contradiction

/-- All eight possible Q22 squeezes, against every honest challenge phase.
No assumption of phase equality, identical prefixes or queried is made. -/
theorem query_binding {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (L R : List (Bytes × State))
    (leftMem : ∀ a ∈ L, a ∈ v.1) (rightMem : ∀ a ∈ R, a ∈ v.1)
    (c1 c2 : State) (p q : Nat → Bytes) (d j k n : Nat) (s t : State)
    (hd : d ≤ 7) (leftChain : ChainAt x L c1 p (64+d) j s)
    (rightChain : ChainAt y R c2 q n k t)
    (phase : ChallengePhase n) (same : Fixed.challengeInput s = Fixed.challengeInput t) :
    x = y ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr coll
  induction d generalizing j k n s t with
  | zero =>
    exact first_query_binding iv Q H v consistent budget x y L R
      leftMem rightMem c1 c2 p q j k n s t leftChain rightChain phase same
  | succ d ih =>
    have states : s = t := by
      have take := congrArg (fun a : Bytes => a.take 32) same
      simp [Fixed.challengeInput,bytes_length] at take
      exact List.ofFn_injective take
    obtain ⟨a,u,prior,read⟩ := linear_predecessor x L c1 p (64+(d+1)) j s
      (by omega) (by omega) leftChain
    have endEq (addr : Bytes) (w : State) (readR : (addr,w) ∈ R)
        (st : s = w) : Fixed.advanceInput u = addr := by
      have va : s = H (producingInput x c1 p (64+(d+1)) u) :=
        consistent _ (leftMem _ (List.mem_of_getElem? read))
      have vb : w = H addr := consistent _ (rightMem _ readR)
      have eq := (Round50.recorded_equal_or_collision iv Q H v consistent budget
        _ _ (by simpa [va,Nat.add_assoc] using leftMem _ (List.mem_of_getElem? read))
        (by simpa [vb] using rightMem _ readR) (va.symm.trans (st.trans vb))).resolve_right coll
      rwa [query_advance x c1 u p _ (by omega) (by omega)] at eq
    have rightInput : ∃ w, (producingInput y c2 q n w,t) ∈ R := by
      cases rightChain with
      | start k t readR => simp [ChallengePhase] at phase
      | step m a b w t priorR earlierR boundR readR =>
        exact ⟨w,List.mem_of_getElem? readR⟩
      | resume32 m a b w t priorR selectedR earlierR readR =>
        exact ⟨w,List.mem_of_getElem? readR⟩
    obtain ⟨w,hit⟩ := rightInput
    have limits := phase_advance y c2 u w q n phase (endEq _ t hit states)
    obtain ⟨b,w,priorR,readR⟩ := linear_predecessor y R c2 q n k t
      (by omega) (by omega) rightChain
    have eq := endEq _ t (List.mem_of_getElem? readR) states
    rw [query_advance y c2 w q n limits.1 (by omega)] at eq
    have prev : u = w := by
      have take := congrArg (fun a : Bytes => a.take 32) eq
      simp [Fixed.advanceInput,bytes_length] at take
      exact List.ofFn_injective take
    have previousPhase : ChallengePhase (n-1) := by
      unfold ChallengePhase
      by_cases h : n-1 = 64
      · rw [h]; omega
      · omega
    apply ih a b (n-1) u w (by omega) _ priorR previousPhase (congrArg Fixed.challengeInput prev)
    rw [show 64+(d+1)-1 = 64+d by omega] at prior
    exact prior

#print axioms phase64
#print axioms first_query_binding
#print axioms phase_advance
#print axioms query_advance
#print axioms linear_predecessor
#print axioms query_binding
end AspisRR.Round77
end
