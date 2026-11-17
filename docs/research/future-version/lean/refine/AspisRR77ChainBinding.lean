import AspisRR77ChainedGuard

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1

/-- Only byte framing is used. The two predecessor readers are already in
Coll's pred family (leading duplex state and trailing reseed state). -/
theorem producing_predecessor (x y : Public) (c1 c2 s t : State)
    (p q : Nat → Bytes) (n : Nat) (hn : n ≠ 0)
    (eq : producingInput x c1 p n s = producingInput y c2 q n t) : s = t := by
  by_cases reseed : n = 55
  · subst n
    have e := congrArg BinRawByteCollisionTargets.trailing eq
    simp only [producingInput, show (55:Nat) ≠ 0 by omega,
      show (55:Nat) ≠ 1 by omega,if_false,if_true,
      RawTranscriptFrameBytes.reseed,BinRawByteCollisionTargets.trailing_frame] at e
    exact Option.some.inj e
  · have e := congrArg (fun a : Bytes => a.take 32) eq
    simp only [producingInput,if_neg hn,if_neg reseed] at e
    split_ifs at e <;>
      simp [RawTranscriptFrameBytes.rowZero,RawTranscriptFrameBytes.absorb,
        Fixed.openingAbsorbAddress,Fixed.advanceInput,List.append_assoc,
        List.take_append,bytes_length] at e <;>
      exact List.ofFn_injective e

theorem reseed_tag (x y : Public) (c1 c2 s t : State) (p q : Nat → Bytes)
    (eq : producingInput x c1 p 55 s = producingInput y c2 q 55 t) : x.tag = y.tag := by
  have e := congrArg (fun a : Bytes => a[29]?) eq
  simpa [producingInput,RawTranscriptFrameBytes.reseed,RawTranscriptFrameBytes.openingDomain] using e

theorem start_public (x y : Public) (a b : State)
    (eq : Fixed.semanticStartAddress x a = Fixed.semanticStartAddress y b) :
    x.pubBytes = y.pubBytes := by
  have len := congrArg List.length eq
  have domain : RawTranscriptFrameBytes.semanticDomain.length = 38 := rfl
  have lengthBytes (n : Nat) : (RawTranscriptFrameBytes.lengthBytes n).length = 4 := by
    simp [RawTranscriptFrameBytes.lengthBytes]
  simp only [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
    List.length_append,List.length_singleton,bytes_length,domain,lengthBytes] at len
  have sameLen : x.pubBytes.length = y.pubBytes.length := by omega
  have e := congrArg (fun a : Bytes => (a.drop 43).take x.pubBytes.length) eq
  have preLength (z : Public) :
      (RawTranscriptFrameBytes.semanticDomain ++ [0] ++
        RawTranscriptFrameBytes.lengthBytes z.pubBytes.length).length = 43 := by
    simp [List.length_append,domain,lengthBytes]
  simp only [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
    List.append_assoc] at e
  change (((RawTranscriptFrameBytes.semanticDomain ++ [0] ++
    RawTranscriptFrameBytes.lengthBytes x.pubBytes.length) ++ (x.pubBytes ++ bytes a)).drop 43).take _ =
    (((RawTranscriptFrameBytes.semanticDomain ++ [0] ++
    RawTranscriptFrameBytes.lengthBytes y.pubBytes.length) ++ (y.pubBytes ++ bytes b)).drop 43).take _ at e
  have dropPre (z : Public) (tail : Bytes) :
      ((RawTranscriptFrameBytes.semanticDomain ++ [0] ++
        RawTranscriptFrameBytes.lengthBytes z.pubBytes.length) ++ tail).drop 43 = tail := by
    rw [← preLength z,List.drop_left]
  rw [dropPre x,dropPre y] at e
  simpa [List.take_append,sameLen] using e

/-- Comparing equally phased producing chains uses the actual containing
log and the unchanged Coll event. In particular it recovers the statement's
public bytes and, after row 26, its tag. -/
theorem chain_binding {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (L R : List (Bytes × State))
    (leftMem : ∀ a ∈ L, a ∈ v.1) (rightMem : ∀ a ∈ R, a ∈ v.1)
    (c1 c2 : State) (p q : Nat → Bytes) (n j k : Nat) (s t : State)
    (hn : n ≤ 64) (leftChain : ChainAt x L c1 p n j s)
    (rightChain : ChainAt y R c2 q n k t) (same : s = t) :
    (x.pubBytes = y.pubBytes ∧ (55 ≤ n → x.tag = y.tag)) ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr coll
  left
  have inject (a b : Bytes) (u w : State)
      (ha : (a,u) ∈ L) (hb : (b,w) ∈ R) (eq : u = w) : a = b := by
    have va : u = H a := consistent (a,u) (leftMem _ ha)
    have vb : w = H b := consistent (b,w) (rightMem _ hb)
    have ea : (a,H a) ∈ v.1 := by simpa [va] using leftMem _ ha
    have eb : (b,H b) ∈ v.1 := by simpa [vb] using rightMem _ hb
    exact (Round50.recorded_equal_or_collision iv Q H v consistent budget
      a b ea eb (va.symm.trans (eq.trans vb))).resolve_right coll
  induction leftChain generalizing k t with
  | start j s read =>
    cases rightChain with
    | start k t other =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? other) same
      exact ⟨start_public x y c1 c2 eq,by omega⟩
  | step n j a s u prior earlier bound read ih =>
    cases rightChain with
    | step n k b t w other earlierR boundR readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      have prev := producing_predecessor x y c1 c2 s t p q (n+1) (by omega) eq
      have past := ih (by omega) k t other prev
      refine ⟨past.1,?_⟩
      intro hn
      by_cases atTag : n+1 = 55
      · rw [atTag] at eq
        exact reseed_tag x y c1 c2 s t p q eq
      · exact past.2 (by omega)
    | resume32 n k b t w other selectedR earlierR readR => omega
  | resume32 n j k s t prior selected earlier read ih => omega

#print axioms producing_predecessor
#print axioms reseed_tag
#print axioms start_public
#print axioms chain_binding
end AspisRR.Round77
end
