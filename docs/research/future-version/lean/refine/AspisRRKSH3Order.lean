import AspisRRKSH3Shape
import AspisRRKS112AdvanceLayout

/-! Ordinary final-row first-read order under the existing nodeC event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH3
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open RawCutWordsFromView (frame)

theorem original_prefix_split (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (HitMass.original D (decision node) P)).1 =
      (WordRun.Run40 D P H).1 ++ tail := by
  rw [HitMass.original_eval]
  change ∃ tail, (eval H P).1 ++
    (eval H (Decision.verifier D (input P H).stored
      (decision node (input P H).stored) (input P H).statement (input P H).proof)).1 = _
  rw [Decision.verifier, eval_bind]
  simp only [eval, List.append_nil]
  exact ⟨_, (List.append_assoc ..).symm⟩

theorem prefix_state_before (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable tr)
    (a b : Bytes) (ha : Read tr a) (hb : Read tr b)
    (prefix : b.take 32 = bytes (H a)) : Before tr a b := by
  apply AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget
    H tr Q consistent budget clean 4 a b ha hb
  change BinRawByteCollisionTargets.fixed 0 b = some (H a)
  exact BinRawByteCollisionTargets.prefix_of_take b (H a) prefix

theorem final_adjacent (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (n : Nat) (hlo : 32 ≤ n) (hhi : n + 1 < 40)
    (here : ∃ b, LiteralTranscript.erase ((WordRun.Run40 D P H).2.1.2 n) = .payload b)
    (next : ∃ b, LiteralTranscript.erase ((WordRun.Run40 D P H).2.1.2 (n+1)) = .payload b) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D H (WordRun.Run40 D P H).2.1.1 (WordRun.Run40 D P H).2.1.2 n)
      (frame D H (WordRun.Run40 D P H).2.1.1 (WordRun.Run40 D P H).2.1.2 (n+1)) := by
  obtain ⟨tail, split⟩ := original_prefix_split separatedNode D P H
  have liftRead (a : Bytes) (h : Read (WordRun.Run40 D P H).1 a) :
      Read (eval H (HitMass.original D (decision separatedNode) P)).1 a := by
    rw [split]
    exact List.mem_append_left _ h
  have readHere := liftRead _ (WordRun.frame_read40 D P H n (by omega))
  have readNext := liftRead _ (WordRun.frame_read40 D P H (n+1) hhi)
  have readAdv := liftRead _ (FinalWords.advance_read40 D P H
    (i := n) (by omega) (by omega) (by omega) (by omega) here)
  have step1 := prefix_state_before iv H _ Q (FS.eval_consistent H _) budget clean
    _ _ readHere readAdv (toBytes_advanceA SelectedTranscriptParams.params _)
  have prefix := AspisRec40.FinalWords.next_prefix D H
    (WordRun.Run40 D P H).2.1.1 (WordRun.Run40 D P H).2.1.2
    (j := n+1) (by omega) next
  rw [AspisRec40.FinalWords.next_state D H _ _
    (i := n) (by omega) (by omega) (by omega) here] at prefix
  have step2 := prefix_state_before iv H _ Q (FS.eval_consistent H _) budget clean
    _ _ readAdv readNext prefix
  exact before_trans _ step1 step2

theorem accepted_final_order (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    ∀ lo hi, 32 ≤ lo → lo < hi → hi < 40 →
    Before (eval H (HitMass.original D (decision separatedNode) (canon P))).1
      (frame D H (WordRun.Run40 D (canon P) H).2.1.1 (WordRun.Run40 D (canon P) H).2.1.2 lo)
      (frame D H (WordRun.Run40 D (canon P) H).2.1.1 (WordRun.Run40 D (canon P) H).2.1.2 hi) := by
  have shape := accepted_final_shape D P H iv Q accepted budget clean collision
  dsimp only at shape
  have payload (j : Nat) (hj : 32 ≤ j) (hj40 : j < 40) :
      ∃ b, LiteralTranscript.erase ((WordRun.Run40 D (canon P) H).2.1.2 j) = .payload b := by
    by_cases early : j < 33
    · change ∃ b, LiteralTranscript.erase
        (effectiveProof D (input (canon P) H).stored H (input (canon P) H).statement
          (input (canon P) H).proof j) = .payload b
      rw [effectiveProof_off33 D _ H _ _ j (by omega)]
      exact AspisRec40.FinalWords.payload_of_valid (by omega) _ (shape.2.1.1 j early)
    · have messages := accepted_final_messages D P H iv Q accepted budget clean collision
      dsimp only at messages
      obtain ⟨b, hb⟩ := messages j (by omega) hj40
      dsimp only [OraclePortStoredExperimentC4.enrich] at hb
      rw [FinalDecoding.message_enriched] at hb
      cases hm : effectiveMessage D (input (canon P) H).stored H
          (input (canon P) H).statement (input (canon P) H).proof j <;>
        simp only [hm, CanonicalCutEnrichedTranscript.enrichMessage] at hb
      exact ⟨_, rfl⟩
  intro lo hi hlo hlt hhi
  induction hi with
  | zero => omega
  | succ hi ih =>
    have step := final_adjacent D (canon P) H iv Q budget clean hi (by omega) hhi
      (payload hi (by omega) (by omega)) (payload (hi+1) (by omega) hhi)
    by_cases eq : lo = hi
    · subst hi; exact step
    · exact before_trans _ (ih (by omega) (by omega)) step

#print axioms original_prefix_split
#print axioms prefix_state_before
#print axioms final_adjacent
#print axioms accepted_final_order
end AspisRR.RoundKSH3
end
