import AspisRRKS117Query
import AspisRRKSH3Order
import AspisRRKS108Frames

/-! The sampler exits identified in the actual accepted chain logs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS117
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14


open AspisRR.RoundKS115

abbrev frameAt (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (n : Nat) :=
  RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) n

theorem frameAt_early (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (hn : n < 33) : frameAt D P H n = frame D P H n := by
  unfold frameAt
  rw [WordRun.frameFromView_eq40 D P H n (by omega), AspisRec40.Frames.frame_eq]
  change (firstCell ((AspisRows40.Protocol.protocol D).chain H (input P H).statement
    (effectiveProof D (input P H).stored H (input P H).statement (input P H).proof) n)).getD [] = _
  rw [← chain_effective, chain_first33 D _ _ H _ _ n hn]
  unfold AspisRR.RoundKS115.frame
  rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D P H n (by omega)]
  rfl

/-- Parsing fixes erased certificate constructors for arbitrary submitted proofs. -/
theorem accepted_late_payload (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    FinalShape.LatePayload (input P H).proof := by
  obtain ⟨p, q, _, _, hp, _⟩ := AspisRR.RoundKS22.accepted_parts separatedNode D P H ha
  have cert := (parsedS _ _ p hp).2.2.2
  intro n hlo hhi
  obtain ⟨b, c, hc, _⟩ := cert (n-34) (by omega)
  rw [show 34 + (n-34) = n by omega] at hc
  change (LiteralTranscript.erasePrefix (transcriptR33 (pr D) (input P H).stored H
    (input P H).statement (input P H).proof 40)).rounds[n]? = _ at hc
  unfold LiteralTranscript.erasePrefix at hc
  rw [List.getElem?_map, transcript_index D _ H _ _ 40 n hhi] at hc
  have hm := congrArg Prod.fst (Option.some.inj hc)
  change LiteralTranscript.erase (effectiveMessage D (input P H).stored H
    (input P H).statement (input P H).proof n) = .payload b at hm
  rw [effectiveMessage_eq, effectiveProof_off33 D _ H _ _ n (by omega)] at hm
  exact ⟨b, hm⟩

theorem accepted_payloads (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (n : Nat) (hlo : 32 ≤ n) (hhi : n < 40) :
    ∃ b, LiteralTranscript.erase ((WordRun.Run40 D P H).2.1.2 n) = .payload b := by
  change ∃ b, LiteralTranscript.erase (effectiveProof D (input P H).stored H
    (input P H).statement (input P H).proof n) = .payload b
  by_cases early : n < 33
  · rw [effectiveProof_off33 D _ H _ _ n (by omega)]
    have valid := accepted_messages D P H ha n early
    cases eq : LiteralTranscript.erase ((input P H).proof n) with
    | initial r =>
      have hn : n = 32 := by omega
      subst n
      rw [eq] at valid
      cases valid
    | payload b => exact ⟨b, rfl⟩
  · exact FinalShape.effective_latePayload D _ H _ _ (accepted_late_payload D P H ha)
      n (by omega) hhi

/-- Extension of round 115 through row 32, with its unchanged premises. -/
theorem rows_before32 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (lo hi : Nat) (order : lo < hi) (bound : hi ≤ 32) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H lo) (frame D P H hi) := by
  by_cases early : hi ≤ 31
  · exact rows_before D P H iv Q ha budget clean lo hi order early
  · have eq : hi = 32 := by omega
    subst hi
    by_cases last : lo = 31
    · subst lo; exact query_before_rho D P H iv Q ha budget clean
    · exact before_trans _ (rows_before D P H iv Q ha budget clean lo 31 (by omega) (by omega))
        (query_before_rho D P H iv Q ha budget clean)

/-- Reuse the final adjacent-row theorem; payload shape follows from parsing. -/
theorem later_rows_before (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (lo hi : Nat) (hlo : 32 ≤ lo) (order : lo < hi) (bound : hi < 40) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frameAt D P H lo) (frameAt D P H hi) := by
  have step (n : Nat) (hn : 32 ≤ n) (hn40 : n+1 < 40) :
      Before (eval H (HitMass.original D (decision separatedNode) P)).1
        (frameAt D P H n) (frameAt D P H (n+1)) := by
    unfold frameAt
    rw [WordRun.frameFromView_eq40 D P H n (by omega),
      WordRun.frameFromView_eq40 D P H (n+1) (by omega)]
    exact AspisRR.RoundKSH3.final_adjacent D P H iv Q budget clean n hn hn40
      (accepted_payloads D P H ha n hn (by omega))
      (accepted_payloads D P H ha (n+1) (by omega) hn40)
  induction hi with
  | zero => omega
  | succ hi ih =>
    have last := step hi (by omega) bound
    by_cases eq : lo = hi
    · subst hi; exact last
    · exact before_trans _ (ih (by omega) (by omega)) last

theorem query_before_later (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (n : Nat) (hlo : 31 < n) (hhi : n < 40) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frameAt D P H 31) (frameAt D P H n) := by
  have first := query_before_rho D P H iv Q ha budget clean
  rw [← frameAt_early D P H 31 (by omega), ← frameAt_early D P H 32 (by omega)] at first
  by_cases eq : n = 32
  · subst n; exact first
  · exact before_trans _ first (later_rows_before D P H iv Q ha budget clean 32 n
      (by omega) (by omega) hhi)

theorem commitment_before_later (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (k : Fin 3) (n : Nat) (hlo : 31 ≤ n) (hhi : n < 40) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H (OraclePortReachedRootsC6.frameRow k)) (frameAt D P H n) := by
  have first := rows_before D P H iv Q ha budget clean
    (OraclePortReachedRootsC6.frameRow k) 31 (by fin_cases k <;> decide) (by omega)
  rw [← frameAt_early D P H 31 (by omega)] at first
  by_cases eq : n = 31
  · subst n; exact first
  · exact before_trans _ first (query_before_later D P H iv Q ha budget clean n (by omega) hhi)

#print axioms frameAt_early
#print axioms accepted_late_payload
#print axioms accepted_payloads
#print axioms rows_before32
#print axioms later_rows_before
#print axioms query_before_later
#print axioms commitment_before_later
end AspisRR.RoundKS117
end
