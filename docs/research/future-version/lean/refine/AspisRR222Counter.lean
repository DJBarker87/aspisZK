import AspisRR222Accept

/-! Round 222, item 1, part E: the shape premise cannot be dropped.

For the submitted proof whose every message is the empty `payload`, the row-0 message has the wrong
constructor: the sampler's totalisation branch reads one squeeze at the initial state and returns
that state, so the absorb read of row 1 starts at the bare initial state, not at a state reached by
a chain from the initial frame.  For every decoder, stored bytes, public data and oracle the row
part of the verifier's log is then not classified, for any root and any payload function.  The
unconditional wording of item 1 is therefore false; `verifier_rows_chained` (premise `RowShape`) and
`accepted_verifier_chained` (premise: the decision accepts, which implies `RowShape`) are the
corrected forms. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round222
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Round77

theorem not_chain_at_one (x : AspisRR.Public) (V : List (Bytes × State)) (root : State)
    (pl : Nat → Bytes) (s0 w : State) (a1 : Bytes) (u1 : State)
    (h0 : V[0]? = some (Fixed.challengeInput s0, w)) (h1 : V[1]? = some (a1, u1))
    (hlen : a1.length < 74) :
    ∀ (n : Nat) (u : State), ¬ ChainAt x V root pl n 1 u := by
  have key : ∀ j, j = 1 → ∀ n u, ChainAt x V root pl n j u → False := by
    intro j hj n u c
    cases c with
    | start j s read =>
      subst hj
      rw [h1] at read
      have := congrArg Prod.fst (Option.some.inj read)
      simp only at this
      rw [this] at hlen
      simp [Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit,
        RawTranscriptFrameBytes.semanticDomain, RawTranscriptFrameBytes.lengthBytes, bytes_length] at hlen
      all_goals omega
    | step n j' k s t prior earlier bound read =>
      subst hj
      have : j' = 0 := by omega
      subst this
      obtain ⟨s'', hr⟩ := chain_read prior
      rw [h0] at hr
      have := congrArg Prod.fst (Option.some.inj hr)
      exact producing_ne_challenge x root s'' s0 pl n this.symm
    | resume32 n j' k s t prior selected earlier read =>
      subst hj
      have : j' = 0 := by omega
      subst this
      obtain ⟨s'', hr⟩ := chain_read prior
      rw [h0] at hr
      have := congrArg Prod.fst (Option.some.inj hr)
      exact producing_ne_challenge x root s'' s0 pl n this.symm
  intro n u c
  exact key 1 rfl n u c

/-- Every message the empty payload: row 0 has the wrong constructor. -/
def badProof : LiteralByteProtocol.Proof :=
  fun _ => LiteralTranscript.Message.payload ⟨[], Nat.zero_le _⟩

section Counter
variable (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
  (pub : LiteralTranscript.Public)

theorem VL_two (n : Nat) (hn : 2 ≤ n) : ∃ T : List (Bytes × State),
    VL D stored H pub badProof n = RL D stored H pub badProof 0 ++ RL D stored H pub badProof 1 ++ T := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨[], by rw [VL_succ, VL_succ]; simp [VL]⟩
  | succ n hn ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨T ++ RL D stored H pub badProof n, by rw [VL_succ, hT]; simp⟩

theorem bad_msg (i : Nat) (hi : i ≠ 33) :
    LiteralTranscript.erase (MS D stored H pub badProof i) =
      .payload ⟨[], Nat.zero_le _⟩ := by
  have : MS D stored H pub badProof i = badProof i :=
    AspisR33.message_off33 D _ stored badProof i _ hi
  rw [this]
  rfl

theorem bad_first_reads :
    ∃ (w u1 : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored badProof 40 0 ⟨pub, []⟩)).1[0]? =
        some (Fixed.challengeInput AspisRefine.Operations.p.iv, w) ∧
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored badProof 40 0 ⟨pub, []⟩)).1[1]? =
        some (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 [], u1) := by
  have hm0 := bad_msg D stored H pub 0 (by omega)
  have hm1 := bad_msg D stored H pub 1 (by omega)
  have r0 : RL D stored H pub badProof 0 =
      [(squeeze (bytes AspisRefine.Operations.p.iv),
        H (squeeze (bytes AspisRefine.Operations.p.iv)))] := by
    rw [RL_eq_row]
    simp [AspisRefine.Operations.row, hm0, eval]
  have s1 : SS D stored H pub badProof 1 = AspisRefine.Operations.p.iv := by
    rw [SS_succ]
    simp [AspisRefine.Operations.row, hm0, eval]
  have r1 := (row_plain_log H 0 (by omega) (by omega) (TP D stored H pub badProof 1)
    (MS D stored H pub badProof 1) ⟨[], Nat.zero_le _⟩ hm1).1
  have r1' : RL D stored H pub badProof 1 =
      (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 [],
        H (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 [])) ::
      [(squeeze (bytes (H (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 []))),
          H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 []))))),
       (advance (bytes (H (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 []))),
          H (advance (bytes (H (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 []))))) ] := by
    rw [RL_eq_row]
    have := r1
    rw [show UnifiedSampler.stateOf AspisRefine.Operations.p
      (LiteralTranscript.erasePrefix (TP D stored H pub badProof 1)) = AspisRefine.Operations.p.iv from s1] at this
    exact this
  obtain ⟨T, hT⟩ := VL_two D stored H pub 40 (by omega)
  rw [rows_log_eq, hT, r0, r1']
  refine ⟨H (squeeze (bytes AspisRefine.Operations.p.iv)),
    H (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 []), ?_, ?_⟩
  · simp [Fixed.challengeInput, squeeze]
  · simp

/-- The unconditional form of item 1 is false: with all-payload messages, no root and no payload
function classify the row reads of the verifier's log. -/
theorem unconditional_false :
    ¬ ∃ (root : State) (pl : Nat → Bytes),
      ∀ i a u, (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored badProof 40 0 ⟨pub, []⟩)).1[i]? = some (a,u) →
        RowRead pub (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored badProof 40 0 ⟨pub, []⟩)).1 root pl i a u := by
  rintro ⟨root, pl, h⟩
  obtain ⟨w, u1, h0, h1⟩ := bad_first_reads D stored H pub
  have hlen : (RawTranscriptFrameBytes.absorb AspisRefine.Operations.p.iv 1 []).length < 74 := by
    simp [RawTranscriptFrameBytes.absorb, bytes_length]
  rcases h 1 _ u1 h1 with ⟨n, hn, c⟩ | ⟨s, n, j, ha, hp, hj, c⟩
  · exact not_chain_at_one pub _ root pl _ w _ u1 h0 h1 hlen n u1 c
  · have := congrArg List.length ha
    simp [RawTranscriptFrameBytes.absorb, Fixed.challengeInput, bytes_length] at this
end Counter

#print axioms not_chain_at_one
#print axioms unconditional_false
end AspisRR.Round222
end
