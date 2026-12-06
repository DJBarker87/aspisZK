import AspisRR222Verifier

/-! Round 222, item 1, part D: an accepted run has the shape `verifier_rows_chained` needs.

The terminal decision `AspisR33.dV_aspisR33` accepts only a prefix whose first 33 rounds satisfy the
schedule guard (row 0 `initial`, rows 1 to 32 `payload`), whose certificate rounds 34 to 39 are
payloads, and whose length is 40; row 33 is the derived message, a payload by definition.  So for
every accepted run `RowShape` holds; it is a consequence of acceptance, not a premise on the log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round222
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Round77

theorem dV_accept_details (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) (H : Bytes → State)
    (ha : (eval H (AspisR33.dV_aspisR33 stored tr m)).2 = true) :
    OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧ tr.rounds.length = 40 ∧
      ∃ p, AspisOneTx.parseReachedS stored tr = some p := by
  unfold AspisR33.dV_aspisR33 at ha
  split at ha
  · rename_i guard
    split at ha
    · rename_i p q hp hq
      exact ⟨guard.1, guard.2, p, hp⟩
    · simp [eval] at ha
  · simp [eval] at ha

section Rounds
variable (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
  (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)

theorem TP_len (n : Nat) : (TP D stored H pub pf n).rounds.length = n :=
  AspisR33.transcript_length _ _ _ _ _ _

theorem TP_rounds (n : Nat) : ∀ i, i < n →
    ∃ c, (TP D stored H pub pf n).rounds[i]? = some (MS D stored H pub pf i, c) := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    have e : (TP D stored H pub pf (n+1)).rounds =
        (TP D stored H pub pf n).rounds ++ [(MS D stored H pub pf n,
          (eval H ((AspisR33.pr D).samp n (TP D stored H pub pf n) (MS D stored H pub pf n)).toProgram).2)] := rfl
    have hl := TP_len D stored H pub pf n
    rw [e]
    by_cases hi : i < n
    · obtain ⟨c, hc⟩ := ih i hi
      refine ⟨c, ?_⟩
      rw [List.getElem?_append_left (by omega)]
      exact hc
    · have : i = n := by omega
      subst this
      refine ⟨(eval H ((AspisR33.pr D).samp i (TP D stored H pub pf i) (MS D stored H pub pf i)).toProgram).2, ?_⟩
      rw [List.getElem?_append_right (by omega), hl]
      simp

/-- The erased rounds of the final prefix carry the erased messages of the rows. -/
theorem TP_erased_rounds (i : Nat) (hi : i < 40) :
    ∃ c, (LiteralTranscript.erasePrefix (TP D stored H pub pf 40)).rounds[i]? =
      some (LiteralTranscript.erase (MS D stored H pub pf i), c) := by
  obtain ⟨c, hc⟩ := TP_rounds D stored H pub pf 40 i hi
  exact ⟨c, by simp [LiteralTranscript.erasePrefix, List.getElem?_map, hc]⟩

theorem derived33_payload (stored : Bytes) (P : LiteralTranscript.Prefix) :
    ∃ m, LiteralTranscript.erase (AspisR33.derived33 stored P) = .payload m := by
  unfold AspisR33.derived33
  split <;> exact ⟨_, rfl⟩

theorem accepted_rowShape
    (ha : (eval H (AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf)).2 = true) :
    RowShape D stored H pub pf := by
  have hfinal : (eval H (AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf)).2 =
      (eval H (AspisR33.dV_aspisR33 stored (LiteralTranscript.erasePrefix (TP D stored H pub pf 40))
        (LiteralTranscript.erase (pf 40)))).2 := by
    unfold AspisR33.Decision.verifier
    rw [eval_bind]
    have h := congrArg Prod.snd (AspisR33.rows_eval (AspisR33.pr D) stored H pub pf 40 0)
    change (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).2 =
      AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf (0 + 40) at h
    show (eval H (AspisR33.dV_aspisR33 stored (LiteralTranscript.erasePrefix
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).2)
      (LiteralTranscript.erase (pf 40)))).2 = _
    rw [h]
  rw [hfinal] at ha
  obtain ⟨guard, hlen, p, hp⟩ := dV_accept_details stored _ _ H ha
  obtain ⟨_, _, _, hcert⟩ := AspisOneTx.parsedS stored _ p hp
  obtain ⟨hlen33, hvalid⟩ := guard.2.1
  -- row validity of rows 0..32
  have valid (i : Nat) (hi : i < 33) :
      UnifiedSampler.messageValid i (LiteralTranscript.erase (MS D stored H pub pf i)) := by
    obtain ⟨c, hc⟩ := TP_erased_rounds D stored H pub pf i (by omega)
    apply hvalid i _ c
    simp only [AspisOneTx.take33]
    rw [List.getElem?_take_of_lt hi]
    exact hc
  refine ⟨?_, ?_⟩
  · have := valid 0 (by omega)
    cases hm : LiteralTranscript.erase (MS D stored H pub pf 0) with
    | initial root => exact ⟨root, rfl⟩
    | payload m => rw [hm] at this; exact this.elim
  · intro i h1 h40
    by_cases h33 : i < 33
    · have := valid i h33
      cases hm : LiteralTranscript.erase (MS D stored H pub pf i) with
      | initial root =>
        rw [hm] at this
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact this.elim
      | payload m => exact ⟨m, rfl⟩
    · by_cases e33 : i = 33
      · subst e33
        exact derived33_payload stored (TP D stored H pub pf 33)
      · obtain ⟨b, hb⟩ : ∃ b, i = 34 + b := ⟨i - 34, by omega⟩
        obtain ⟨msg, c, hmc, _⟩ := hcert b (by omega)
        obtain ⟨c', hc'⟩ := TP_erased_rounds D stored H pub pf i h40
        rw [hb] at hc'
        rw [hmc] at hc'
        have := Option.some.inj hc'
        have h1 := congrArg Prod.fst this
        exact ⟨msg, by rw [hb]; exact h1.symm⟩

/-- ITEM 1 for accepted runs.  If the terminal verifier accepts, its row reads are classified:
there is a first root `root` such that, with the framed message bytes as payloads and the public
data `pub`, every row read is a step of a `ChainAt` chain from the initial frame or a squeeze of a
state such a chain reaches at a challenge phase, and the same holds at the shifted indices when the
verifier's log follows any earlier log `before`.  No premise on the log. -/
theorem accepted_verifier_chained
    (ha : (eval H (AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf)).2 = true)
    (before : List (Bytes × State)) :
    ∃ root : State, ∃ T : List (Bytes × State),
      LiteralTranscript.erase (MS D stored H pub pf 0) = .initial root ∧
      (eval H (AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf)).1 =
        (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 ++ T ∧
      (∀ i a u, (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1[i]? = some (a,u) →
        RowRead pub (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 root
          (PL D stored H pub pf) i a u) ∧
      (∃ s, Reach pub (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 root
          (PL D stored H pub pf) 88 s) ∧
      LogTranscriptChained pub (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 ∧
      ∀ i a u, i < (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1.length →
        (before ++ (eval H (AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf)).1)[before.length + i]?
          = some (a,u) →
        RowRead pub (before ++ (eval H (AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf)).1) root
          (PL D stored H pub pf) (before.length + i) a u := by
  have shape := accepted_rowShape D stored H pub pf ha
  obtain ⟨root, h0, _, hC, hR, hL⟩ := verifier_rows_chained D stored H pub pf shape
  obtain ⟨root', T, h0', hV, hP⟩ := verifier_log_chained D stored H pub pf (AspisR33.dV_aspisR33 stored) before shape
  have hroot : root' = root := by
    have := h0'.symm.trans h0
    injection this
  subst hroot
  exact ⟨root', T, h0, hV, hC, hR, hL, hP⟩

#print axioms dV_accept_details
#print axioms derived33_payload
#print axioms TP_rounds
#print axioms accepted_rowShape
#print axioms accepted_verifier_chained
end Rounds
end AspisRR.Round222
end
