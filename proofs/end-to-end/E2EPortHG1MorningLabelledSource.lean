import E2EPortHG1MorningLabelledCoupling
import OracleProgramReplay

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine AspisRefine.Stage2
open AspisE2E.PortH.G1.ReplyCut

private theorem eval_reads_consistent {I A O : Type} (H : I → A) (p : Program I A O) :
    ∀ query ∈ (eval H p).1, query.2 = H query.1 := by
  induction p with
  | done result => simp only [eval, List.not_mem_nil, false_implies, imp_true_iff]
  | ask address next ih =>
    intro query mem
    rcases List.mem_cons.mp mem with first | later
    · subst query
      rfl
    · exact ih (H address) query later

theorem submission_log_consistent {I A C F : Type} [DecidableEq I]
    (V : C → Program I A Bool) (label : Decorate I A C F) (adv : Driver I A C F)
    (H : I → A) (n : Nat) (initial : History I A C F)
    (consistent : ∀ query ∈ initial.full, query.2 = H query.1)
    (r : Record I A C F) (inModel : r ∈ (eval H (simulate V label adv n initial)).2) :
    ∀ query ∈ r.log, query.2 = H query.1 := by
  induction n generalizing initial with
  | zero => exact False.elim (List.not_mem_nil inModel)
  | succ n ih =>
    simp only [simulate, eval_bind, eval_modelStep, eval] at inModel
    have nextCons : ∀ q ∈ initial.full ++
        (eval H (adv initial.own initial.feedback)).1 ++
        (eval H (V (eval H (adv initial.own initial.feedback)).2)).1, q.2 = H q.1 := by
      intro q mem
      simp only [List.mem_append] at mem
      rcases mem with (old | own) | model
      · exact consistent q old
      · exact eval_reads_consistent H _ q own
      · exact eval_reads_consistent H _ q model
    rcases List.mem_cons.mp inModel with head | later
    · subst r
      exact nextCons
    · exact ih _ nextCons later

/-- Reconstruct a late symbol using the already charged model prefix.
The fallback on missing addresses is a fixed oracle completion, and
the label always has the same acceptance bit as the model verdict. -/
def sourceLabel (c : EntryContext) (log : Log Bytes State) (verdict : Bool) : FeedbackSymbol :=
  if verdict then 1 else
    let recovered := (eval (OracleProgramReplay.oracleOf log) (replayFeedbackProgram c)).2
    if recovered = 1 then 0 else recovered

theorem sourceLabel_bit (c : EntryContext) (log : Log Bytes State) (verdict : Bool) :
    decide (sourceLabel c log verdict = 1) = verdict := by
  cases verdict
  · unfold sourceLabel
    simp only [Bool.false_eq_true, ite_false]
    split <;> simp_all
  · simp [sourceLabel]

private theorem actual_symbol_verdict (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Oracle) (c : EntryContext) :
    decide (encodeFeedback (translatedFeedback H c) = 1) = rustVerdict H c := by
  simpa only [(sourceFeedbackProgram_exact H c).1] using
    sourceFeedbackProgram_verdict D d ContractAny H c

/-- Previously charged addresses suffice to recover the exact full
feedback without charging an additional read. Agreement of the actual
and model verdict is needed only to align the label's bit. -/
theorem sourceLabel_exact_of_covered
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State) (verdict : Bool)
    (consistent : ∀ query ∈ log, query.2 = H query.1)
    (sameBit : rustVerdict H c = verdict)
    (covered : ∀ address ∈ (eval H (replayFeedbackProgram c)).1.map Prod.fst,
      address ∈ log.map Prod.fst) :
    sourceLabel c log verdict = encodeFeedback (translatedFeedback H c) := by
  have bitEq := actual_symbol_verdict D d ContractAny H c
  cases verdict
  · have exactReads := OracleProgramReplay.eval_oracleOf H (replayFeedbackProgram c)
      log consistent covered
    have exactSymbol := congrArg Prod.snd exactReads
    rw [(replayFeedbackProgram_exact H c).1] at exactSymbol
    have notAccept : encodeFeedback (translatedFeedback H c) ≠ 1 := by
      rw [sameBit] at bitEq
      exact of_decide_eq_false bitEq
    simp only [sourceLabel, Bool.false_eq_true, ite_false, exactSymbol, ite_eq_right notAccept]
  · have accept : encodeFeedback (translatedFeedback H c) = 1 := by
      rw [sameBit] at bitEq
      exact of_decide_eq_true bitEq
    simp only [sourceLabel, ite_true, accept]

/-- Fixed early replies have no replay support. A same-verdict fork
in this completion strategy must instead be a late negative reply
with a realized source query absent from the original model prefix. -/
theorem sourceLabel_same_verdict_gap
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State) (verdict : Bool)
    (consistent : ∀ query ∈ log, query.2 = H query.1)
    (sameBit : rustVerdict H c = verdict)
    (gap : encodeFeedback (translatedFeedback H c) ≠ sourceLabel c log verdict) :
    verdict = false ∧ earlyFeedback c = none ∧
      ∃ address ∈ (eval H (replayFeedbackProgram c)).1.map Prod.fst, address ∉ log.map Prod.fst := by
  have bitEq := actual_symbol_verdict D d ContractAny H c
  have negative : verdict = false := by
    cases verdict
    · rfl
    · rw [sameBit] at bitEq
      exact False.elim (gap (by simp only [sourceLabel, ite_true, of_decide_eq_true bitEq]))
  have missing : ∃ address ∈ (eval H (replayFeedbackProgram c)).1.map Prod.fst,
      address ∉ log.map Prod.fst := by
    classical
    by_contra no
    have coverage : ∀ address ∈ (eval H (replayFeedbackProgram c)).1.map Prod.fst,
        address ∈ log.map Prod.fst := by
      intro a mem
      by_contra outside
      exact no ⟨a, mem, outside⟩
    exact gap (sourceLabel_exact_of_covered D d ContractAny H c log verdict consistent sameBit coverage).symm
  have late : earlyFeedback c = none := by
    cases choice : earlyFeedback c with
    | none => rfl
    | some _ =>
      obtain ⟨address, mem, _⟩ := missing
      simp only [replayFeedbackProgram, choice, eval, List.map_nil, List.not_mem_nil] at mem
  exact ⟨negative, late, missing⟩

/-- Exact first difference for a source campaign with symbolic feedback.
A same-verdict gap is now localized to a late negative reply with
uncovered source support. No wider own-read budget is used. -/
theorem source_event_or_verdict_or_missing
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (V : EntryContext → Program Bytes State Bool)
    (adv : Driver Bytes State EntryContext FeedbackSymbol)
    (H : Oracle) (n : Nat)
    (event : List (Submission Bytes State EntryContext Bool) → Prop)
    (hit : event ((shadow V (fun c => encodeFeedback (translatedFeedback H c))
      (fun symbol => decide (symbol = 1)) adv H n History.empty).map Record.verdict)) :
    let model := (eval H (simulate V sourceLabel adv n History.empty)).2
    event (model.map Record.verdict) ∨
      (∃ r ∈ model, rustVerdict H r.context ≠ r.reply.1) ∨
      ∃ r ∈ model, rustVerdict H r.context = false ∧ r.reply.1 = false ∧
        earlyFeedback r.context = none ∧
        ∃ address ∈ (eval H (replayFeedbackProgram r.context)).1.map Prod.fst,
          address ∉ r.log.map Prod.fst := by
  dsimp only
  rcases first_fork V sourceLabel (fun c => encodeFeedback (translatedFeedback H c))
    (fun symbol => decide (symbol = 1)) adv H n History.empty with same | ⟨r, mem, different⟩
  · exact Or.inl (same ▸ hit)
  · have verdict := actual_symbol_verdict D d ContractAny H r.context
    rw [verdict] at different
    rcases different with bitGap | ⟨sameBit, gap⟩
    · exact Or.inr (Or.inl ⟨r, mem, bitGap⟩)
    · have label : r.reply.2 = sourceLabel r.context r.log r.reply.1 := by
        -- Each retained record is produced by the same model step.
        clear hit sameBit gap verdict
        have atHistory : ∀ m (history : History Bytes State EntryContext FeedbackSymbol),
            r ∈ (eval H (simulate V sourceLabel adv m history)).2 →
              r.reply.2 = sourceLabel r.context r.log r.reply.1 := by
          intro m
          induction m with
          | zero => intro history hr; exact False.elim (List.not_mem_nil hr)
          | succ m ih =>
            intro history hr
            simp only [simulate, eval_bind, eval_modelStep, eval] at hr
            rcases List.mem_cons.mp hr with head | later
            · subst r
              rfl
            · exact ih _ later
        exact atHistory n _ mem
      have consistent := submission_log_consistent V sourceLabel adv H n History.empty
        (fun _ absent => False.elim (List.not_mem_nil absent)) r mem
      obtain ⟨negative, late, missing⟩ := sourceLabel_same_verdict_gap D d ContractAny H
        r.context r.log r.reply.1 consistent sameBit (fun equal => gap (equal.trans label.symm))
      exact Or.inr (Or.inr ⟨r, mem, sameBit.trans negative, negative, late, missing⟩)

#print axioms sourceLabel_bit
#print axioms sourceLabel_exact_of_covered
#print axioms sourceLabel_same_verdict_gap
#print axioms source_event_or_verdict_or_missing
end AspisE2E.PortH.G1.Labelled
