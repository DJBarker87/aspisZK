import AspisCampaignExtraction
import AspisCampaignPositions
import AspisR33CleanJoin

/-! Exact replay of a campaign snapshot in the clean single-item experiment.
These are model transport lemmas; no probability or source refinement is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4

/-- Erased input equality preserves the full causal verifier, including its
terminal oracle calls. This also covers malformed inputs and rejection. -/
theorem verifier_erasure (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (pub : LiteralTranscript.Public)
    (pf pf' : LiteralByteProtocol.Proof)
    (same : ∀ i, LiteralTranscript.erase (pf' i) = LiteralTranscript.erase (pf i)) :
    AspisR33.Decision.verifier D stored d pub pf' =
      AspisR33.Decision.verifier D stored d pub pf := by
  have aux (k i : Nat) (P Q : LiteralTranscript.Prefix)
      (hp : LiteralTranscript.erasePrefix P = LiteralTranscript.erasePrefix Q) :
      bind (AspisR33.rowsR33 (AspisR33.pr D) stored pf' k i P)
        (fun R => d (LiteralTranscript.erasePrefix R) (LiteralTranscript.erase (pf' 40))) =
      bind (AspisR33.rowsR33 (AspisR33.pr D) stored pf k i Q)
        (fun R => d (LiteralTranscript.erasePrefix R) (LiteralTranscript.erase (pf 40))) := by
    induction k generalizing i P Q with
    | zero => simp only [AspisR33.rowsR33, AspisV8R19.OracleProgramOps.bind, hp, same]
    | succ k ih =>
      have hm : LiteralTranscript.erase ((AspisR33.pr D).msg stored pf' i P) =
          LiteralTranscript.erase ((AspisR33.pr D).msg stored pf i Q) := by
        by_cases hi : i = 33
        · simp only [AspisR33.pr, AspisR33.protocolR33, hi, if_true]
          simp only [AspisR33.derived33, AspisR33.read33_erasure stored P Q hp]
        · simpa only [AspisR33.pr, AspisR33.protocolR33, if_neg hi] using same i
      have hs : LiteralByteSampler.samp i P ((AspisR33.pr D).msg stored pf' i P) =
          LiteralByteSampler.samp i Q ((AspisR33.pr D).msg stored pf i Q) := by
        unfold LiteralByteSampler.samp LiteralTranscript.samp
        rw [hp, hm]
      simp only [AspisR33.rowsR33, AspisR33.program_bind_assoc]
      change bind (LiteralByteSampler.samp i P _).toProgram _ =
        bind (LiteralByteSampler.samp i Q _).toProgram _
      rw [hs]
      congr 1
      funext c
      apply ih
      rw [LiteralTranscript.erasePrefix_ext, LiteralTranscript.erasePrefix_ext, hp, hm]
  exact aux 40 0 _ _ rfl

theorem verifier_canon (D : LiteralByteProtocol.Decoder) (input : Input) :
    AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (canonInput input) =
      AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input :=
  verifier_erasure D input.stored _ input.statement input.proof _
    (R16CanonReduction.erase_proof input.proof)

theorem prefixProgram_length (pre : List (Bytes × State)) (input : Input)
    (H : Bytes → State) : (eval H (prefixProgram pre input)).1.length = pre.length := by
  induction pre with
  | nil => rfl
  | cons cell rest ih => simpa only [prefixProgram, eval, List.length_cons] using congrArg Nat.succ ih

theorem prefixProgram_eval (pre : List (Bytes × State)) (input : Input)
    (H : Bytes → State) (consistent : ∀ q ∈ pre, q.2 = H q.1) :
    eval H (prefixProgram pre input) = (pre, input) := by
  induction pre with
  | nil => rfl
  | cons cell rest ih =>
      have hc := consistent cell (List.mem_cons_self ..)
      have ht := ih (fun q hq => consistent q (List.mem_cons_of_mem _ hq))
      simp only [prefixProgram, eval, ht, ← hc]

theorem submission_consistent (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    ∀ q ∈ erase item.before ++ item.reads, q.2 = H q.1 := by
  obtain ⟨tail, pos, _⟩ := submission_position D s H [] item mem
  have logeq := run_log D s H []
  simp only [List.map_nil, List.nil_append] at logeq
  rw [logeq] at pos
  intro q hq
  apply FS.eval_consistent H (run D s []) q
  rw [pos]
  exact List.mem_append_left _ hq

/-- The reconstructed experiment repeats the verifier trace for enrichment;
the replay issues no additional distinct addresses. -/
theorem snapshot_trace (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    (eval H (AspisR33.exp D (prefixProgram (erase item.before) item.input))).1 =
      (erase item.before ++ item.reads) ++ item.reads := by
  have hc := submission_consistent D s H item mem
  have he := prefixProgram_eval (erase item.before) item.input H
    (fun q hq => hc q (List.mem_append_left _ hq))
  obtain ⟨_, _, hv⟩ := submission_position D s H [] item mem
  simp only [AspisR33.exp, AspisR33.HitMass.projected, eval_bind, eval, List.append_nil,
    AspisR33.HitMass.annotated, AspisR33.HitMass.recorded_eval,
    AspisR33.HitMass.original_eval, canon_eval, he, verifier_canon, ← hv]

theorem snapshot_eval (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    extractionView D item =
      eval H (AspisR33.exp D (prefixProgram (erase item.before) item.input)) := by
  apply OracleProgramReplay.eval_oracleOf H _ _ (submission_consistent D s H item mem)
  intro a ha
  rw [snapshot_trace D s H item mem, List.map_append, List.map_append,
    List.mem_append, List.mem_append] at ha
  rw [List.map_append]
  rcases ha with (ha | ha) | ha
  · exact List.mem_append_left _ ha
  · exact List.mem_append_right _ ha
  · exact List.mem_append_right _ ha

theorem snapshot_verdict (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    (extractionView D item).2.2 = item.verdict := by
  rw [snapshot_eval D s H item mem, AspisR33.CleanFacts.accepts_eq,
    AspisR33.HitMass.original_eval, canon_eval]
  have hc := submission_consistent D s H item mem
  rw [prefixProgram_eval _ _ H (fun q hq => hc q (List.mem_append_left _ hq)), verifier_canon]
  exact (congrArg Prod.snd (submission_position D s H [] item mem).choose_spec.2).symm

#check @snapshot_eval
#check @snapshot_verdict
#print axioms verifier_erasure
#print axioms verifier_canon
#print axioms prefixProgram_length
#print axioms prefixProgram_eval
#print axioms submission_consistent
#print axioms snapshot_trace
#print axioms snapshot_eval
#print axioms snapshot_verdict
end AspisCampaign
end
