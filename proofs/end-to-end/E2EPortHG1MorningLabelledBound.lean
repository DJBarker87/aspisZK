import E2EPortHG1MorningLabelledVerdict

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open FS FS2 AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustFinal AspisBlitzRustBad
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisE2E.PortH.G1.ReplyCut

attribute [local instance] Classical.propDecidable

private theorem simulation_read_bound {I A C F : Type} [DecidableEq I]
    (V : C → Program I A Bool) (label : Decorate I A C F) (adv : Driver I A C F)
    (H : I → A) (limit : Nat) (bounded : ∀ c, (eval H (V c)).1.length ≤ limit)
    (n : Nat) (initial : History I A C F) :
    (eval H (simulate V label adv n initial)).1.length ≤ ownReads V label adv H n initial + n*limit := by
  induction n generalizing initial with
  | zero => simp only [simulate, ownReads, eval, List.length_nil, Nat.zero_mul, Nat.add_zero, le_refl]
  | succ n ih =>
    let s := eval H (modelStep V label adv initial)
    have next := ih s.2.2
    have first := bounded (eval H (adv initial.own initial.feedback)).2
    simp only [simulate, eval_bind, eval, List.append_nil, ownReads, List.length_append]
    rw [show (eval H (modelStep V label adv initial)).1 =
      (eval H (adv initial.own initial.feedback)).1 ++
        (eval H (V (eval H (adv initial.own initial.feedback)).2)).1 from congrArg Prod.fst
          (eval_modelStep V label adv H initial)]
    simp only [List.length_append]
    dsimp only [s] at next
    rw [Nat.succ_mul]
    omega

private theorem submission_prefix {I A C F : Type} [DecidableEq I]
    (V : C → Program I A Bool) (label : Decorate I A C F) (adv : Driver I A C F)
    (H : I → A) (n : Nat) (initial : History I A C F) (r : Record I A C F)
    (member : r ∈ (eval H (simulate V label adv n initial)).2) :
    ∃ rest, initial.full ++ (eval H (simulate V label adv n initial)).1 = r.log ++ rest := by
  induction n generalizing initial with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ n ih =>
    simp only [simulate, eval_bind, eval, List.append_nil, eval_modelStep] at member ⊢
    rcases List.mem_cons.mp member with first | later
    · subst r
      exact ⟨_, by simp only [List.append_assoc]; rfl⟩
    · obtain ⟨tail, history⟩ := ih _ later
      exact ⟨tail, by simpa only [History.append, List.append_assoc] using history⟩

/-- One collision charge for the whole original model log. Decorating
the feedback does not widen the verifier or own query allowance. -/
theorem labelled_shared_collision_mass {C F : Type}
    (V : C → Program Bytes State Bool) (label : Decorate Bytes State C F)
    (adv : Driver Bytes State C F) (k Q R : Nat) (iv : State)
    (bound : ∀ (H : Oracle) c, (eval H (V c)).1.length ≤ R)
    (budget : ∀ H : Oracle, ownReads V label adv H k History.empty ≤ Q) :
    lazyMean (simulate V label adv k History.empty) emptyTable
      (fun v => indicator (prefixCollision iv (Q+k*R) v.2)) ≤
      BinCombinedMerkleCollision.kappa (Q+k*R) := by
  apply le_trans (AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ ?_)
    (BinCombinedMerkleCollision.mass iv (Q+k*R) (simulate V label adv k History.empty) ?_)
  · intro H
    apply indicator_mono
    rintro ⟨r, member, hit⟩
    obtain ⟨tail, whole⟩ := submission_prefix V label adv H k History.empty r member
    change [] ++ (eval H (simulate V label adv k History.empty)).1 = r.log ++ tail at whole
    rw [List.nil_append] at whole
    change hitsBad _ emptyTable _ at hit ⊢
    rw [whole]
    exact TraceAppend.hitsBad_of_prefix _ _ _ _ hit
  · intro H
    exact (AspisRR.RoundKS3.firstReads_le_length3 _ _).trans
      ((simulation_read_bound V label adv H R (bound H) k History.empty).trans
        (Nat.add_le_add_right (budget H) _))

/-- The actual Rust disagreement certificate and model coupling at the
original F1 budget leave just the late, negative same-bit label gap.
The event consumes the original verdict-labelled rows and their logs. -/
theorem source_containment_at_original_budget
    (S : EntryContext → Bool) (sub : ∀ c, S c = false → callerFilter c = false)
    (rejects : ∀ c, S c = true → ∀ H, rustVerdict H c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → Oracle → Prop)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (converse : ∀ c H, S c = false → EntryImage c (callerImage d c) →
      ¬ Bad D X c H (callerImage d c) → ¬ Bad' c H →
      Transport.ModelAccepts D H (callerImage d c) → RustAccepts c H (callerImage d c))
    (adv : Driver Bytes State EntryContext FeedbackSymbol)
    (Q B : Nat)
    (budget : ∀ H,
      ownReads (paddedModelF S D d) sourceLabel adv H B History.empty ≤ Q + 11*B)
    (H : Oracle) (event : List (Submission Bytes State EntryContext Bool) → Prop)
    (hit : event ((shadow (paddedModelF S D d) (fun c => encodeFeedback (translatedFeedback H c))
      (fun symbol => decide (symbol = 1)) adv H B History.empty).map Record.verdict)) :
    let model := (eval H (simulate (paddedModelF S D d) sourceLabel adv B History.empty)).2
    event (model.map Record.verdict) ∨
      prefixCollision SelectedTranscriptParams.params.iv (Q + 11*B + B*1111) model ∨
      (∃ r ∈ model, S r.context = false ∧ r.reply.1 = true ∧ Bad' r.context H) ∨
      ∃ r ∈ model, rustVerdict H r.context = false ∧ r.reply.1 = false ∧
        earlyFeedback r.context = none ∧
        ∃ address ∈ (eval H (replayFeedbackProgram r.context)).1.map Prod.fst,
          address ∉ r.log.map Prod.fst := by
  rcases source_event_or_verdict_or_missing D d ContractAny (paddedModelF S D d)
    adv H B event hit with same | ⟨r, member, mismatch⟩ | gap
  · exact Or.inl same
  · rcases labelled_disagreement_covered S sub rejects D X d Bad' ContractAny ContractReserve
        converse sourceLabel adv B (Q+11*B) budget H r member mismatch with coll | bad
    · exact Or.inr (Or.inl ⟨r, member, coll⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, member, bad⟩))
  · exact Or.inr (Or.inr (Or.inr gap))

theorem labelled_F1_collision_mass
    (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Driver Bytes State EntryContext FeedbackSymbol) (Q B : Nat)
    (budget : ∀ H,
      ownReads (paddedModelF S D d) sourceLabel adv H B History.empty ≤ Q + 11*B) :
    lazyMean (simulate (paddedModelF S D d) sourceLabel adv B History.empty) emptyTable
      (fun v => indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+11*B+B*1111) v.2)) ≤
      BinCombinedMerkleCollision.kappa (Q+11*B+B*1111) :=
  labelled_shared_collision_mass (paddedModelF S D d) sourceLabel adv B (Q+11*B) 1111
    SelectedTranscriptParams.params.iv (paddedModelF_reads S D d) budget

#print axioms labelled_shared_collision_mass
#print axioms labelled_F1_collision_mass
#print axioms source_containment_at_original_budget
end AspisE2E.PortH.G1.Labelled
