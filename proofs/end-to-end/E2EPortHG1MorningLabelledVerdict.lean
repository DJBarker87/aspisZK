import E2EPortHG1MorningLabelledEmbedding
import E2EPortHG1MorningLabelledSource

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisRefine AspisRefine.Stage2
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustFinal AspisBlitzRustBad AspisBlitzRustEmb
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.PortH.G1.ReplyCut

attribute [local instance] Classical.propDecidable

private theorem recorded_verdict {I A C F : Type} [DecidableEq I]
    (V : C → Program I A Bool) (label : Decorate I A C F) (adv : Driver I A C F)
    (H : I → A) (n : Nat) (history : History I A C F) (r : Record I A C F)
    (member : r ∈ (eval H (simulate V label adv n history)).2) :
    r.reply.1 = (eval H (V r.context)).2 := by
  induction n generalizing history with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ n ih =>
    simp only [simulate, eval_bind, eval_modelStep, eval] at member
    rcases List.mem_cons.mp member with first | rest
    · subst r
      rfl
    · exact ih _ rest

variable {F : Type}

/-- Reuse the actual F1 collision certificate on a labelled
submission via the unchanged ordered model log and its existing bound. -/
theorem labelled_run_cov
    (S : EntryContext → Bool) (sub : ∀ c, S c = false → callerFilter c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (label : Decorate Bytes State EntryContext F) (adv : Driver Bytes State EntryContext F)
    (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModelF S D d) label adv H k History.empty ≤ Q)
    (H : Oracle) (r : Record Bytes State EntryContext F)
    (member : r ∈ (eval H (simulate (paddedModelF S D d) label adv k History.empty)).2)
    (admitted : S r.context = false)
    (bad : Bad D X r.context H (callerImage d r.context))
    (accepts : RustAccepts r.context H (callerImage d r.context) ∨
      Transport.ModelAccepts D H (callerImage d r.context)) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) := by
  let A := embed (paddedModelF S D d) label adv (callerImage d)
  obtain ⟨runs, _⟩ := camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) label adv
    (callerImage d) H (paddedModelF_log S D d H) k
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
  have onCamp : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33 A k [] [])).2[i]? =
      some (toRun D AspisR33.dV_aspisR33 (callerImage d) H r) := by
    simp [A, runs, atIndex]
  have inRange : i < k := by
    by_contra notBounded
    have short : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33 A k [] [])).2.length ≤ i := by
      rw [AspisRR.RoundKS2.camp_length]
      omega
    rw [List.getElem?_eq_none short] at onCamp
    cases onCamp
  have same := Option.some.inj (onCamp.symm.trans (AspisRR.RoundKS2.camp_get
    D AspisR33.dV_aspisR33 A H k [] [] i inRange))
  let P := AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33 A i [] []
  have logged : r.log = (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 := by
    simpa only [P, toRun, AspisBlitzRustEmb.toRun, Record.verdict, List.nil_append] using congrArg Prod.fst same
  have image : callerImage d r.context = (eval H P).2 := by
    simpa only [P, toRun, AspisBlitzRustEmb.toRun, Record.verdict, AspisR33.HitMass.original_eval] using
      congrArg (fun v : RunView => v.2.1) same
  have prefixBudget : ∀ J : Oracle, (eval J P).1.length ≤ Q + i*1111 := by
    intro J
    have before := AspisBlitzRustCampW3.model_prefix_reads D A J k [] [] i inRange
    rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision] at before
    have cost := (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) label adv
      (callerImage d) J (paddedModelF_log S D d J) k).2
    have bound := budget J
    dsimp only [P, A] at *
    omega
  have spec := callerImage_spec d r.context (sub r.context admitted)
  rw [image] at spec bad accepts
  have coll := bad_join D X ContractAny P (Q+i*1111) prefixBudget r.context H spec bad accepts
  rw [logged]
  exact coll_mono _ (by omega) _ _ coll

/-- The existing Rust/Model disagreement coverage applies to the
Boolean component of the richer record under the original query
and converse hypotheses. It does not require source label equality. -/
theorem labelled_disagreement_covered
    (S : EntryContext → Bool) (sub : ∀ c, S c = false → callerFilter c = false)
    (rejects : ∀ c, S c = true → ∀ H, rustVerdict H c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → Oracle → Prop)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (converse : ∀ c H, S c = false → EntryImage c (callerImage d c) →
      ¬ Bad D X c H (callerImage d c) → ¬ Bad' c H →
      Transport.ModelAccepts D H (callerImage d c) → RustAccepts c H (callerImage d c))
    (label : Decorate Bytes State EntryContext F) (adv : Driver Bytes State EntryContext F)
    (k Q : Nat) (budget : ∀ H, ownReads (paddedModelF S D d) label adv H k History.empty ≤ Q)
    (H : Oracle) (r : Record Bytes State EntryContext F)
    (member : r ∈ (eval H (simulate (paddedModelF S D d) label adv k History.empty)).2)
    (different : rustVerdict H r.context ≠ r.reply.1) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) ∨
      (S r.context = false ∧ r.reply.1 = true ∧ Bad' r.context H) := by
  have replied := recorded_verdict (paddedModelF S D d) label adv H k History.empty r member
  cases accepted : S r.context with
  | true =>
    exact False.elim (different ((rejects _ accepted H).trans
      ((replied.trans (paddedModelF_filtered S D d H _ accepted)).symm)))
  | false =>
    have spec := callerImage_spec d r.context (sub _ accepted)
    rw [paddedModelF_admitted S D d _ accepted] at replied
    cases source : rustVerdict H r.context with
    | true =>
      have raw : RustAccepts r.context H (callerImage d r.context) := by
        rw [rustVerdict_image r.context H _ spec] at source
        exact of_decide_eq_true source
      by_cases bad : Bad D X r.context H (callerImage d r.context)
      · exact Or.inl (labelled_run_cov S sub D X d ContractAny label adv k Q budget H r member accepted
          bad (Or.inl raw))
      · exact False.elim (different (source.trans ((replied.trans
          (forward_lib D X ContractAny ContractReserve r.context H _ raw bad)).symm)))
    | false =>
      have modelReply : r.reply.1 = true := by
        cases response : r.reply.1
        · exact False.elim (different (source.trans response.symm))
        · rfl
      have model : Transport.ModelAccepts D H (callerImage d r.context) :=
        replied.symm.trans modelReply
      by_cases bad : Bad D X r.context H (callerImage d r.context)
      · exact Or.inl (labelled_run_cov S sub D X d ContractAny label adv k Q budget H r member accepted
          bad (Or.inr model))
      · by_cases bad' : Bad' r.context H
        · exact Or.inr ⟨rfl, modelReply, bad'⟩
        · have raw := converse _ H accepted spec bad bad' model
          have yes : rustVerdict H r.context = true :=
            (rustVerdict_image r.context H _ spec).trans (decide_eq_true raw)
          rw [yes] at source
          cases source

#print axioms labelled_run_cov
#print axioms labelled_disagreement_covered
end AspisE2E.PortH.G1.Labelled
