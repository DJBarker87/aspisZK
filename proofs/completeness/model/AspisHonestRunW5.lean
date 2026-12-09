import AspisHonestOpeningReadW5
import AspisHonestStoredW5
import AspisHonestStoredAlignment

/-! W5, part 7 (1 December 2026): the concrete honest-run relation `HonestW5` and A_fields,
A_read, A_final in the exact quantified form of `CompleteV2.Arith.arithmetic_complete`, at every
oracle `H`, off the counted row-31 event.

`Choices` are the prover's choices of one run: decoder/extractor of the protocol, the 55431-byte
front `pre` and its semantic rows `sem`, the public, the message rule `base` for rows other than
34..39, the semantic rule, root and words of rows 0..24, the opening records `o` and final word
rule of rows 25..31, the row-32 payload and the row-32 reply value `rhoV`. `Holds c x H p q tr
data` says that the run with those choices is honest at `H`:

- the message rule is `finalStep F U c.base` with F = natVec data.f, U = uvecg eK data q (rhoOf
  rhoV) (the prover's final sumcheck, AspisHonestFinalRowsW5), the stored bytes are
  `storedOf c.pre H c.pub F U c.base` (AspisHonestStoredW5);
- rows 0..24 follow the semantic rule (`SemRows`), rows 25..31 the opening records (`OpenRows`),
  row 32 is a payload; the row-31 reply is not the counted refusal `Row31Refused`;
- `data` is the matching data of the run (`dataOf`, AspisHonestOpeningReadW5), `q` the decoded
  query vector, `p` the parse `⟨stored, sem⟩`, `tr` the published 40-row erased transcript;
- the front parses for every certificate (`HonestParse`), and the first 33 messages are the
  bytes of the wire (`WireRows`).

`pub_w5`, `A_fields_w5`, `A_read_w5`, `A_final_w5` are the four attachments for `HonestW5` in
the exact form `arithmetic_complete` takes them (each for every `(x, w, H, p, q, tr, data, q0)`).
`hread33` of `final_rows` is discharged here through `AspisR33.read33Bytes_of_input`.
`arithmetic_w5`: `arithmetic_complete` at `HonestW5`, with only the seven remaining attachments
(A_semantic, A_p0, A_p1, A_f, A_claim, A_match0, A_match1) as hypotheses.

`HonestW5` does not relate `w` to the run: identification of the written content with the spend
(W1/W4/W7) is not part of this relation. Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRunW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisAcceptance (EW KQ natVec uvecg)
open AspisFuture.StageD (rhs2Of)
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5
attribute [local instance] Classical.propDecidable

/-- The prover's choices of one run. -/
structure Choices where
  D : LiteralByteProtocol.Decoder
  E : LiteralByteProtocol.Extractor
  pre : Bytes
  sem : List Bytes
  pub : LiteralTranscript.Public
  base : Step
  semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full
  root : State
  c1 : LiteralTranscript.C1Word
  c2 : LiteralTranscript.C2Word
  o : SelectedOpeningData.Payloads
  vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord
  b32 : SelectedTranscriptParams.Message
  rhoV : EW

namespace Choices
variable (c : Choices) (H : Bytes → State) (data : MatchingSupport.Data EW) (q : Fin 22 → Fin 262144)

/-- The honest message rule: the final sumcheck at rows 34..39, `base` elsewhere. -/
abbrev st : Step :=
  finalStep (natVec data.f) (uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf c.rhoV))
    c.base

/-- The honest stored bytes. -/
abbrev S : Bytes :=
  storedOf c.pre H c.pub (natVec data.f)
    (uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf c.rhoV)) c.base
end Choices

/-- The run with choices `c` is honest at `H`, and `(p, q, tr, data)` are its parse, query
vector, published transcript and matching data. -/
structure Holds (c : Choices) (x : R0P.Public SemanticPublicWire.M31) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW) : Prop where
  pre_len : c.pre.length = 55431
  parse : HonestParse c.pre c.sem
  pub_parse : SemanticPublicWire.parsePublic c.pub.pubBytes = some x
  sem_rows : SemRows (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2
  open_rows : OpenRows (c.S H data q) H c.pub (c.st data q) c.o c.vRule
  row32 : c.st data q 32 (prefixOf (c.S H data q) H c.pub (c.st data q) 32) = .payload c.b32
  not_refused : ¬ CompleteV2Row8.Row31Refused (chalAt (c.S H data q) H c.pub (c.st data q) 31).1
  rho : chalVal (chalAt (c.S H data q) H c.pub (c.st data q) 32) = c.rhoV
  data_eq : data = dataOf (c.S H data q) H c.pub (c.st data q) c.o c.semRule p q
  queries_eq : queries (AspisOneTx.take33 tr) = some q
  parsed : p = ⟨c.S H data q, c.sem⟩
  transcript : tr = erased c.D c.E (c.S H data q) H c.pub (c.st data q) 40
  wire : WireRows H c.pub (c.S H data q) (c.st data q) p

/-- The concrete honest-run relation of W5. -/
def HonestW5 : CompleteV2.Arith.HonestRun :=
  fun x _w H p q tr data _q0 => ∃ c : Choices, Holds c x H p q tr data

/-! ### Attachments in the exact form of `arithmetic_complete` -/

theorem pub_w5 : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 →
    SemanticPublicWire.parsePublic tr.statement.pubBytes = some x := by
  rintro x w H p q tr data q0 ⟨c, h⟩
  rw [h.transcript, erased_statement]
  exact h.pub_parse

section Core
variable (c : Choices) (x : R0P.Public SemanticPublicWire.M31) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW)

theorem fields_core (h : Holds c x H p q tr data) :
    ∃ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j := by
  rw [h.transcript]
  obtain ⟨j, hj, -⟩ := fields c.D c.E (c.S H data q) H c.pub (c.st data q) 40 (by omega) x data
    h.pub_parse _ c.b32 h.open_rows.r31 h.row32 h.not_refused
  exact ⟨j, hj⟩

theorem read_core (h : Holds c x H p q tr data) :
    LiteralMatchingData.read ((typedRows p q tr).take 33) = some data := by
  rw [h.transcript]
  exact (read_any c.D c.E (c.S H data q) H c.pub (c.st data q) c.o c.vRule c.semRule c.root c.c1 c.c2
    h.sem_rows h.open_rows p q 40 (by omega)).trans (congrArg some h.data_eq.symm)

/-- Every instance-field record of the honest transcript carries the row-32 value `rhoV`. -/
theorem rho_of_fields (h : Holds c x H p q tr data) (j : RecordedBinaryExperimentBin.SourceInputs)
    (hj : D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j) : j.rho = c.rhoV := by
  have e := hj.2.2.1
  rw [h.transcript, take33_entry c.D c.E (c.S H data q) H c.pub (c.st data q) 40 32 (by omega)
    (by omega)] at e
  have e2 : chalAt (c.S H data q) H c.pub (c.st data q) 32 =
      (TranscriptView.Value.ordinary j.rho, j.state32) := (Prod.mk.inj (Option.some.inj e)).2
  rw [← h.rho, e2]
  rfl

/-- Restoring the first 33 rows commutes with taking them. -/
theorem typedRows_take33 :
    typedRows p q (AspisOneTx.take33 tr) = (typedRows p q tr).take 33 := by
  apply List.ext_getElem?
  intro k
  simp only [typedRows, AspisOneTx.take33, List.getElem?_mapIdx, List.getElem?_take]
  split <;> rfl

/-- The row-33 read of the honest run (the premise `hread33` of `final_rows`), from the
decision's own parser and input reader (`AspisR33.read33Bytes_of_input`). -/
theorem hread33 (h : Holds c x H p q tr data) :
    AspisR33.read33 (c.S H data q) (prefixOf (c.S H data q) H c.pub (c.st data q) 33) =
      some (data.p1.eval data.alpha1,
        rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf c.rhoV)
          (QueryResidualBridge.values data q)) := by
  have hex := fields_core c x H p q tr data h
  have hreadA := read_core c x H p q tr data h
  have hirho := rho_of_fields c x H p q tr data h (Classical.choose hex) (Classical.choose_spec hex)
  have hi : OraclePortStoredDecisionDraftC4.input p q (AspisOneTx.take33 tr) =
      some (OraclePortDataChoiceDraft.withData (Classical.choose hex) data) := by
    unfold OraclePortStoredDecisionDraftC4.input
    rw [dif_pos hex, typedRows_take33, hreadA]
    rfl
  have hw : WireRows H c.pub (c.S H data q) (c.st data q) ⟨c.S H data q, c.sem⟩ := by
    rw [← h.parsed]
    exact h.wire
  have hp : AspisOneTx.parseReachedS (c.S H data q) tr = some p := by
    rw [h.parsed, h.transcript]
    exact parseReached c.pre c.sem h.pre_len h.parse H c.pub _ _ c.base c.D c.E hw
  have hr33 := AspisR33.read33Bytes_of_input (c.S H data q) tr p q _ hp h.queries_eq hi
  have e1 : AspisOneTx.take33 tr =
      LiteralTranscript.erasePrefix (prefixOf (c.S H data q) H c.pub (c.st data q) 33) := by
    rw [h.transcript, ← transcript_eq c.D c.E (c.S H data q) H c.pub (c.st data q) 33]
    exact HonestStoredAlignment.erased_take (AspisR33.protocolR33 c.D c.E) (c.S H data q) H c.pub
      (proofOf (c.S H data q) H c.pub (c.st data q)) 33 7
  show AspisR33.read33Bytes (c.S H data q)
    (LiteralTranscript.erasePrefix (prefixOf (c.S H data q) H c.pub (c.st data q) 33)) = _
  rw [← e1, AspisR33.read33Bytes_take33, hr33]
  show some (data.p1.eval data.alpha1, rhs2Of LiteralOpeningView.eK
    (SelectedChallengeMap.rhoOf (Classical.choose hex).rho) (QueryResidualBridge.values data q)) = _
  rw [hirho]

theorem final_core (h : Holds c x H p q tr data) (j : RecordedBinaryExperimentBin.SourceInputs)
    (hj : D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j) :
    CompleteV2.Arith.FinalRows (typedRows p q tr) data q (SelectedChallengeMap.rhoOf j.rho) := by
  rw [rho_of_fields c x H p q tr data h j hj, h.transcript]
  exact final_rows c.D c.E (c.S H data q) H c.pub c.base p data q
    (SelectedChallengeMap.rhoOf c.rhoV) (hread33 c x H p q tr data h)

end Core

theorem A_fields_w5 : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 →
    SpendRelation.Rspend x w → ∃ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j := by
  rintro x w H p q tr data q0 ⟨c, h⟩ _
  exact fields_core c x H p q tr data h

theorem A_read_w5 : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 →
    SpendRelation.Rspend x w → LiteralMatchingData.read ((typedRows p q tr).take 33) = some data := by
  rintro x w H p q tr data q0 ⟨c, h⟩ _
  exact read_core c x H p q tr data h

theorem A_final_w5 : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 →
    SpendRelation.Rspend x w → ∀ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j →
      CompleteV2.Arith.FinalRows (typedRows p q tr) data q (SelectedChallengeMap.rhoOf j.rho) := by
  rintro x w H p q tr data q0 ⟨c, h⟩ _ j hj
  exact final_core c x H p q tr data h j hj

/-- `arithmetic_complete` at `HonestW5`: A_fields, A_read, A_final and the public parse are
discharged; the seven remaining attachments are hypotheses, in `arithmetic_complete`'s form. -/
theorem arithmetic_w5
    (A_semantic : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 → SpendRelation.Rspend x w →
      R3SemanticRemainingJoins.EquationEndpoint x ((typedRows p q tr).take 33) data)
    (A_p0 : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 → SpendRelation.Rspend x w →
      data.p0 = RoundPairing.roundPolynomial (n := 256) q0
        (FunctionalWeights.weights data.F data.F0 data.kappa))
    (A_p1 : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 → SpendRelation.Rspend x w →
      data.p1 = RoundPairing.roundPolynomial (n := 64)
        (RoundPairing.primalFold (n := 256) data.alpha0 q0)
        (RoundPairing.dualFold (n := 256) data.alpha0
          (FunctionalWeights.weights data.F data.F0 data.kappa)))
    (A_f : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 → SpendRelation.Rspend x w →
      data.f = RoundPairing.primalFold (n := 64) data.alpha1
        (RoundPairing.primalFold (n := 256) data.alpha0 q0))
    (A_claim : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 → SpendRelation.Rspend x w →
      JointFunctionalBinding.claimedValue data.Y data.c0 data.gamma data.kappa =
        RoundPairing.dot q0 (FunctionalWeights.weights data.F data.F0 data.kappa))
    (A_match0 : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 → SpendRelation.Rspend x w →
      ∀ k, MatchingSupport.match0 data (q k))
    (A_match1 : ∀ x w H p q tr data q0, HonestW5 x w H p q tr data q0 → SpendRelation.Rspend x w →
      ∀ k, MatchingSupport.match1 data (q k)) :
    ∀ (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (H : Bytes → State)
      (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data EW) (q0 : Fin 1024 → EW),
      SpendRelation.Rspend x w → HonestW5 x w H p q tr data q0 →
      queries (AspisOneTx.take33 tr) = some q →
      AspisR33.arithmeticSR33 p q tr = true :=
  CompleteV2.Arith.arithmetic_complete HonestW5 pub_w5 A_fields_w5 A_read_w5 A_semantic
    A_p0 A_p1 A_f A_claim A_match0 A_match1 A_final_w5

#print axioms pub_w5
#print axioms fields_core
#print axioms read_core
#print axioms rho_of_fields
#print axioms typedRows_take33
#print axioms hread33
#print axioms final_core
#print axioms A_fields_w5
#print axioms A_read_w5
#print axioms A_final_w5
#print axioms arithmetic_w5
end AspisRefine.HonestRunW5
