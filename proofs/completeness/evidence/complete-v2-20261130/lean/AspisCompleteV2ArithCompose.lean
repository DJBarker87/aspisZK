import AspisHonestVerifyAssembly
import AspisHonestDecisionAssembly
import AspisR33Decision
import AspisCompleteV2ArithSumcheck

/-! COMPLETENESS row 12, part 2 (30 November 2026): composition for the arithmetic conjunct
`AspisR33.arithmeticSR33 p q tr` of the decision `AspisRR.RoundKS14.decision node`
(AspisRRKS14Decision.lean:72; the arithmetic conjunct does not depend on the node).
Status: target not yet established.

`arithmeticSR33 p q tr` unfolds (AspisR33Decision.lean:39,68) to: `input p q (take33 tr) = some i`
(instance fields of rows 0..32 and the matching-data read of the typed rows) and then
(R1) `LiteralMatchingData.read ((typedRows p q tr).take 33) = some i.data`;
(R2) `AspisOneTx.Boundaries i.data` (two boundary equations);
(R3) `R3SemanticRemainingJoins.EquationEndpoint i.decoded ((typedRows p q tr).take 33) i.data`;
for the decoded query vector `q'` of `i.queryBytes` (which is the decision's `q`, `fields_queries`):
(R4) `FirstBatch eK (rhoOf i.rho) i.data q'`;
(R5) `FinalPartR33 (typedRows p q tr) i.data q' (rhoOf i.rho)`: row 33 carries the claims
message `(p1(alpha1), rhs2)`, rows 34..39 decode to six round messages whose challenges are the
transcript values, and `FinalCheck` holds.

`arithmetic_of_attachments` proves the conjunct from separately named attachments, each a
plain proposition about the honest transcript; `arithmetic_complete` quantifies it over every
relation instance `(x, w)` and every oracle `H` through a named honest-run relation `Honest`
(no instance: the event producer `HonestEvents` of `AspisCompleteV2Statement` has none). The
public parse is the hypothesis `parsePublic_pubBytes`, owed by the soundness lead's switch.
FirstBatch, FinalCheck, the boundaries, the pairing value, `rhs2` and the identification of the
decoded public with `x` are DISCHARGED here; the attachments that remain are statements about
what the honest prover writes, for an arbitrary witness. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2.Arith
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisAcceptance (EW KQ Rounds natVec uvecg)
open AspisFuture.StageD (rhs2Of)
attribute [local instance] Classical.propDecidable

/-- Rows 33..39 of the typed transcript are the honest final-sumcheck rows: row 33 carries the
claims message of the pairing value and `rhs2`, rows 34..39 carry six round messages with the
transcript's own challenges, and those messages are the honest round coefficients for the
combined vector `W + lam w` at `lam = rhoOf lamV`. -/
def FinalRows (rs : Rounds) (data : MatchingSupport.Data EW) (q : Fin 22 → Fin 262144)
    (rho : KQ) : Prop :=
  ∃ (lamV : EW) (state33 : State) (rounds : List (KQ × EW × EW)) (roundsLen : rounds.length = 6),
    rs[33]? = some (AspisR33.claimsMessage (data.p1.eval data.alpha1)
        (rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values data q)),
      (TranscriptView.Value.ordinary lamV, state33)) ∧
    (∀ b (hb : b < 6), ∃ mb vb sb,
      rs[34 + b]? = some (mb, (TranscriptView.Value.ordinary vb, sb)) ∧
      AspisOneTx.decodePairS mb = some ((rounds[b]'(by rw [roundsLen]; exact hb)).2.1,
        (rounds[b]'(by rw [roundsLen]; exact hb)).2.2) ∧
      (rounds[b]'(by rw [roundsLen]; exact hb)).1 = SelectedChallengeMap.rhoOf vb) ∧
    HonestRounds LiteralOpeningView.eK rounds (natVec data.f)
      (uvecg LiteralOpeningView.eK data q rho (SelectedChallengeMap.rhoOf lamV))

/-- The R33 final part from the honest rows, the pairing and the second-fold equation. -/
theorem finalPart_of_rows (rs : Rounds) (data : MatchingSupport.Data EW)
    (q : Fin 22 → Fin 262144) (rho : KQ) (hrows : FinalRows rs data q rho)
    (hpair : MatchingSupport.AcceptedPairing data)
    (hm1 : ∀ k, MatchingSupport.match1 data (q k)) :
    AspisR33.FinalPartR33 rs data q rho := by
  obtain ⟨lamV, state33, rounds, h6, h33, hcert, hh⟩ := hrows
  exact ⟨_, lamV, state33, _, _, rounds, h6, h33, rfl,
    AspisR33.decodePairS_claimsMessage _ _, rfl, rfl, hcert,
    finalCheck_complete LiteralOpeningView.eK data q rho _ rounds h6 hpair.1
      (residuals_zero data q hm1) hh⟩

/-- The arithmetic conjunct of the decision from named attachments about the transcript the
verifier reached. `q` is the decision's query vector (`hq`). -/
theorem arithmetic_of_attachments (x : R0P.Public SemanticPublicWire.M31) (p : Parsed)
    (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW)
    (parsePublic_pubBytes : SemanticPublicWire.parsePublic tr.statement.pubBytes = some x)
    (hq : queries (AspisOneTx.take33 tr) = some q)
    (A_fields : ∃ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j)
    (A_read : LiteralMatchingData.read ((typedRows p q tr).take 33) = some data)
    (A_semantic : R3SemanticRemainingJoins.EquationEndpoint x ((typedRows p q tr).take 33) data)
    (A_pairing : MatchingSupport.AcceptedPairing data)
    (A_match0 : ∀ k, MatchingSupport.match0 data (q k))
    (A_match1 : ∀ k, MatchingSupport.match1 data (q k))
    (A_final : ∀ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j →
      FinalRows (typedRows p q tr) data q (SelectedChallengeMap.rhoOf j.rho)) :
    AspisR33.arithmeticSR33 p q tr = true := by
  have hc := Classical.choose_spec A_fields
  have e33 : AspisOneTx.take33 tr = ⟨tr.statement, tr.rounds.take 33⟩ := rfl
  have hread' : LiteralMatchingData.read (typedRows p q (AspisOneTx.take33 tr)) = some data := by
    rw [e33, ← HonestDecisionAssembly.typed_take p q tr 33]
    exact A_read
  have hin : OraclePortStoredDecisionDraftC4.input p q (AspisOneTx.take33 tr) =
      some (OraclePortDataChoiceDraft.withData (Classical.choose A_fields) data) := by
    unfold OraclePortStoredDecisionDraftC4.input
    rw [dif_pos A_fields, hread']
    rfl
  have hst : (AspisOneTx.take33 tr).statement = tr.statement := rfl
  have hpub := hc.1
  rw [hst] at hpub
  have hdec : (Classical.choose A_fields).decoded = x :=
    Option.some.inj (hpub.symm.trans parsePublic_pubBytes)
  have ed : (OraclePortDataChoiceDraft.withData (Classical.choose A_fields) data).data = data := rfl
  have ex : (OraclePortDataChoiceDraft.withData (Classical.choose A_fields) data).decoded =
      (Classical.choose A_fields).decoded := rfl
  have eq' : (OraclePortDataChoiceDraft.withData (Classical.choose A_fields) data).queryBytes =
      (Classical.choose A_fields).queryBytes := rfl
  have er : (OraclePortDataChoiceDraft.withData (Classical.choose A_fields) data).rho =
      (Classical.choose A_fields).rho := rfl
  rw [AspisR33.arithmeticSR33, hin]
  apply HonestVerifyAssembly.verify
  · rw [ed]
    exact A_read
  · rw [ed]
    exact ⟨A_pairing.2.1, A_pairing.2.2⟩
  · rw [ed, ex, hdec]
    exact A_semantic
  · intro q' hq'
    rw [eq'] at hq'
    have hqq : q' = q := by
      have hfq := HonestDecisionAssembly.fields_queries _ _ hc
      rw [hq', hq] at hfq
      exact (Option.some.inj hfq).symm
    subst hqq
    rw [ed, er]
    exact ⟨firstBatch_complete LiteralOpeningView.eK _ data q' A_match0,
      finalPart_of_rows _ data q' _ (A_final _ hc) A_pairing A_match1⟩

/-- Same, with the pairing attachment replaced by the honest construction of `p0`, `p1`, `f`
from one vector `q0` and the claimed value equal to its weighted pairing
(`pairing_complete_claim`; the per-functional claims `c0 = F0 q0`, `sum_l gamma^l Y j l = F j q0`
imply it). -/
theorem arithmetic_of_honest_pairing (x : R0P.Public SemanticPublicWire.M31) (p : Parsed)
    (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW) (q0 : Fin 1024 → EW)
    (parsePublic_pubBytes : SemanticPublicWire.parsePublic tr.statement.pubBytes = some x)
    (hq : queries (AspisOneTx.take33 tr) = some q)
    (A_fields : ∃ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j)
    (A_read : LiteralMatchingData.read ((typedRows p q tr).take 33) = some data)
    (A_semantic : R3SemanticRemainingJoins.EquationEndpoint x ((typedRows p q tr).take 33) data)
    (A_p0 : data.p0 = RoundPairing.roundPolynomial (n := 256) q0
      (FunctionalWeights.weights data.F data.F0 data.kappa))
    (A_p1 : data.p1 = RoundPairing.roundPolynomial (n := 64)
      (RoundPairing.primalFold (n := 256) data.alpha0 q0)
      (RoundPairing.dualFold (n := 256) data.alpha0
        (FunctionalWeights.weights data.F data.F0 data.kappa)))
    (A_f : data.f = RoundPairing.primalFold (n := 64) data.alpha1
      (RoundPairing.primalFold (n := 256) data.alpha0 q0))
    (A_claim : JointFunctionalBinding.claimedValue data.Y data.c0 data.gamma data.kappa =
      RoundPairing.dot q0 (FunctionalWeights.weights data.F data.F0 data.kappa))
    (A_match0 : ∀ k, MatchingSupport.match0 data (q k))
    (A_match1 : ∀ k, MatchingSupport.match1 data (q k))
    (A_final : ∀ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j →
      FinalRows (typedRows p q tr) data q (SelectedChallengeMap.rhoOf j.rho)) :
    AspisR33.arithmeticSR33 p q tr = true :=
  arithmetic_of_attachments x p q tr data parsePublic_pubBytes hq A_fields A_read A_semantic
    (pairing_complete_claim data q0 A_p0 A_p1 A_f A_claim) A_match0 A_match1 A_final

/-- Named honest-run relation: `Honest x w H p q tr data q0` says that `p`, `q`, `tr` are what
the verifier parses and samples from the honest prover's output for `(x, w)` at oracle `H`, that
`data` is the matching data it commits to and `q0` the batched initial vector. Data only, no
validity field; it has no instance yet (row 14). -/
abbrev HonestRun := R0P.Public SemanticPublicWire.M31 → SpendRelation.Wspend → (Bytes → State) →
  Parsed → (Fin 22 → Fin 262144) → RawCutTranscriptRun.ErasedPrefix →
  MatchingSupport.Data EW → (Fin 1024 → EW) → Prop

/-- ROW 12 COMPOSITION. For every relation instance `(x, w)`, every oracle `H` and every
honest transcript reaching the arithmetic step with query vector `q`, the arithmetic conjunct
holds, given the attachments below (each a separate hypothesis, each quantified over every
`(x, w)` with `Rspend x w` and every `H`). -/
theorem arithmetic_complete (Honest : HonestRun)
    (parsePublic_pubBytes : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 →
      SemanticPublicWire.parsePublic tr.statement.pubBytes = some x)
    (A_fields : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      ∃ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j)
    (A_read : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      LiteralMatchingData.read ((typedRows p q tr).take 33) = some data)
    (A_semantic : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      R3SemanticRemainingJoins.EquationEndpoint x ((typedRows p q tr).take 33) data)
    (A_p0 : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      data.p0 = RoundPairing.roundPolynomial (n := 256) q0
        (FunctionalWeights.weights data.F data.F0 data.kappa))
    (A_p1 : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      data.p1 = RoundPairing.roundPolynomial (n := 64)
        (RoundPairing.primalFold (n := 256) data.alpha0 q0)
        (RoundPairing.dualFold (n := 256) data.alpha0
          (FunctionalWeights.weights data.F data.F0 data.kappa)))
    (A_f : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      data.f = RoundPairing.primalFold (n := 64) data.alpha1
        (RoundPairing.primalFold (n := 256) data.alpha0 q0))
    (A_claim : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      JointFunctionalBinding.claimedValue data.Y data.c0 data.gamma data.kappa =
        RoundPairing.dot q0 (FunctionalWeights.weights data.F data.F0 data.kappa))
    (A_match0 : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      ∀ k, MatchingSupport.match0 data (q k))
    (A_match1 : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      ∀ k, MatchingSupport.match1 data (q k))
    (A_final : ∀ x w H p q tr data q0, Honest x w H p q tr data q0 → SpendRelation.Rspend x w →
      ∀ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j →
        FinalRows (typedRows p q tr) data q (SelectedChallengeMap.rhoOf j.rho)) :
    ∀ (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (H : Bytes → State)
      (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data EW) (q0 : Fin 1024 → EW),
      SpendRelation.Rspend x w → Honest x w H p q tr data q0 →
      queries (AspisOneTx.take33 tr) = some q →
      AspisR33.arithmeticSR33 p q tr = true := by
  intro x w H p q tr data q0 hR hH hq
  exact arithmetic_of_honest_pairing x p q tr data q0
    (parsePublic_pubBytes x w H p q tr data q0 hH) hq
    (A_fields x w H p q tr data q0 hH hR) (A_read x w H p q tr data q0 hH hR)
    (A_semantic x w H p q tr data q0 hH hR) (A_p0 x w H p q tr data q0 hH hR)
    (A_p1 x w H p q tr data q0 hH hR) (A_f x w H p q tr data q0 hH hR)
    (A_claim x w H p q tr data q0 hH hR)
    (A_match0 x w H p q tr data q0 hH hR) (A_match1 x w H p q tr data q0 hH hR)
    (A_final x w H p q tr data q0 hH hR)

#print axioms finalPart_of_rows
#print axioms arithmetic_of_attachments
#print axioms arithmetic_of_honest_pairing
#print axioms arithmetic_complete
end AspisRefine.CompleteV2.Arith
end
