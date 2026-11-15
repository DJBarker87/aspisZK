import AspisR33Protocol
import AspisOneTxChecks

/-! R33 phase 2b model only. Deployed packed `verify_hooked`, two-fold schedule;
`verify_with_certificate` and the one-fold variant are excluded. OLD constants
are retained. Row 33 is canonical and computed; six certificate rounds remain. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisOneTx AspisFuture.StageD
open AspisAcceptance (EW KQ Rounds FirstBatch FinalCheck)
open RawCutTranscriptRun (ErasedPrefix ErasedMessage)
open RecordedBinaryExperimentBin (SourceInputs)
attribute [local instance] Classical.propDecidable

def FinalPartR33 (rs : Rounds) (data : MatchingSupport.Data EW) (q : Fin 22 → Fin 262144)
    (rho : KQ) : Prop :=
  ∃ (m33 : LiteralTranscript.Message) (lamV : EW) (state33 : State) (claimS rhs2 : EW)
    (rounds : List (KQ × EW × EW)) (roundsLen : rounds.length = 6),
    rs[33]? = some (m33, (TranscriptView.Value.ordinary lamV, state33)) ∧
    m33 = claimsMessage claimS rhs2 ∧
    decodePairS m33 = some (claimS, rhs2) ∧
    claimS = data.p1.eval data.alpha1 ∧
    rhs2 = rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values data q) ∧
    (∀ b (hb : b < 6), ∃ mb vb sb,
      rs[34 + b]? = some (mb, (TranscriptView.Value.ordinary vb, sb)) ∧
      decodePairS mb = some ((rounds[b]'(by rw [roundsLen]; exact hb)).2.1,
        (rounds[b]'(by rw [roundsLen]; exact hb)).2.2) ∧
      (rounds[b]'(by rw [roundsLen]; exact hb)).1 = SelectedChallengeMap.rhoOf vb) ∧
    FinalCheck LiteralOpeningView.eK rounds claimS rhs2 (SelectedChallengeMap.rhoOf lamV) rho data q

/-- The Aspis typed check: R1's `D0TypedChecks.verify` with the per-query
first-fold check, the closed second-fold sum and the first pairing conjunct
replaced by the batched first-fold equation and the final sumcheck. -/
def verifySR33 (rs : Rounds) (i : SourceInputs) : Bool :=
  match LiteralMatchingData.read (rs.take 33) with
  | none => false
  | some data => decide (
      data = i.data ∧
      Boundaries data ∧
      R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) data ∧
      ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
        FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) data q ∧
        FinalPartR33 rs data q (SelectedChallengeMap.rhoOf i.rho))

theorem verifySR33_accepted (rs : Rounds) (i : SourceInputs) (h : verifySR33 rs i = true) :
    LiteralMatchingData.read (rs.take 33) = some i.data ∧
    Boundaries i.data ∧
    R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data ∧
    ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
      FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) i.data q ∧
      FinalPartR33 rs i.data q (SelectedChallengeMap.rhoOf i.rho) := by
  unfold verifySR33 at h
  cases hr : LiteralMatchingData.read (rs.take 33) with
  | none => simp [hr] at h
  | some data =>
    simp only [hr, decide_eq_true_eq] at h
    obtain ⟨same, rest⟩ := h
    subst same
    exact ⟨rfl, rest⟩

/-! ### The decision (M5) -/

def arithmeticSR33 (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) : Bool :=
  match input p q (take33 tr) with
  | none => false
  | some i => verifySR33 (typedRows p q tr) i

/-- The Aspis terminal decision (copy of `OraclePortFrozenOrder.dV_frozen`). -/
def dV_aspisR33 : OraclePortStoredExperimentC4.Decision := fun stored tr _ =>
  if OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 then
    match parseReachedS stored tr, queries (take33 tr) with
    | some p, some q =>
        bind (verifyMergedAll p q) fun ok => .done (ok && arithmeticSR33 p q tr)
    | _, _ => .done false
  else .done false

/-- Copy of `OraclePortFrozenOrder.accepted` / `accepted_details`. -/
theorem accepted_detailsSR33 (stored : Bytes) (tr : ErasedPrefix) (m : ErasedMessage)
    (H : Bytes → State) (ha : (eval H (dV_aspisR33 stored tr m)).2 = true) :
    OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 ∧ ∃ p q i,
      parseReachedS stored tr = some p ∧ queries (take33 tr) = some q ∧
      (eval H (verifyMergedAll p q)).2 = true ∧
      input p q (take33 tr) = some i ∧ verifySR33 (typedRows p q tr) i = true := by
  unfold dV_aspisR33 at ha
  split at ha
  · rename_i guard
    split at ha
    · rename_i p q hp hq
      simp only [eval_bind, eval, Bool.and_eq_true] at ha
      obtain ⟨merkle, arith⟩ := ha
      unfold arithmeticSR33 at arith
      cases hi : input p q (take33 tr) with
      | none => simp [hi] at arith
      | some i =>
        simp only [hi] at arith
        exact ⟨guard.1, guard.2, p, q, i, hp, hq, merkle, hi, arith⟩
    · simp [eval] at ha
  · simp [eval] at ha

/-- All-input issued-call budget of the decision: the merged multiproofs only. -/
theorem decision_budgetSR33 (stored : Bytes) (H : Bytes → State) (tr : ErasedPrefix) (m : ErasedMessage) :
    (eval H (dV_aspisR33 stored tr m)).1.length ≤ 975 := by
  unfold dV_aspisR33
  split
  · split
    · rename_i p q _ _
      have b := mergedAll_budget H p q
      simp only [eval_bind, eval, List.append_nil]
      exact b
    · simp [eval]
  · simp [eval]

/-- R1's decision budget (1,046, `OraclePortStoredExperimentC4.Budget`) holds. -/
theorem decision_budget_r1R33 : OraclePortStoredExperimentC4.Budget dV_aspisR33 := by
  intro stored H tr m
  exact (decision_budgetSR33 stored H tr m).trans (by decide)


theorem FinalPartR33.toOld {rs : Rounds} {data : MatchingSupport.Data EW}
    {q : Fin 22 → Fin 262144} {rho : KQ} (h : FinalPartR33 rs data q rho) :
    FinalPart rs data q rho := by
  obtain ⟨m, v, s, a, b, rounds, hl, he, hm, hd, ha, hb, hr, hf⟩ := h
  exact ⟨m, v, s, a, b, rounds, hl, he, hd, ha, hb, hr, hf⟩

/-- Stronger checks retain the literal constructor equality in addition to the
unchanged arithmetic/semantic checks. This is an explicit model field. -/
structure AspisChecksR33 (pub : LiteralTranscript.Public) (rs : Rounds)
    extends AspisAcceptance.AspisChecks decodePairS pub rs where
  messageDef : m33 = claimsMessage claimS rhs2


#print axioms verifySR33_accepted
#print axioms accepted_detailsSR33
#print axioms decision_budgetSR33
#print axioms FinalPartR33.toOld
end AspisR33
end
