import AspisR33Claims

/-! R33 phase 2a, model only. Deployed packed `verify_hooked`, two-fold
schedule only; `verify_with_certificate` and the one-fold variant are excluded.
The reader uses the decision's `parseSummed` byte parser. `parsePrefix33S` is
exactly the prefix-alignment phase of `parseReachedS`; the factorization theorem
retains the later certificate-alignment check in the terminal parser. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisOneTx
open AspisAcceptance (EW)
open AspisFuture.StageD
open RawCutTranscriptRun (ErasedPrefix ErasedMessage)
attribute [local instance] Classical.propDecidable

/-- The exact byte parser and first-33 alignment phase used by the decision.
Certificate alignment is a later check, not a read of future transcript rows. -/
def parsePrefix33S (stored : Bytes) (tr : ErasedPrefix) : Option Parsed := do
  let p ← parseSummed stored
  if Aligned p (take33 tr) then some p else none

theorem parseReachedS_factor (stored : Bytes) (tr : ErasedPrefix) :
    parseReachedS stored tr = (parsePrefix33S stored tr).bind
      (fun p => if AlignedCert p tr then some p else none) := by
  unfold parseReachedS parsePrefix33S
  cases hp : parseSummed stored with
  | none => rfl
  | some p =>
    by_cases ha : Aligned p (take33 tr) <;> by_cases hc : AlignedCert p tr <;>
      simp [hp, ha, hc]

theorem parsePrefix33S_of_reached (stored : Bytes) (tr : ErasedPrefix) (p : Parsed)
    (hp : parseReachedS stored tr = some p) : parsePrefix33S stored tr = some p := by
  obtain ⟨hs, _, ha, _⟩ := parsedS stored tr p hp
  simp [parsePrefix33S, hs, ha]

/-- The same input/typedRows read as the terminal decision, on the erased
first 33 entries. `input` calls `LiteralMatchingData.read` and requires the
semantic/query/rho fields. The stored openings supply the reconstructed V. -/
def read33Bytes (stored : Bytes) (tr : ErasedPrefix) : Option (EW × EW) := do
  let p ← parsePrefix33S stored tr
  let q ← queries (take33 tr)
  let i ← input p q (take33 tr)
  pure (i.data.p1.eval i.data.alpha1,
    rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
      (QueryResidualBridge.values i.data q))

def read33 (stored : Bytes) (P : LiteralTranscript.Prefix) : Option (EW × EW) :=
  read33Bytes stored (LiteralTranscript.erasePrefix P)

def derived33 (stored : Bytes) (P : LiteralTranscript.Prefix) : LiteralTranscript.Message :=
  match read33 stored P with
  | some (a, b) => claimsMessage a b
  | none => claimsMessage 0 0

theorem derived33_failure (stored : Bytes) (P : LiteralTranscript.Prefix)
    (h : read33 stored P = none) : derived33 stored P = claimsMessage 0 0 := by
  simp only [derived33, h]

theorem derived33_success (stored : Bytes) (P : LiteralTranscript.Prefix)
    (a b : EW) (h : read33 stored P = some (a, b)) :
    derived33 stored P = claimsMessage a b := by
  simp only [derived33, h]

theorem take33_idem (tr : ErasedPrefix) : take33 (take33 tr) = take33 tr := by
  cases tr
  simp only [take33, List.take_take, Nat.min_self]

theorem read33Bytes_take33 (stored : Bytes) (tr : ErasedPrefix) :
    read33Bytes stored (take33 tr) = read33Bytes stored tr := by
  unfold read33Bytes parsePrefix33S
  rw [take33_idem]

theorem read33Bytes_first33 (stored : Bytes) (P Q : ErasedPrefix)
    (hs : P.statement = Q.statement) (hr : P.rounds.take 33 = Q.rounds.take 33) :
    read33Bytes stored P = read33Bytes stored Q := by
  have h : take33 P = take33 Q := congrArg₂ FS.Prefix.mk hs hr
  rw [← read33Bytes_take33 stored P, ← read33Bytes_take33 stored Q, h]

theorem read33_erasure (stored : Bytes) (P Q : LiteralTranscript.Prefix)
    (h : LiteralTranscript.erasePrefix P = LiteralTranscript.erasePrefix Q) :
    read33 stored P = read33 stored Q := congrArg (read33Bytes stored) h

theorem read33_enrich (stored : Bytes) (w : CanonicalCutEnrichedTranscript.Words)
    (P : LiteralTranscript.Prefix) :
    read33 stored (CanonicalCutEnrichedTranscript.enrichPrefix w P) = read33 stored P := by
  exact read33_erasure stored _ _ (CanonicalCutEnrichedTranscript.erasePrefix_enrich w P)

theorem derived33_enrich (stored : Bytes) (w : CanonicalCutEnrichedTranscript.Words)
    (P : LiteralTranscript.Prefix) :
    derived33 stored (CanonicalCutEnrichedTranscript.enrichPrefix w P) = derived33 stored P := by
  unfold derived33
  rw [read33_enrich]

/-- Prefix-only success statement; certificate rows are not hypotheses. The
last conjunct identifies the decision's literal typed reader and source fields. -/
theorem read33Bytes_typed_agreement (stored : Bytes) (tr : ErasedPrefix) (p : Parsed)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hp : parseSummed stored = some p) (ha : Aligned p (take33 tr))
    (hq : queries (take33 tr) = some q) (hi : input p q (take33 tr) = some i) :
    read33Bytes stored tr = some (i.data.p1.eval i.data.alpha1,
      rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
        (QueryResidualBridge.values i.data q)) ∧
    D0InstanceAdmission.Fields (take33 tr) i ∧
      LiteralMatchingData.read (typedRows p q (take33 tr)) = some i.data := by
  constructor
  · simp [read33Bytes, parsePrefix33S, hp, ha, hq, hi]
  · exact input_fields p q (take33 tr) i hi

/-- Restoration changes messages, never query challenges. -/
theorem typedRows_queries (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) :
    LiteralQueryRead.queriesAt (typedRows p q tr) 31 = queries tr := by
  cases he : tr.rounds[31]? with
  | none => simp [LiteralQueryRead.queriesAt, queries, typedRows, he]
  | some mc =>
    rcases mc with ⟨m, v, st⟩
    simp only [LiteralQueryRead.queriesAt, queries, typedRows, List.getElem?_mapIdx, he,
      Option.map_some, Option.bind_some]
    cases v with
    | ordinary value => rfl
    | queries res => cases res <;> rfl

theorem typedRows_rho (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix)
    (i : RecordedBinaryExperimentBin.SourceInputs) (hi : input p q tr = some i) :
    LiteralChallengeRead.ordinaryAt (typedRows p q tr) 32 = some i.rho := by
  have h32 := (input_fields p q tr i hi).1.2.2.1
  simp [LiteralChallengeRead.ordinaryAt, typedRows, h32]

/-- Explicit query/rho projections of the same typed prefix used by the decision. -/
theorem typedRows_input_reads (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix)
    (i : RecordedBinaryExperimentBin.SourceInputs) (hq : queries tr = some q)
    (hi : input p q tr = some i) :
    LiteralMatchingData.read (typedRows p q tr) = some i.data ∧
      LiteralQueryRead.queriesAt (typedRows p q tr) 31 = some q ∧
      LiteralChallengeRead.ordinaryAt (typedRows p q tr) 32 = some i.rho :=
  ⟨(input_fields p q tr i hi).2, (typedRows_queries p q tr).trans hq,
    typedRows_rho p q tr i hi⟩

/-- Agreement with the decision's own input, on every reached aligned input;
no assumption about submitted row 33, oracle freshness, or acceptance is used. -/
theorem read33Bytes_of_input (stored : Bytes) (tr : ErasedPrefix) (p : Parsed)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hp : parseReachedS stored tr = some p) (hq : queries (take33 tr) = some q)
    (hi : input p q (take33 tr) = some i) :
    read33Bytes stored tr = some (i.data.p1.eval i.data.alpha1,
      rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
        (QueryResidualBridge.values i.data q)) := by
  simp [read33Bytes, parsePrefix33S_of_reached stored tr p hp, hq, hi]

/-- Reader failure forces terminal rejection, including when the total causal
runner has continued with the zero pair. No additional terminal hash is added. -/
theorem read33Bytes_failure_rejects (stored : Bytes) (tr : ErasedPrefix)
    (m : ErasedMessage) (H : Bytes → State) (hf : read33Bytes stored tr = none) :
    (eval H (dV_aspis stored tr m)).2 = false := by
  apply Bool.eq_false_iff.mpr
  intro ha
  obtain ⟨_, _, p, q, i, hp, hq, _, hi, _⟩ := accepted_detailsS stored tr m H ha
  have hs := read33Bytes_of_input stored tr p q i hp hq hi
  rw [hf] at hs
  contradiction

#print axioms parseReachedS_factor
#print axioms parsePrefix33S_of_reached
#print axioms derived33_failure
#print axioms derived33_success
#print axioms take33_idem
#print axioms read33Bytes_take33
#print axioms read33Bytes_first33
#print axioms read33_erasure
#print axioms read33_enrich
#print axioms derived33_enrich
#print axioms read33Bytes_typed_agreement
#print axioms typedRows_queries
#print axioms typedRows_rho
#print axioms typedRows_input_reads
#print axioms read33Bytes_of_input
#print axioms read33Bytes_failure_rejects
end AspisR33
end
