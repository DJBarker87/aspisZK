import AspisHonestAcceptedRun
import AspisCompleteV2ArithCompose

/-! COMPLETENESS row 12, part 4 (30 November 2026): NON-VACUITY of the attachments of
`arithmetic_complete`. Status: target not yet established.

For every constructed spend `d : HonestSpend.Data` and every decoder `D`, the existing
constructed run (`HonestWitnessReadRun.constructed`: stored bytes `stored d n0 n1 n2`, transcript
`run D d n0 n1 n2` at the explicit oracle `HonestCausalSchedule.H`, query vector
`HonestMergedOrder.queries`) satisfies EVERY attachment jointly, together with
`Rspend (statement d) (witness d)` (`AllAttachments`, `constructed_attachments`), with
`q0 = batch (coeffs d) gamma`. The arithmetic conjunct does not involve the Merkle node, so no
node transport is needed for this row; the run's roots are the old-node roots, which only rows
7, 9, 10 see. All challenges of this run are zero (rho, lam, alpha0, alpha1, the six round
challenges), so this witnesses satisfiability, not completeness at a general oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.CompleteV2.Arith
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortStoredDecisionDraftC4 OraclePortSelectedDraft
open AspisPool.AlgorithmicCircleDecoderV7
open HonestAcceptedWitnessData HonestCausalSchedule
open HonestOpeningClaims HonestOpeningFolds HonestRestoredFoldChecks HonestRestoredFunctionals
open AspisAcceptance (EW KQ natVec uvecg)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

/-- The existing honest round construction is honest in the sense of `HonestRounds`. -/
theorem rounds_honest {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E] (iota : K →+* E) :
    ∀ (rs : List K) (f u : ℕ → E),
      HonestRounds iota (HonestFinalSumcheck.rounds iota rs f u) f u
  | [], _, _ => trivial
  | r :: rs, f, u => by
    refine ⟨?_, ?_, rounds_honest iota rs _ _⟩
    · show (AspisFuture.StageD.roundPoly (2 ^ rs.length) f u).coeff 0 =
        (AspisFuture.StageD.roundPoly
          (2 ^ (HonestFinalSumcheck.rounds iota rs _ _).length) f u).eval 0
      rw [HonestFinalSumcheck.rounds_length, Polynomial.coeff_zero_eq_eval_zero]
    · show (AspisFuture.StageD.roundPoly (2 ^ rs.length) f u).coeff 2 =
        (AspisFuture.StageD.roundPoly
          (2 ^ (HonestFinalSumcheck.rounds iota rs _ _).length) f u).coeff 2
      rw [HonestFinalSumcheck.rounds_length]

/-- The four pairing-construction attachments of `arithmetic_complete` for one data value. -/
def Q0Facts (data : MatchingSupport.Data EW) (q0 : Fin 1024 → EW) : Prop :=
  data.p0 = RoundPairing.roundPolynomial (n := 256) q0
      (FunctionalWeights.weights data.F data.F0 data.kappa) ∧
  data.p1 = RoundPairing.roundPolynomial (n := 64)
      (RoundPairing.primalFold (n := 256) data.alpha0 q0)
      (RoundPairing.dualFold (n := 256) data.alpha0
        (FunctionalWeights.weights data.F data.F0 data.kappa)) ∧
  data.f = RoundPairing.primalFold (n := 64) data.alpha1
      (RoundPairing.primalFold (n := 256) data.alpha0 q0) ∧
  JointFunctionalBinding.claimedValue data.Y data.c0 data.gamma data.kappa =
      RoundPairing.dot q0 (FunctionalWeights.weights data.F data.F0 data.kappa)

/-- Payload level: the opening construction's data satisfies `Q0Facts` at `batch coeffs gamma`,
for arbitrary attached words, whenever the functionals are the construction's. -/
theorem q0_payload (D : MatchingSupport.Data EW) (coeffs : Coeffs) (rows : Rows)
    (g k a0 a1 : WideExact) (rt : State)
    (W : Fin 29 → InitialWord WideExact) (V' : FinalWord WideExact)
    (F' : Fin 6 → ConcreteBinding.Functional WideExact) (F0' : ConcreteBinding.Functional WideExact)
    (hD : D = SelectedOpeningData.data (payloads coeffs rows g k a0 a1 rt) W V' F' F0' g k a0 a1)
    (hF : F' = F rows) (hF0 : F0' = F0 rows) :
    Q0Facts D (batch coeffs g) := by
  subst hD hF hF0
  refine ⟨first_read coeffs rows g k, second_read coeffs rows g k a0 rt, ?_,
    claimed_dot coeffs rows g k⟩
  show final coeffs g a0 a1 = RoundPairing.primalFold (n := 64) a1
    (RoundPairing.primalFold (n := 256) a0 (batch coeffs g))
  unfold final q1
  rfl

variable (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)

theorem constructed_q0 : Q0Facts (HonestAcceptedWitnessData.data d n0 n1 n2) (batch (m d) gamma) := by
  unfold HonestAcceptedWitnessData.data
  rw [opening_eq]
  exact q0_payload _ (m d) (HonestOpeningRows.rows zeroCS 0 0) gamma 0 0 0 (roots d 2) _ _ _ _ rfl
    (view_functionals (selected d zeroCS (roots d 2) (roots d 0) (semantic d) salts n0 n1 n2
      (HonestFinalPairs.pairs d)) (semantic d)).1
    (view_functionals (selected d zeroCS (roots d 2) (roots d 0) (semantic d) salts n0 n1 n2
      (HonestFinalPairs.pairs d)) (semantic d)).2

theorem constructed_match0 (k : Fin 22) :
    MatchingSupport.match0 (HonestAcceptedWitnessData.data d n0 n1 n2) (HonestMergedOrder.queries k) := by
  unfold HonestAcceptedWitnessData.data
  rw [opening_eq]
  exact match_first d zeroCS (roots d 2) (roots d 0) (semantic d) salts n0 n1 n2
    (HonestFinalPairs.pairs d) k

theorem constructed_match1 (k : Fin 22) :
    MatchingSupport.match1 (HonestAcceptedWitnessData.data d n0 n1 n2) (HonestMergedOrder.queries k) := by
  unfold HonestAcceptedWitnessData.data
  rw [opening_eq]
  exact match_second d zeroCS (roots d 2) (roots d 0) (semantic d) salts n0 n1 n2
    (HonestFinalPairs.pairs d) k

theorem constructed_rounds :
    HonestFinalPairs.rounds d = HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK (fun _ => 0)
      (HonestAcceptedWitnessData.data d n0 n1 n2) HonestMergedOrder.queries 0 0 := by
  unfold HonestAcceptedWitnessData.data
  rw [opening_eq]
  exact (HonestFinalPairs.rounds_agree d (roots d 2) (roots d 0) (semantic d) salts n0 n1 n2
    (HonestFinalPairs.pairs d)).symm

/-- Every attachment of `arithmetic_complete`, plus the relation, at one tuple. -/
def AllAttachments (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW) (q0 : Fin 1024 → EW) : Prop :=
  SpendRelation.Rspend x w ∧
  SemanticPublicWire.parsePublic tr.statement.pubBytes = some x ∧
  queries (AspisOneTx.take33 tr) = some q ∧
  (∃ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j) ∧
  LiteralMatchingData.read ((typedRows p q tr).take 33) = some data ∧
  R3SemanticRemainingJoins.EquationEndpoint x ((typedRows p q tr).take 33) data ∧
  Q0Facts data q0 ∧
  (∀ k, MatchingSupport.match0 data (q k)) ∧
  (∀ k, MatchingSupport.match1 data (q k)) ∧
  (∀ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j →
    FinalRows (typedRows p q tr) data q (SelectedChallengeMap.rhoOf j.rho))

/-- NON-VACUITY: the constructed spend satisfies all attachments jointly. -/
theorem constructed_attachments (D : LiteralByteProtocol.Decoder) :
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      AllAttachments (HonestSpend.statement d) (HonestSpend.witness d) (stored d n0 n1 n2)
        HonestMergedOrder.queries (LiteralTranscript.erasePrefix (run D d n0 n1 n2))
        (HonestAcceptedWitnessData.data d n0 n1 n2) (batch (m d) gamma) := by
  obtain ⟨n0,n1,n2,_,hq,_,_,i,hi,hd,hfields,_,h33⟩ := HonestWitnessReadRun.constructed D d
  refine ⟨n0, n1, n2, ?_⟩
  let p := stored d n0 n1 n2
  let P := run D d n0 n1 n2
  let tr := LiteralTranscript.erasePrefix P
  let rs := typedRows p HonestMergedOrder.queries tr
  have hmatch : LiteralMatchingData.read (rs.take 33) = some (HonestAcceptedWitnessData.data d n0 n1 n2) := by
    rw [show rs.take 33 = typedRows p HonestMergedOrder.queries (AspisOneTx.take33 tr) from
      HonestDecisionAssembly.typed_take p HonestMergedOrder.queries tr 33, ← hd]
    exact (input_fields p HonestMergedOrder.queries (AspisOneTx.take33 tr) i hi).2
  have hpub : SemanticPublicWire.parsePublic tr.statement.pubBytes = some (HonestSpend.statement d) := by
    change SemanticPublicWire.parsePublic P.statement.pubBytes = _
    rw [AspisR33.transcript_statement]
    exact HonestPublic.parse_bytes d
  have hrho0 : ∀ j, D0InstanceAdmission.Fields (AspisOneTx.take33 tr) j → j.rho = 0 := by
    intro j hj
    have he32 := HonestRestoredOpening.erased_entry D (AspisRows40.Protocol.protocol D).extract p.wire
      (HonestPublic.protocolPublic d) (semantic d) (roots d 0)
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)
      (HonestFinalPairs.pairs d) p 32 (by omega) (by omega)
    exact HonestDecisionAssembly.fields_rho_zero _ j hj _ 0 he32
  have hz : SelectedChallengeMap.rhoOf (0 : AspisWideTower.WideExact) = 0 := rfl
  have h33typed := HonestDecisionAssembly.typed_claims_entry p HonestMergedOrder.queries P _ _ _ h33
  simp only [hrho0 i hfields, hz, hd] at h33typed
  have hcert (j : Fin 6) : ∃ mb, rs[34+j.val]? =
      some (mb,((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),0)) ∧
      AspisOneTx.decodePairS mb = some (HonestFinalPairs.pairs d j) :=
    HonestFinalPartAssembly.certificate_entry D (AspisRows40.Protocol.protocol D).extract p.wire
      (HonestPublic.protocolPublic d) (semantic d) (roots d 0)
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)
      (HonestFinalPairs.pairs d) (HonestStoredAlignment.rowTail p) p HonestMergedOrder.queries j
  refine ⟨HonestSpend.honest_public_spend d, hpub, hq, ⟨i, hfields⟩, hmatch,
    HonestWitnessEquations.semantic d n0 n1 n2 D (HonestSpend.statement d),
    constructed_q0 d n0 n1 n2, constructed_match0 d n0 n1 n2, constructed_match1 d n0 n1 n2, ?_⟩
  intro j hj
  rw [hrho0 j hj, hz]
  refine ⟨0, 0, HonestFinalPairs.rounds d, HonestFinalPairs.rounds_length d, h33typed, ?_, ?_⟩
  · intro b hb
    obtain ⟨mb, he, hdec⟩ := hcert ⟨b, hb⟩
    exact ⟨mb, 0, 0, he, hdec, HonestFinalPairs.challenge_at d ⟨b, hb⟩⟩
  · rw [constructed_rounds d n0 n1 n2]
    exact rounds_honest LiteralOpeningView.eK _ _ _

/-- `arithmetic_complete` is not vacuous: with `Honest` the relation `AllAttachments` (at the
explicit oracle), every attachment is a projection, and the relation is inhabited by every
constructed spend. The conclusion re-derives the arithmetic conjunct there. -/
theorem arithmetic_constructed (D : LiteralByteProtocol.Decoder) :
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      AspisR33.arithmeticSR33 (stored d n0 n1 n2) HonestMergedOrder.queries
        (LiteralTranscript.erasePrefix (run D d n0 n1 n2)) = true := by
  obtain ⟨n0, n1, n2, hall⟩ := constructed_attachments d D
  refine ⟨n0, n1, n2, ?_⟩
  let Honest : HonestRun := fun x w H p q tr data q0 =>
    H = HonestCausalSchedule.H ∧ AllAttachments x w p q tr data q0
  exact arithmetic_complete Honest
    (fun _ _ _ _ _ _ _ _ h => h.2.2.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.2.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.2.2.1.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.2.2.1.2.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.2.2.1.2.2.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.2.2.1.2.2.2)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.2.2.2.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.2.2.2.2.1)
    (fun _ _ _ _ _ _ _ _ h _ => h.2.2.2.2.2.2.2.2.2.2)
    _ _ HonestCausalSchedule.H _ _ _ _ _ hall.1 ⟨rfl, hall⟩ hall.2.2.1

#print axioms rounds_honest
#print axioms q0_payload
#print axioms constructed_q0
#print axioms constructed_match0
#print axioms constructed_match1
#print axioms constructed_rounds
#print axioms constructed_attachments
#print axioms arithmetic_constructed
end AspisRefine.CompleteV2.Arith
end
