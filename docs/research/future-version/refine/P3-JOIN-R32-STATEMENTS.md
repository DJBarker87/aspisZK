# Round 32 statements and definition context

Every theorem below is a mathematical model, codec or construction theorem; none is emitted-source refinement or SHA/proof provenance. All helper hypotheses remain explicit. The concrete accepted-run theorem discharges every acceptance component. Every new top theorem is audited directly and after import; full elaborated types are in final-audit-1 in P3-JOIN-R32-COMPILES.json.

## AspisHonestAcceptedRun.lean

- `AspisRefine.HonestAcceptedRun.accepted`: `docs/research/future-version/lean/refine/AspisHonestAcceptedRun.lean:22`.
- `AspisRefine.HonestAcceptedRun.model_accepted_run`: `docs/research/future-version/lean/refine/AspisHonestAcceptedRun.lean:89`.

```lean
import AspisHonestWitnessReadRun
import AspisHonestWitnessEquations
import AspisHonestFinalPartAssembly
import AspisHonestVerifyAssembly

/-! Forward acceptance of the fixed causal model witness. No acceptance,
check, semantic endpoint, collision or runtime hypothesis is supplied. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestAcceptedRun
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredDecisionDraftC4 OraclePortSelectedDraft
open HonestAcceptedWitnessData HonestCausalSchedule
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

/-- Slot bytes are constructed by the authenticated tree theorem; they carry
no assumed terminal arithmetic or acceptance. -/
theorem accepted (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data) :
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      Transport.ModelAccepts D H (HonestAcceptedWitnessData.input d n0 n1 n2) := by
  obtain ⟨n0,n1,n2,hparse,hq,_,hall,i,hi,hd,hfields,_,h33⟩ := HonestWitnessReadRun.constructed D d
  let p := stored d n0 n1 n2
  let P := run D d n0 n1 n2
  let tr := LiteralTranscript.erasePrefix P
  let rs := typedRows p HonestMergedOrder.queries tr
  have hmatch : LiteralMatchingData.read (rs.take 33) = some i.data := by
    rw [show rs.take 33 = typedRows p HonestMergedOrder.queries (AspisOneTx.take33 tr) from
      HonestDecisionAssembly.typed_take p HonestMergedOrder.queries tr 33]
    exact (input_fields p HonestMergedOrder.queries (AspisOneTx.take33 tr) i hi).2
  have he32 := HonestRestoredOpening.erased_entry D (AspisRows40.Protocol.protocol D).extract p.wire
    (HonestPublic.protocolPublic d) (semantic d) (roots d 0)
    (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)
    (HonestFinalPairs.pairs d) p 32 (by omega) (by omega)
  have hrho : i.rho = 0 := HonestDecisionAssembly.fields_rho_zero _ i hfields _ 0 he32
  have hboundary : AspisOneTx.Boundaries i.data := hd.symm ▸ HonestWitnessEquations.boundaries d n0 n1 n2
  have hsemantic : R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data :=
    hd.symm ▸ HonestWitnessEquations.semantic d n0 n1 n2 D i.decoded
  have hfirst : AspisAcceptance.FirstBatch LiteralOpeningView.eK 0 i.data HonestMergedOrder.queries :=
    hd.symm ▸ HonestWitnessEquations.first_batch d n0 n1 n2 0
  have hfinal : AspisAcceptance.FinalCheck LiteralOpeningView.eK (HonestFinalPairs.rounds d)
      (i.data.p1.eval i.data.alpha1)
      (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0 (QueryResidualBridge.values i.data HonestMergedOrder.queries))
      0 0 i.data HonestMergedOrder.queries :=
    hd.symm ▸ HonestWitnessEquations.final_check d n0 n1 n2
  have h33typed := HonestDecisionAssembly.typed_claims_entry p HonestMergedOrder.queries P _ _ _ h33
  have hz : SelectedChallengeMap.rhoOf (0 : AspisWideTower.WideExact) = 0 := rfl
  simp only [hrho,hz] at h33typed
  have hcert (j : Fin 6) : ∃ mb, rs[34+j.val]? =
      some (mb,((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),0)) ∧
      AspisOneTx.decodePairS mb = some (HonestFinalPairs.pairs d j) :=
    HonestFinalPartAssembly.certificate_entry D (AspisRows40.Protocol.protocol D).extract p.wire
      (HonestPublic.protocolPublic d) (semantic d) (roots d 0)
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)
      (HonestFinalPairs.pairs d) (HonestStoredAlignment.rowTail p) p HonestMergedOrder.queries j
  have hpart := HonestFinalPartAssembly.of_pairs d rs i.data HonestMergedOrder.queries
    (i.data.p1.eval i.data.alpha1)
    (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0 (QueryResidualBridge.values i.data HonestMergedOrder.queries))
    h33typed rfl rfl hcert hfinal
  have hverify : AspisR33.verifySR33 rs i = true := by
    apply HonestVerifyAssembly.verify rs i hmatch hboundary hsemantic
    intro q hdecode
    have hsame : q = HonestMergedOrder.queries := Option.some.inj
      (hdecode.symm.trans ((HonestDecisionAssembly.fields_queries _ i hfields).symm.trans hq))
    subst q
    simp only [hrho,hz]
    exact ⟨hfirst,hpart⟩
  have haligned := (AspisOneTx.parsedS p.wire tr p hparse).2.2.1
  have hguard : OraclePortAdmission.Guard (AspisOneTx.take33 tr) := by
    refine ⟨?_,HonestDecisionAssembly.aligned_schedule p _ haligned,i,hfields⟩
    change P.statement.tag = 2
    rw [AspisR33.transcript_statement]
    rfl
  have hlen : tr.rounds.length = 40 := by
    simp only [tr,LiteralTranscript.erasePrefix,List.length_map,P,run,AspisR33.transcript_length]
  have hdecision : (eval H (AspisR33.dV_aspisR33 p.wire tr
      (LiteralTranscript.erase (proof d n0 n1 n2 40)))).2 = true :=
    HonestDecisionAssembly.forward H p.wire tr _ p HonestMergedOrder.queries i
      hguard hlen hparse hq hall hi hverify
  refine ⟨n0,n1,n2,?_⟩
  unfold Transport.ModelAccepts AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  exact hdecision

/-- The original two-conjunct existential target, with decoder data only. -/
theorem model_accepted_run (D : LiteralByteProtocol.Decoder) :
    ∃ (oracle : Bytes → State) (i : OraclePortStoredExperimentC4.Input),
      Transport.ModelAccepts D oracle i ∧
      (eval oracle (AspisR33.exp D (.done i : OraclePortStoredExperimentC4.Prover))).2.2 = true := by
  obtain ⟨n0,n1,n2,ha⟩ := AspisRefine.HonestAcceptedRun.accepted D HonestSpend.explicitData
  let i := HonestAcceptedWitnessData.input HonestSpend.explicitData n0 n1 n2
  exact ⟨H,i,ha,(Transport.experiment_acceptance D (.done i) H).mpr ha⟩

#print axioms AspisRefine.HonestAcceptedRun.accepted
#print axioms AspisRefine.HonestAcceptedRun.model_accepted_run
end AspisRefine.HonestAcceptedRun
```

## AspisHonestAcceptedWitnessData.lean

- `AspisRefine.HonestAcceptedWitnessData.semantic_eq`: `docs/research/future-version/lean/refine/AspisHonestAcceptedWitnessData.lean:52`.
- `AspisRefine.HonestAcceptedWitnessData.opening_eq`: `docs/research/future-version/lean/refine/AspisHonestAcceptedWitnessData.lean:55`.

```lean
import AspisHonestFinalPairs
import AspisHonestWitnessPayloads
import AspisDigTransport

/-! Transparent data of the intended accepted model run. No acceptance flag
or check is stored in these definitions. Node slots remain ordinary byte data. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestAcceptedWitnessData
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestRestoredFoldChecks HonestRestoredFunctionals
open HonestCausalSchedule
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

abbrev c1 (d : HonestSpend.Data) := HonestWordPacking.c1 (w1 d)
abbrev c2 (d : HonestSpend.Data) := HonestWordPacking.c2 (w2 d)
abbrev folded (d : HonestSpend.Data) := HonestWordPacking.folded (wV d)
abbrev salts : Nat → Nat → State := fun _ _ => 0
abbrev roots (d : HonestSpend.Data) := HonestFrozenRoots.roots H (c1 d) (c2 d) (folded d) salts
abbrev semantic (d : HonestSpend.Data) :=
  HonestStoredRoots.setRoot (HonestSemanticTerminal.payloads d 0) (roots d 1)
abbrev opening (d : HonestSpend.Data) :=
  HonestStoredRoots.setFoldedRoot (openingData d zeroCS 0) (roots d 2)

abbrev stored (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :=
  HonestStoredRoots.result (roots d 0) (roots d 1) (roots d 2)
    (HonestSemanticTerminal.payloads d 0) (openingData d zeroCS 0)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d)

abbrev proof (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :=
  HonestCausalSchedule.proof (semantic d) (roots d 0) (w1 d) (w2 d) (wV d)
    (HonestCertificate.tail (HonestFinalPairs.pairs d) (HonestStoredAlignment.rowTail (stored d n0 n1 n2)))

/-- Corrected public carrier, full stored bytes, and causal message family. -/
def input (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) : OraclePortStoredExperimentC4.Input :=
  ⟨HonestPublic.protocolPublic d,proof d n0 n1 n2,(stored d n0 n1 n2).wire⟩

abbrev run (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :=
  AspisR33.transcriptR33 (AspisR33.pr D) (stored d n0 n1 n2).wire H
    (HonestPublic.protocolPublic d) (proof d n0 n1 n2) 40

abbrev data (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :=
  HonestRestoredMatching.data (roots d 0) (semantic d) (opening d)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d) HonestMergedOrder.queries

theorem semantic_eq (d : HonestSpend.Data) : semantic d = HonestSemanticTerminal.payloads d (roots d 1) :=
  HonestWitnessPayloads.semantic_root ..

theorem opening_eq (d : HonestSpend.Data) : opening d = openingData d zeroCS (roots d 2) :=
  HonestWitnessPayloads.folded_root ..

#print axioms semantic_eq
#print axioms opening_eq
end AspisRefine.HonestAcceptedWitnessData
```

## AspisHonestBoundaryAssembly.lean

- `AspisRefine.HonestBoundaryAssembly.same_payload`: `docs/research/future-version/lean/refine/AspisHonestBoundaryAssembly.lean:17`.
- `AspisRefine.HonestBoundaryAssembly.of_pairing`: `docs/research/future-version/lean/refine/AspisHonestBoundaryAssembly.lean:26`.

```lean
import AspisHonestTowerOperations

/-! Symbolic projection facts for the two scalar boundary conjuncts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestBoundaryAssembly
open AspisR1 AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
attribute [local instance] Classical.propDecidable
abbrev Data := MatchingSupport.Data WideExact
abbrev Pairing (d : Data) := MatchingSupport.AcceptedPairing d
abbrev Functional := ConcreteBinding.Functional WideExact
attribute [local irreducible] QuadraticAlgebra.instField ZMod.instField
attribute [local irreducible] RoundPairing.quarter TwoRoundComparison.boundary

theorem same_payload (o : SelectedOpeningData.Payloads)
    (W W' : Fin 29 → InitialWord WideExact) (V V' : FinalWord WideExact)
    (F F' : Fin 6 → Functional)
    (F0 F0' : Functional) (gamma kappa alpha0 alpha1 : WideExact) :
    AspisOneTx.Boundaries (SelectedOpeningData.data o W V F F0 gamma kappa alpha0 alpha1) =
      AspisOneTx.Boundaries (SelectedOpeningData.data o W' V' F' F0' gamma kappa alpha0 alpha1) := by
  unfold AspisOneTx.Boundaries SelectedOpeningData.data
  rfl

theorem of_pairing (d : Data)
    (h : Pairing d) : AspisOneTx.Boundaries d := by
  unfold AspisOneTx.Boundaries
  unfold Pairing MatchingSupport.AcceptedPairing at h
  exact ⟨h.2.1.trans (HonestTowerOperations.wide_mul _ _),
    h.2.2.trans (HonestTowerOperations.wide_mul _ _)⟩

#print axioms of_pairing
#print axioms same_payload
end AspisRefine.HonestBoundaryAssembly
```

## AspisHonestDecisionAssembly.lean

- `AspisRefine.HonestDecisionAssembly.typed_take`: `docs/research/future-version/lean/refine/AspisHonestDecisionAssembly.lean:15`.
- `AspisRefine.HonestDecisionAssembly.aligned_schedule`: `docs/research/future-version/lean/refine/AspisHonestDecisionAssembly.lean:22`.
- `AspisRefine.HonestDecisionAssembly.typed_claims_entry`: `docs/research/future-version/lean/refine/AspisHonestDecisionAssembly.lean:44`.
- `AspisRefine.HonestDecisionAssembly.typed_payload_entry`: `docs/research/future-version/lean/refine/AspisHonestDecisionAssembly.lean:52`.
- `AspisRefine.HonestDecisionAssembly.fields_queries`: `docs/research/future-version/lean/refine/AspisHonestDecisionAssembly.lean:60`.
- `AspisRefine.HonestDecisionAssembly.fields_rho_zero`: `docs/research/future-version/lean/refine/AspisHonestDecisionAssembly.lean:66`.
- `AspisRefine.HonestDecisionAssembly.forward`: `docs/research/future-version/lean/refine/AspisHonestDecisionAssembly.lean:74`.

```lean
import AspisR33Decision
import AspisHonestDerivedReadRun
import AspisHonestSemanticEquations

/-! Symbolic admission/reader plumbing for the terminal decision. The local
observations supplied to these helpers are constructed by the run consumer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestDecisionAssembly
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
attribute [local instance] Classical.propDecidable

theorem typed_take (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (n : Nat) : (typedRows p q tr).take n = typedRows p q ⟨tr.statement,tr.rounds.take n⟩ := by
  apply List.ext_getElem?
  intro i
  simp only [typedRows,List.getElem?_take,List.getElem?_mapIdx]
  split <;> simp only [Option.map_none]

theorem aligned_schedule (p : Parsed) (tr : RawCutTranscriptRun.ErasedPrefix)
    (ha : Aligned p tr) : D0ScheduleAdmission.Schedule tr := by
  obtain ⟨_,_,hlen,hfirst,rows⟩ := ha
  obtain ⟨root,c0,h0,_⟩ := hfirst
  refine ⟨hlen,?_⟩
  intro i m c he
  have hi : i < 33 := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at he
    contradiction
  by_cases hz : i = 0
  · subst i
    rw [h0] at he
    cases Option.some.inj he
    trivial
  · obtain ⟨bs,c',hrow,_⟩ := rows i (by omega) hi
    rw [hrow] at he
    cases Option.some.inj he
    cases i with
    | zero => exact False.elim (hz rfl)
    | succ i => trivial

theorem typed_claims_entry (p : Parsed) (q : Fin 22 → Fin 262144) (P : LiteralTranscript.Prefix)
    (a b : AspisWideTower.WideExact) (ch : LiteralTranscript.Challenge)
    (he : P.rounds[33]? = some (AspisR33.claimsMessage a b,ch)) :
    (typedRows p q (LiteralTranscript.erasePrefix P))[33]? = some (AspisR33.claimsMessage a b,ch) := by
  simp only [typedRows,List.getElem?_mapIdx,LiteralTranscript.erasePrefix,List.getElem?_map,
    he,Option.map_some]
  rfl

theorem typed_payload_entry (p : Parsed) (q : Fin 22 → Fin 262144) (P : LiteralTranscript.Prefix)
    (i : Nat) (m : SelectedTranscriptParams.Message) (ch : LiteralTranscript.Challenge)
    (h2 : i ≠ 2) (h30 : i ≠ 30)
    (he : P.rounds[i]? = some (.payload m,ch)) :
    (typedRows p q (LiteralTranscript.erasePrefix P))[i]? = some (.payload m,ch) := by
  simp only [typedRows,List.getElem?_mapIdx,LiteralTranscript.erasePrefix,List.getElem?_map,
    he,Option.map_some,LiteralTranscript.erase,restore,ite_eq_right h2,ite_eq_right h30]

theorem fields_queries (tr : RawCutTranscriptRun.ErasedPrefix)
    (i : RecordedBinaryExperimentBin.SourceInputs) (hf : D0InstanceAdmission.Fields tr i) :
    queries tr = LiteralQueryRead.decode i.queryBytes := by
  rw [queries,hf.2.1]
  rfl

theorem fields_rho_zero (tr : RawCutTranscriptRun.ErasedPrefix)
    (i : RecordedBinaryExperimentBin.SourceInputs) (hf : D0InstanceAdmission.Fields tr i)
    (m : RawCutTranscriptRun.ErasedMessage) (st : State)
    (he : tr.rounds[32]? = some (m,((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),st))) :
    i.rho = 0 := by
  have hc := congrArg (fun mc => mc.2.1) (Option.some.inj (hf.2.2.1.symm.trans he))
  exact TranscriptView.Value.ordinary.inj hc

theorem forward (H : Bytes → State) (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) (p : Parsed) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (hg : OraclePortAdmission.Guard (AspisOneTx.take33 tr)) (hl : tr.rounds.length = 40)
    (hp : AspisOneTx.parseReachedS stored tr = some p)
    (hq : queries (AspisOneTx.take33 tr) = some q)
    (hm : (eval H (AspisOneTx.verifyMergedAll p q)).2 = true)
    (hi : input p q (AspisOneTx.take33 tr) = some i)
    (hv : AspisR33.verifySR33 (typedRows p q tr) i = true) :
    (eval H (AspisR33.dV_aspisR33 stored tr m)).2 = true := by
  rw [AspisR33.dV_aspisR33,ite_eq_left (And.intro hg hl),hp,hq,eval_bind]
  change (eval H (AspisOneTx.verifyMergedAll p q)).2 && AspisR33.arithmeticSR33 p q tr = true
  rw [hm,Bool.true_and,AspisR33.arithmeticSR33,hi]
  exact hv

#print axioms forward
#print axioms fields_queries
#print axioms fields_rho_zero
#print axioms typed_take
#print axioms aligned_schedule
#print axioms typed_claims_entry
#print axioms typed_payload_entry
end AspisRefine.HonestDecisionAssembly
```

## AspisHonestDerivedReadRun.lean

- `AspisRefine.HonestDerivedReadRun.constructed`: `docs/research/future-version/lean/refine/AspisHonestDerivedReadRun.lean:19`.

```lean
import AspisHonestAuthenticatedReadRun

/-! Successful actual causal row-33 read and constructor on the same parsed,
authenticated run. No terminal equation or acceptance is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestDerivedReadRun
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings HonestStoredOpening
open HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

theorem constructed (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (pairs : Fin 6 → HonestCertificate.Pair) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord) :
    let root := HonestFrozenRoots.roots H c1 c2 v s
    let sem := HonestStoredRoots.setRoot p (root 1)
    let opening := HonestStoredRoots.setFoldedRoot o (root 2)
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
      let P := HonestRestoredOpening.run D E (root 0) (HonestPublic.protocolPublic d)
        sem opening c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
      let tr := LiteralTranscript.erasePrefix P
      AspisOneTx.parseReachedS result.wire tr = some result ∧
      queries (AspisOneTx.take33 tr) = some HonestMergedOrder.queries ∧
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll result HonestMergedOrder.queries)).2 = true ∧
      ∃ i, input result HonestMergedOrder.queries (AspisOneTx.take33 tr) = some i ∧
        i.data = HonestRestoredMatching.data (root 0) sem opening c1 c2 v s n0 n1 n2 pairs HonestMergedOrder.queries ∧
        D0InstanceAdmission.Fields (AspisOneTx.take33 tr) i ∧
        AspisR33.read33 result.wire P = some (i.data.p1.eval i.data.alpha1,
          AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data HonestMergedOrder.queries)) ∧
        P.rounds[33]? = some (AspisR33.claimsMessage (i.data.p1.eval i.data.alpha1)
          (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data HonestMergedOrder.queries)),
          challenge (HonestPublic.protocolPublic d) 33) := by
  dsimp only
  let root := HonestFrozenRoots.roots H c1 c2 v s
  let sem := HonestStoredRoots.setRoot p (root 1)
  let opening := HonestStoredRoots.setFoldedRoot o (root 2)
  obtain ⟨n0,n1,n2,hparse,hq,hall,hall',i,hi,hd,hf⟩ :=
    HonestAuthenticatedReadRun.constructed D E d p o c1 c2 v s pairs word1 word2 wordV
  let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
  let P := HonestRestoredOpening.run D E (root 0) (HonestPublic.protocolPublic d)
    sem opening c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
  have hr := AspisR33.read33Bytes_of_input result.wire (LiteralTranscript.erasePrefix P)
    result HonestMergedOrder.queries i hparse hq hi
  have hr' : AspisR33.read33 result.wire P = some (i.data.p1.eval i.data.alpha1,
      AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
        (QueryResidualBridge.values i.data HonestMergedOrder.queries)) := hr
  have hpref := (AspisR33.read33_end (AspisR33.protocolR33 D E) result.wire H
    (HonestPublic.protocolPublic d)
    (proof sem (root 0) word1 word2 wordV (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail result)))).symm.trans hr'
  have he := entry D E result.wire (HonestPublic.protocolPublic d) sem (root 0)
    word1 word2 wordV (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail result))
    40 33 (by omega) (by omega)
  rw [message,AspisR33.message_33,AspisR33.derived33_success _ _ _ _ hpref] at he
  exact ⟨n0,n1,n2,hparse,hq,hall,hall',i,hi,hd,hf,hr',he⟩

#print axioms constructed
end AspisRefine.HonestDerivedReadRun
```

## AspisHonestFibreTransport.lean

- `AspisRefine.HonestFibreTransport.first`: `docs/research/future-version/lean/refine/AspisHonestFibreTransport.lean:13`.
- `AspisRefine.HonestFibreTransport.batched`: `docs/research/future-version/lean/refine/AspisHonestFibreTransport.lean:20`.
- `AspisRefine.HonestFibreTransport.second`: `docs/research/future-version/lean/refine/AspisHonestFibreTransport.lean:29`.

```lean
import AspisHonestOpeningMatches

/-! Symbolic locality of the two encoder folds. Only the four reached symbols
are used; equality of entire committed words is unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFibreTransport
open AspisR1 AspisPool.AlgorithmicCircleDecoderV7
open AspisV5ComponentCConcreteFoldLinearity
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod AspisCircleGroupOrder.P) K]

theorem first (alpha : K) (f g : InitialWord K) (u : Fin 262144)
    (h : ∀ slot, f (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) =
      g (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot)) :
    FirstFold.foldWord alpha f u = FirstFold.foldWord alpha g u := by
  have hf : FirstFold.fibre f u = FirstFold.fibre g u := funext h
  simp only [FirstFold.foldWord, FirstFold.channels, hf]

theorem batched (gamma : K) (W W' : Fin 29 → InitialWord K) (u : Fin 262144)
    (h : ∀ lane slot, W lane (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) =
      W' lane (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot)) (slot : Fin 4) :
    TwoFoldExtraction.batchedWord W gamma (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) =
      TwoFoldExtraction.batchedWord W' gamma (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) := by
  unfold TwoFoldExtraction.batchedWord AspisV6Width29CorrelatedAgreement.width29CurveValue
  exact congrArg (fun values => AspisV6Width29CorrelatedAgreement.width29Batch values gamma)
    (funext (fun lane => h lane slot))

theorem second (alpha : K) (V V' : FinalWord K) (u : Fin 65536)
    (h : ∀ slot, V (AspisR1.childIndex u slot) = V' (AspisR1.childIndex u slot)) :
    AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels V) alpha u =
    AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels V') alpha u := by
  have hf : (fun slot => V (AspisR1.childIndex u slot)) =
      (fun slot => V' (AspisR1.childIndex u slot)) := funext h
  simp only [AspisV5FriDegreeThreeCorrelatedAgreement.curveValue, SecondFoldRestoration.channels, hf]

#print axioms first
#print axioms batched
#print axioms second
end AspisRefine.HonestFibreTransport
```

## AspisHonestFinalPairs.lean

- `AspisRefine.HonestFinalPairs.rounds_length`: `docs/research/future-version/lean/refine/AspisHonestFinalPairs.lean:21`.
- `AspisRefine.HonestFinalPairs.rounds_congr`: `docs/research/future-version/lean/refine/AspisHonestFinalPairs.lean:27`.
- `AspisRefine.HonestFinalPairs.rounds_of_functionals`: `docs/research/future-version/lean/refine/AspisHonestFinalPairs.lean:41`.
- `AspisRefine.HonestFinalPairs.rounds_agree`: `docs/research/future-version/lean/refine/AspisHonestFinalPairs.lean:59`.
- `AspisRefine.HonestFinalPairs.challenges`: `docs/research/future-version/lean/refine/AspisHonestFinalPairs.lean:68`.
- `AspisRefine.HonestFinalPairs.challenge_at`: `docs/research/future-version/lean/refine/AspisHonestFinalPairs.lean:71`.

```lean
import AspisHonestRestoredFinalChecks

/-! Fix the certificate pairs independently of roots, slots and certificate
bytes. Their final equations follow by symbolic field projections. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestFinalPairs
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestOpeningFolds HonestRestoredFoldChecks HonestRestoredFunctionals
attribute [local instance] Classical.propDecidable

abbrev ideal (d : HonestSpend.Data) := HonestOpeningMatches.matching (m d)
  (HonestOpeningRows.rows zeroCS 0 0) gamma 0 0 0 0

def rounds (d : HonestSpend.Data) := HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK
  (fun _ => 0) (ideal d) HonestMergedOrder.queries 0 0

theorem rounds_length (d : HonestSpend.Data) : (rounds d).length = 6 :=
  HonestOpeningFinalChecks.rounds6_length ..

def pairs (d : HonestSpend.Data) (i : Fin 6) : HonestCertificate.Pair :=
  ((rounds d)[i.val]'(by rw [rounds_length]; exact i.isLt)).2

theorem rounds_congr (iota : AspisV8R15.ExactTowerBase.QM31Exact →+* WideExact)
    (ch : Fin 6 → AspisV8R15.ExactTowerBase.QM31Exact)
    (a b : MatchingSupport.Data WideExact) (q : Fin 22 → Fin 262144)
    (rho lam : AspisV8R15.ExactTowerBase.QM31Exact)
    (hf : a.f = b.f) (hw : AspisAcceptance.relW a = AspisAcceptance.relW b) :
    HonestOpeningFinalChecks.rounds6 iota ch a q rho lam =
      HonestOpeningFinalChecks.rounds6 iota ch b q rho lam := by
  unfold HonestOpeningFinalChecks.rounds6
  have hu : AspisAcceptance.uvecg iota a q rho lam = AspisAcceptance.uvecg iota b q rho lam := by
    unfold AspisAcceptance.uvecg
    rw [hw]
  exact congrArg₂ (HonestFinalSumcheck.rounds iota (List.ofFn ch))
    (congrArg AspisAcceptance.natVec hf) hu

theorem rounds_of_functionals (coeffs : Coeffs) (rows : Rows)
    (g k a0 a1 : WideExact) (rt : State)
    (W : Fin 29 → InitialWord WideExact) (V' : FinalWord WideExact)
    (F' : Fin 6 → ConcreteBinding.Functional WideExact) (F0' : ConcreteBinding.Functional WideExact)
    (hF : F' = F rows) (hF0 : F0' = F0 rows)
    (rho lam : AspisV8R15.ExactTowerBase.QM31Exact)
    (ch : Fin 6 → AspisV8R15.ExactTowerBase.QM31Exact) :
    HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK ch
      (SelectedOpeningData.data (payloads coeffs rows g k a0 a1 rt) W V' F' F0' g k a0 a1)
      HonestMergedOrder.queries rho lam =
    HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK ch
      (HonestOpeningMatches.matching coeffs rows g k a0 a1 0) HonestMergedOrder.queries rho lam := by
  apply rounds_congr
  · rfl
  · have hw := congrArg₂ (fun F F0 => FunctionalWeights.weights F F0 k) hF hF0
    exact congrArg (fun weight => RoundPairing.dualFold (n := 64) a1
      (RoundPairing.dualFold (n := 256) a0 weight)) hw

theorem rounds_agree (d : HonestSpend.Data) (root r0 : State) (p : SemanticPrefixCodec.Full)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (cert : Fin 6 → HonestCertificate.Pair) :
    HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK (fun _ => 0)
      (data d zeroCS root r0 p s n0 n1 n2 cert) HonestMergedOrder.queries 0 0 = rounds d := by
  apply rounds_of_functionals (m d) (HonestOpeningRows.rows zeroCS 0 0) gamma 0 0 0 root
  · exact (view_functionals (selected d zeroCS root r0 p s n0 n1 n2 cert) p).1
  · exact (view_functionals (selected d zeroCS root r0 p s n0 n1 n2 cert) p).2

theorem challenges (d : HonestSpend.Data) : (rounds d).map Prod.fst = List.ofFn (fun _ : Fin 6 => (0 : AspisV8R15.ExactTowerBase.QM31Exact)) :=
  HonestFinalSumcheck.challenges_read ..

theorem challenge_at (d : HonestSpend.Data) (i : Fin 6) :
    ((rounds d)[i.val]'(by rw [rounds_length]; exact i.isLt)).1 = 0 := by
  have h := congrArg (fun xs => xs[i.val]?) (challenges d)
  rw [List.getElem?_map,List.getElem?_eq_getElem (by rw [rounds_length]; exact i.isLt)] at h
  simp only [Option.map_some,List.getElem?_ofFn,dite_eq_left i.isLt] at h
  exact Option.some.inj h

#print axioms rounds_congr
#print axioms rounds_length
#print axioms rounds_of_functionals
#print axioms rounds_agree
#print axioms challenges
#print axioms challenge_at
end AspisRefine.HonestFinalPairs
```

## AspisHonestFinalPartAssembly.lean

- `AspisRefine.HonestFinalPartAssembly.certificate_entry`: `docs/research/future-version/lean/refine/AspisHonestFinalPartAssembly.lean:15`.
- `AspisRefine.HonestFinalPartAssembly.of_pairs`: `docs/research/future-version/lean/refine/AspisHonestFinalPartAssembly.lean:37`.

```lean
import AspisR33Decision
import AspisHonestFinalPairs
import AspisHonestDecisionAssembly

/-! Canonical certificate readback on the actual causal rows, and symbolic
assembly of the unchanged R33 final predicate from its local observations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFinalPartAssembly
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

theorem certificate_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full) (root : State)
    (w1 : LiteralTranscript.C1Word) (w2 : LiteralTranscript.C2Word) (wV : LiteralTranscript.VWord)
    (cert : Fin 6 → HonestCertificate.Pair) (rest : Nat → SelectedTranscriptParams.Message)
    (parsed : Parsed) (q : Fin 22 → Fin 262144) (i : Fin 6) :
    let P := transcript D E stored pub p root w1 w2 wV (HonestCertificate.tail cert rest) 40
    ∃ mb, (typedRows parsed q (LiteralTranscript.erasePrefix P))[34+i.val]? =
      some (mb,((.ordinary 0 : TranscriptView.Value WideExact),0)) ∧
      AspisOneTx.decodePairS mb = some (cert i) := by
  dsimp only
  have hi := i.isLt
  have he := entry D E stored pub p root w1 w2 wV (HonestCertificate.tail cert rest)
    40 (34+i.val) (by omega) (by omega)
  rw [message,AspisR33.message_off33 D E stored _ (34+i.val) _ (by omega)] at he
  simp only [proof,dite_eq_right (by omega : ¬ (34+i.val < 25)),
    ite_eq_right (by omega : 34+i.val ≠ 30)] at he
  have ht := HonestDecisionAssembly.typed_payload_entry parsed q _ (34+i.val)
    (HonestCertificate.tail cert rest (34+i.val)) (challenge pub (34+i.val)) (by omega) (by omega) he
  refine ⟨_,?_,HonestCertificate.tail_decode cert rest i⟩
  simpa only [challenge,ite_eq_right (by omega : 34+i.val ≠ 26),
    ite_eq_right (by omega : 34+i.val ≠ 31),ite_eq_right (by omega : 34+i.val ≠ 27)] using ht

theorem of_pairs (d : HonestSpend.Data) (rs : AspisAcceptance.Rounds)
    (data : MatchingSupport.Data WideExact) (q : Fin 22 → Fin 262144) (a b : WideExact)
    (h33 : rs[33]? = some (AspisR33.claimsMessage a b,((.ordinary 0 : TranscriptView.Value WideExact),0)))
    (ha : a = data.p1.eval data.alpha1)
    (hb : b = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0 (QueryResidualBridge.values data q))
    (hcert : ∀ i : Fin 6, ∃ mb, rs[34+i.val]? =
      some (mb,((.ordinary 0 : TranscriptView.Value WideExact),0)) ∧
      AspisOneTx.decodePairS mb = some (HonestFinalPairs.pairs d i))
    (hfinal : AspisAcceptance.FinalCheck LiteralOpeningView.eK (HonestFinalPairs.rounds d)
      a b 0 0 data q) : AspisR33.FinalPartR33 rs data q 0 := by
  refine ⟨AspisR33.claimsMessage a b,0,0,a,b,HonestFinalPairs.rounds d,
    HonestFinalPairs.rounds_length d,h33,rfl,AspisR33.decodePairS_claimsMessage a b,ha,hb,?_,hfinal⟩
  intro i hi
  obtain ⟨mb,he,hd⟩ := hcert ⟨i,hi⟩
  exact ⟨mb,0,0,he,hd,HonestFinalPairs.challenge_at d ⟨i,hi⟩⟩

#print axioms certificate_entry
#print axioms of_pairs
end AspisRefine.HonestFinalPartAssembly
```

## AspisHonestRestoredBoundaries.lean

- `AspisRefine.HonestRestoredBoundaries.boundaries`: `docs/research/future-version/lean/refine/AspisHonestRestoredBoundaries.lean:20`.
- `AspisRefine.HonestRestoredBoundaries.restored`: `docs/research/future-version/lean/refine/AspisHonestRestoredBoundaries.lean:34`.

```lean
import AspisHonestRestoredMatching
import AspisHonestOpeningConstruction
import AspisHonestBoundaryAssembly

/-! The two terminal boundary equations for restored matching data. Word and
functional agreement is unnecessary for these scalar equations and remains
necessary for the other terminal conjuncts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredBoundaries
open AspisR1 AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestOpeningClaims HonestOpeningFolds
attribute [local instance] Classical.propDecidable

/-- Scalar boundaries hold for the constructed coefficients under arbitrary
attached words and functionals; no boundary equation is a premise. -/
theorem boundaries (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : State) (W : Fin 29 → InitialWord WideExact) (V : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact) :
    AspisOneTx.Boundaries (SelectedOpeningData.data
      (payloads m r gamma kappa alpha0 alpha1 root) W V F F0 gamma kappa alpha0 alpha1) := by
  have h := HonestBoundaryAssembly.of_pairing _
    (HonestOpeningMatches.pairing m r gamma kappa alpha0 alpha1 root)
  rw [HonestBoundaryAssembly.same_payload (payloads m r gamma kappa alpha0 alpha1 root)
    W (HonestOpeningMatches.W m) V (HonestOpeningFolds.V m gamma alpha0)
    F (HonestOpeningClaims.F r) F0 (HonestOpeningClaims.F0 r)]
  exact h

/-- Actual byte-restored matching data has both boundaries after the typed
opening values are instantiated jointly to the honest coefficient construction. -/
theorem restored (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (root r0 : State) (p : SemanticPrefixCodec.Full)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (q : Fin 22 → Fin 262144) :
    AspisOneTx.Boundaries (HonestRestoredMatching.data r0 p
      (HonestOpeningConstruction.data d cs 0 0 (R0C.ModuloField.gamma 0) 0 0 0 root)
      c1 c2 v s n0 n1 n2 pairs q) := by
  exact boundaries (HonestOpeningConstruction.coeffs d) (HonestOpeningRows.rows cs 0 0)
    (R0C.ModuloField.gamma 0) 0 0 0 root _ _ _ _

#print axioms boundaries
#print axioms restored
end AspisRefine.HonestRestoredBoundaries
```

## AspisHonestRestoredFinalChecks.lean

- `AspisRefine.HonestRestoredFinalChecks.pairing_of_functionals`: `docs/research/future-version/lean/refine/AspisHonestRestoredFinalChecks.lean:20`.
- `AspisRefine.HonestRestoredFinalChecks.pairing`: `docs/research/future-version/lean/refine/AspisHonestRestoredFinalChecks.lean:38`.
- `AspisRefine.HonestRestoredFinalChecks.final_check`: `docs/research/future-version/lean/refine/AspisHonestRestoredFinalChecks.lean:43`.

```lean
import AspisHonestRestoredFoldChecks
import AspisHonestRestoredFunctionals
import AspisHonestRestoredBoundaries

/-! Pairing and final sumcheck equations for the actual byte-selected matching
data. Functional agreement is proved from the reached zero semantic values. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredFinalChecks
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestOpeningFolds HonestRestoredFoldChecks
open HonestRestoredFunctionals
attribute [local instance] Classical.propDecidable

/-- Symbolic payload-level theorem: words do not occur in the pairing
predicate. Both functional identities are local observations, not checks. -/
theorem pairing_of_functionals (coeffs : Coeffs) (rows : Rows)
    (g k a0 a1 : WideExact) (rt : State)
    (W : Fin 29 → InitialWord WideExact) (V' : FinalWord WideExact)
    (F' : Fin 6 → ConcreteBinding.Functional WideExact) (F0' : ConcreteBinding.Functional WideExact)
    (hF : F' = F rows) (hF0 : F0' = F0 rows) :
    MatchingSupport.AcceptedPairing (SelectedOpeningData.data (payloads coeffs rows g k a0 a1 rt)
      W V' F' F0' g k a0 a1) := by
  subst F'
  subst F0'
  exact (SelectedOpeningPairing.acceptedPairing_iff_coefficientChecks _ W V' _ _ _ _ _ _).2
    (coefficient_checks coeffs rows g k a0 a1 rt)

variable (d : HonestSpend.Data) (root r0 : State) (p : SemanticPrefixCodec.Full)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev actual := data d zeroCS root r0 p s n0 n1 n2 pairs

theorem pairing : MatchingSupport.AcceptedPairing (actual d root r0 p s n0 n1 n2 pairs) := by
  apply pairing_of_functionals (m d) (HonestOpeningRows.rows zeroCS 0 0) gamma 0 0 0 root
  · exact (view_functionals (selected d zeroCS root r0 p s n0 n1 n2 pairs) p).1
  · exact (view_functionals (selected d zeroCS root r0 p s n0 n1 n2 pairs) p).2

theorem final_check (rho lam : AspisV8R15.ExactTowerBase.QM31Exact)
    (ch : Fin 6 → AspisV8R15.ExactTowerBase.QM31Exact) :
    AspisAcceptance.FinalCheck LiteralOpeningView.eK
      (HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK ch
        (actual d root r0 p s n0 n1 n2 pairs) HonestMergedOrder.queries rho lam)
      ((actual d root r0 p s n0 n1 n2 pairs).p1.eval (actual d root r0 p s n0 n1 n2 pairs).alpha1)
      (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK rho
        (QueryResidualBridge.values (actual d root r0 p s n0 n1 n2 pairs) HonestMergedOrder.queries))
      lam rho (actual d root r0 p s n0 n1 n2 pairs) HonestMergedOrder.queries :=
  HonestOpeningFinalChecks.actual_claims_final _ _ _ _ _ _
    (pairing d root r0 p s n0 n1 n2 pairs)
    (match_second d zeroCS root r0 p s n0 n1 n2 pairs)

#print axioms pairing_of_functionals
#print axioms pairing
#print axioms final_check
end AspisRefine.HonestRestoredFinalChecks
```

## AspisHonestRestoredFoldChecks.lean

- `AspisRefine.HonestRestoredFoldChecks.word_fibre`: `docs/research/future-version/lean/refine/AspisHonestRestoredFoldChecks.lean:36`.
- `AspisRefine.HonestRestoredFoldChecks.match_first`: `docs/research/future-version/lean/refine/AspisHonestRestoredFoldChecks.lean:47`.
- `AspisRefine.HonestRestoredFoldChecks.second_of_fibres`: `docs/research/future-version/lean/refine/AspisHonestRestoredFoldChecks.lean:62`.
- `AspisRefine.HonestRestoredFoldChecks.match_second`: `docs/research/future-version/lean/refine/AspisHonestRestoredFoldChecks.lean:74`.
- `AspisRefine.HonestRestoredFoldChecks.first_batch`: `docs/research/future-version/lean/refine/AspisHonestRestoredFoldChecks.lean:87`.

```lean
import AspisHonestWordPacking
import AspisHonestFibreTransport
import AspisHonestRestoredMatching

/-! First-fold matching of actual selected-map words. The packed families
are fixed from the placed coefficient construction before query selection. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredFoldChecks
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestOpeningFolds HonestWordPacking
open OraclePortStoredDecisionDraftC4
attribute [local instance] Classical.propDecidable

abbrev m (d : HonestSpend.Data) := HonestOpeningConstruction.coeffs d
abbrev w1 (d : HonestSpend.Data) := HonestCommittedWords.c1 d rowEquiv
abbrev w2 (d : HonestSpend.Data) := HonestCommittedWords.c2 d rowEquiv
abbrev gamma : WideExact := R0C.ModuloField.gamma 0
abbrev wV (d : HonestSpend.Data) := HonestOpeningFolds.V (m d) gamma 0
abbrev openingData (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide) (root : State) :=
  HonestOpeningConstruction.data d cs 0 0 gamma 0 0 0 root

variable (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (root r0 : State) (p : SemanticPrefixCodec.Full)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev selected := HonestWordPacking.selected r0 p (openingData d cs root)
  (w1 d) (w2 d) (wV d) s n0 n1 n2 pairs
abbrev data := HonestRestoredMatching.data r0 p (openingData d cs root)
  (c1 (w1 d)) (c2 (w2 d)) (folded (wV d)) s n0 n1 n2 pairs HonestMergedOrder.queries

theorem word_fibre (lane : Fin 29) (pos : Fin 22) (slot : Fin 4) :
    (data d cs root r0 p s n0 n1 n2 pairs).W lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) =
    HonestOpeningMatches.W (m d) lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) := by
  have h := HonestWordPacking.word_fibre r0 p (openingData d cs root)
    (w1 d) (w2 d) (wV d) s n0 n1 n2 pairs ExactBaseProjection.embed LiteralOpeningView.eK lane pos slot
  have hw := congrFun (congrFun (HonestOpeningConstruction.word_read d).symm lane)
    (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot)
  exact h.trans hw

theorem match_first (pos : Fin 22) :
    MatchingSupport.match0 (data d cs root r0 p s n0 n1 n2 pairs) (HonestMergedOrder.queries pos) := by
  change FirstFold.foldWord 0 (TwoFoldExtraction.batchedWord
    (data d cs root r0 p s n0 n1 n2 pairs).W gamma) (HonestMergedOrder.queries pos) =
      (selected d cs root r0 p s n0 n1 n2 pairs).final (HonestMergedOrder.queries pos)
  calc
    _ = FirstFold.foldWord 0 (TwoFoldExtraction.batchedWord (HonestOpeningMatches.W (m d)) gamma)
        (HonestMergedOrder.queries pos) :=
      HonestFibreTransport.first _ _ _ _ (HonestFibreTransport.batched _ _ _ _
        (word_fibre d cs root r0 p s n0 n1 n2 pairs · pos ·))
    _ = wV d (HonestMergedOrder.queries pos) :=
      HonestOpeningMatches.match_first (m d) (HonestOpeningRows.rows cs 0 0) gamma 0 0 0 root _
    _ = _ := (HonestWordPacking.folded_query r0 p (openingData d cs root)
      (w1 d) (w2 d) (wV d) s n0 n1 n2 pairs pos).symm

theorem second_of_fibres (coeffs : Coeffs) (rows : Rows)
    (g k a0 a1 : WideExact) (rt : State)
    (W : Fin 29 → InitialWord WideExact) (V' : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact)
    (q : Fin 262144)
    (hV : ∀ slot, V' (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) q) slot) =
      V coeffs g a0 (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) q) slot)) :
    MatchingSupport.match1 (SelectedOpeningData.data (payloads coeffs rows g k a0 a1 rt)
      W V' F F0 g k a0 a1) q :=
  (HonestFibreTransport.second a1 V' (V coeffs g a0) (AspisR1.parentIndex (n := 65536) q) hV).trans
    (HonestOpeningMatches.match_second coeffs rows g k a0 a1 rt q)

theorem match_second (pos : Fin 22) :
    MatchingSupport.match1 (data d cs root r0 p s n0 n1 n2 pairs) (HonestMergedOrder.queries pos) := by
  apply second_of_fibres (m d) (HonestOpeningRows.rows cs 0 0) gamma 0 0 0 root
  intro slot
  have hp : AspisR1.parentIndex (HonestMergedOrder.queries pos) =
      (⟨pos.val, by have := pos.isLt; omega⟩ : Fin 65536) := by
    apply Fin.ext
    change 4*pos.val/4 = pos.val
    omega
  rw [hp]
  exact HonestWordPacking.folded_fibre r0 p (openingData d cs root)
    (w1 d) (w2 d) (wV d) s n0 n1 n2 pairs pos slot

theorem first_batch (rho : AspisV8R15.ExactTowerBase.QM31Exact) :
    AspisAcceptance.FirstBatch LiteralOpeningView.eK rho
      (data d cs root r0 p s n0 n1 n2 pairs) HonestMergedOrder.queries :=
  HonestOpeningFinalChecks.first_batch_of_matching _ _ _ _
    (match_first d cs root r0 p s n0 n1 n2 pairs)

#print axioms word_fibre
#print axioms match_first
#print axioms second_of_fibres
#print axioms match_second
#print axioms first_batch
end AspisRefine.HonestRestoredFoldChecks
```

## AspisHonestRestoredFunctionals.lean

- `AspisRefine.HonestRestoredFunctionals.zeroCS_values`: `docs/research/future-version/lean/refine/AspisHonestRestoredFunctionals.lean:15`.
- `AspisRefine.HonestRestoredFunctionals.semantic_values`: `docs/research/future-version/lean/refine/AspisHonestRestoredFunctionals.lean:18`.
- `AspisRefine.HonestRestoredFunctionals.view_functionals`: `docs/research/future-version/lean/refine/AspisHonestRestoredFunctionals.lean:25`.

```lean
import AspisHonestRestoredMatching
import AspisHonestOpeningRows

/-! Actual reached semantic challenge lists determine the same functional
rows as the zero low-wide construction, independent of word metadata. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRestoredFunctionals
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

abbrev zeroCS : List SemanticCoefficientCodec.LowWide :=
  List.ofFn (fun _ : Fin 25 => (⟨0,rfl⟩ : SemanticCoefficientCodec.LowWide))

theorem zeroCS_values : zeroCS.map Subtype.val = List.ofFn (fun _ : Fin 25 => (0 : WideExact)) := by
  simp only [zeroCS, List.map_ofFn, Function.comp_def]

theorem semantic_values (p : SemanticPrefixCodec.Full)
    (recover : State → AspisPool.AlgorithmicCircleDecoderV7.InitialWord WideExact ×
      AspisPool.AlgorithmicCircleDecoderV7.InitialWord WideExact) :
    (SemanticPayloadView.pairs recover p (fun _ => 0)).map Prod.snd =
      List.ofFn (fun _ : Fin 25 => (0 : WideExact)) := by
  simp only [SemanticPayloadView.pairs, List.map_ofFn, Function.comp_def]

theorem view_functionals (w : CanonicalCutEnrichedTranscript.Words)
    (p : SemanticPrefixCodec.Full) :
    let sem := SemanticPayloadView.pairs
      (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) p (fun _ => 0)
    let view := HonestReaderAssembly.view w sem (by simp only [sem,SemanticPayloadView.pairs,List.length_ofFn])
    view.functionals = HonestOpeningClaims.F (HonestOpeningRows.rows zeroCS 0 0) ∧
    view.baseFunctional = HonestOpeningClaims.F0 (HonestOpeningRows.rows zeroCS 0 0) := by
  have h := HonestOpeningRows.functionals_read zeroCS 0 0
  dsimp only
  simp only [HonestReaderAssembly.view, semantic_values]
  rw [h.1,h.2,zeroCS_values]
  exact ⟨rfl,rfl⟩

#print axioms zeroCS_values
#print axioms semantic_values
#print axioms view_functionals
end AspisRefine.HonestRestoredFunctionals
```

## AspisHonestSelectedPacked.lean

- `AspisRefine.HonestSelectedPacked.position_sound`: `docs/research/future-version/lean/refine/AspisHonestSelectedPacked.lean:13`.
- `AspisRefine.HonestSelectedPacked.opening`: `docs/research/future-version/lean/refine/AspisHonestSelectedPacked.lean:25`.
- `AspisRefine.HonestSelectedPacked.packed0`: `docs/research/future-version/lean/refine/AspisHonestSelectedPacked.lean:37`.
- `AspisRefine.HonestSelectedPacked.packed1`: `docs/research/future-version/lean/refine/AspisHonestSelectedPacked.lean:50`.
- `AspisRefine.HonestSelectedPacked.packed2`: `docs/research/future-version/lean/refine/AspisHonestSelectedPacked.lean:63`.

```lean
import AspisHonestStoredOpening

/-! Exact packed reads on the full stored wire. The first-occurrence selector
is retained, including the absent-leaf case; no global word identity is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSelectedPacked
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable

theorem position_sound (q : Fin 22 → Fin 262144) (kind i pos : Nat)
    (h : selectedPosition q kind i = some pos) : pos < 22 ∧ index q kind pos = i := by
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),
    of_decide_eq_true (List.find?_some (p := fun pos => decide (index q kind pos = i)) h)⟩

variable (r0 : State) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev result := HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs

theorem opening (pos : Fin 22) :
    OraclePortSelectedDraft.opening (result r0 p o c1 c2 v s n0 n1 n2 pairs) pos.val =
      HonestPackedOpenings.block c1 c2 v s pos := by
  let front := HonestStoredProof.front r0 o.row30.1 p o.row25 o.row26 o.row27
    (HonestStoredOpening.inactive o) (HonestStoredOpening.polynomials o)
  have h := HonestPackedOpenings.opening_read c1 c2 v s front
    (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2 ++ HonestCertificate.certificate pairs)
    (HonestStoredProof.front_length ..) [] pos
  simpa only [result, HonestStoredOpening.result, HonestStoredRun.parsed,
    HonestStoredRun.stored, HonestStoredRun.preCertificate, HonestStoredProof.wire,
    HonestMergedWire.wire, OraclePortSelectedDraft.opening, HonestCertificate.fixed_bytes, List.append_assoc, front] using h

theorem packed0 (i : Nat) :
    packed (result r0 p o c1 c2 v s n0 n1 n2 pairs) HonestMergedOrder.queries 0 i =
      (selectedPosition HonestMergedOrder.queries 0 i).map (fun _ => encodeC1 (c1 i)) := by
  unfold packed
  cases hp : selectedPosition HonestMergedOrder.queries 0 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := position_sound _ _ _ _ hp
    have hi : 4*pos = i := (HonestMergedOrder.index_read 0 pos hlt).symm.trans he
    simp only [Option.map_some, ite_true]
    rw [opening r0 p o c1 c2 v s n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts c1 c2 v s ⟨pos,hlt⟩).1, hi]

theorem packed1 (i : Nat) :
    packed (result r0 p o c1 c2 v s n0 n1 n2 pairs) HonestMergedOrder.queries 1 i =
      (selectedPosition HonestMergedOrder.queries 1 i).map (fun _ => encodeC2 (c2 i)) := by
  unfold packed
  cases hp : selectedPosition HonestMergedOrder.queries 1 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := position_sound _ _ _ _ hp
    have hi : 4*pos = i := (HonestMergedOrder.index_read 1 pos hlt).symm.trans he
    simp only [Option.map_some, Nat.reduceEqDiff, ite_false, ite_true]
    rw [opening r0 p o c1 c2 v s n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts c1 c2 v s ⟨pos,hlt⟩).2.1, hi]

theorem packed2 (i : Nat) :
    packed (result r0 p o c1 c2 v s n0 n1 n2 pairs) HonestMergedOrder.queries 2 i =
      (selectedPosition HonestMergedOrder.queries 2 i).map (fun _ => encodeFolded (v i)) := by
  unfold packed
  cases hp : selectedPosition HonestMergedOrder.queries 2 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := position_sound _ _ _ _ hp
    have hi : pos = i := (HonestMergedOrder.index_read 2 pos hlt).symm.trans he
    simp only [Option.map_some, Nat.reduceEqDiff, ite_false]
    rw [opening r0 p o c1 c2 v s n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts c1 c2 v s ⟨pos,hlt⟩).2.2.2.2.1]
    change some (encodeFolded (v pos)) = some (encodeFolded (v i))
    rw [hi]

#print axioms position_sound
#print axioms opening
#print axioms packed0
#print axioms packed1
#print axioms packed2
end AspisRefine.HonestSelectedPacked
```

## AspisHonestSemanticEquations.lean

- `AspisRefine.HonestSemanticEquations.equations`: `docs/research/future-version/lean/refine/AspisHonestSemanticEquations.lean:19`.
- `AspisRefine.HonestSemanticEquations.endpoint_of_read`: `docs/research/future-version/lean/refine/AspisHonestSemanticEquations.lean:39`.
- `AspisRefine.HonestSemanticEquations.restored`: `docs/research/future-version/lean/refine/AspisHonestSemanticEquations.lean:75`.

```lean
import AspisHonestSemanticTerminal

/-! Forward semantic boundary, chain and terminal equations, followed by the
unchanged equation endpoint for the actual restored rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestSemanticEquations
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestRestoredFoldChecks HonestRestoredFunctionals HonestSemanticTerminal
open R3SemanticEquationCore
attribute [local instance] Classical.propDecidable

abbrev polynomials (d : HonestSpend.Data) (root : State) :=
  fun i => SemanticCoefficientCodec.polynomial (SemanticPayloadView.coeffAt (payloads d root) i)

theorem equations (d : HonestSpend.Data) (root semRoot : State)
    (pub : R0P.Public SemanticPublicWire.M31) (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → InitialWord WideExact) (V : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact) :
    Equations (SemanticPayloadView.claimAt14 (payloads d semRoot))
      (R3SemanticRemainingJoins.terminal pub (view w d semRoot)
        (SelectedOpeningData.data (openingData d zeroCS root) W V F F0 gamma 0 0 0))
      (fun _ => 0) (polynomials d semRoot) := by
  have h := HonestSelectedSerialized.selected_serialized_sumcheck rowEquiv
    (HonestPlacedSerialization.pub d) (HonestPlacedSerialization.cells d)
    0 0 (fun _ => 0) zeroAlpha semRoot
  have hc := HonestSelectedSerialized.claim_is_mask rowEquiv
    (HonestPlacedSerialization.pub d) (HonestPlacedSerialization.cells d)
    0 0 (fun _ => 0) zeroAlpha semRoot
  refine ⟨h.2.1.trans hc.symm,HonestSumcheckChecks.chain 27 8 _ _ _ _ h,?_⟩
  exact (HonestSumcheckChecks.terminal 27 9 _ _ _ _ h).trans
    (HonestSemanticTerminal.terminal d root semRoot pub w W V F F0).symm

/-- The only helper premise is the literal opening reader's local observation.
The concrete restored-row consumer below derives it from its stored bytes. -/
theorem endpoint_of_read (d : HonestSpend.Data) (root semRoot : State)
    (pub : R0P.Public SemanticPublicWire.M31) (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → InitialWord WideExact) (V : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact)
    (rs : LiteralAcceptanceTerminal.TranscriptRounds)
    (hr : LiteralOpeningView.read rs = some (view w d semRoot)) :
    R3SemanticRemainingJoins.EquationEndpoint pub rs
      (SelectedOpeningData.data (openingData d zeroCS root) W V F F0 gamma 0 0 0) := by
  intro v claim polys hopen hclaim hpolys
  have same := Option.some.inj (hopen.symm.trans hr)
  subst v
  have hc := SemanticPayloadView.claimOf_rounds
    (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) (payloads d semRoot) (fun _ => 0)
  have hp := SemanticPayloadView.semPolysZ_rounds
    (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) (payloads d semRoot) (fun _ => 0)
  change R0P.Mask.claimOf (SemanticPayloadView.rounds (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) (payloads d semRoot) (fun _ => 0)) = some claim at hclaim
  change R0P.Mask.semPolysZ (SemanticPayloadView.rounds (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) (payloads d semRoot) (fun _ => 0)) = some polys at hpolys
  have ce := Option.some.inj (hclaim.symm.trans hc)
  have pe := Option.some.inj (hpolys.symm.trans hp)
  subst claim
  subst polys
  have hv := semantic_values (payloads d semRoot)
    (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2)
  simpa only [view,HonestReaderAssembly.view,sem,hv,getD_zeros] using
    equations d root semRoot pub w W V F F0

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (root semRoot r0 : State) (pub : LiteralTranscript.Public)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (q : Fin 22 → Fin 262144)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)

/-- No semantic equation, endpoint or acceptance premise. Even the public
argument is arbitrary here: eta=0 removes its contribution symbolically. -/
theorem restored (decoded : R0P.Public SemanticPublicWire.M31) :
    R3SemanticRemainingJoins.EquationEndpoint decoded
      (HonestRestoredMatching.rows D E r0 pub (payloads d semRoot) (openingData d zeroCS root)
        c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV)
      (HonestRestoredMatching.data r0 (payloads d semRoot) (openingData d zeroCS root)
        c1 c2 v s n0 n1 n2 pairs q) := by
  apply endpoint_of_read d root semRoot decoded
    (HonestRestoredMatching.selected r0 (payloads d semRoot) (openingData d zeroCS root)
      c1 c2 v s n0 n1 n2 pairs q)
  exact HonestRestoredMatching.opening_read ..

#print axioms equations
#print axioms endpoint_of_read
#print axioms restored
end AspisRefine.HonestSemanticEquations
```

## AspisHonestSemanticTerminal.lean

- `AspisRefine.HonestSemanticTerminal.getD_zeros`: `docs/research/future-version/lean/refine/AspisHonestSemanticTerminal.lean:26`.
- `AspisRefine.HonestSemanticTerminal.alpha_zero`: `docs/research/future-version/lean/refine/AspisHonestSemanticTerminal.lean:31`.
- `AspisRefine.HonestSemanticTerminal.rows_read`: `docs/research/future-version/lean/refine/AspisHonestSemanticTerminal.lean:36`.
- `AspisRefine.HonestSemanticTerminal.point_claims`: `docs/research/future-version/lean/refine/AspisHonestSemanticTerminal.lean:42`.
- `AspisRefine.HonestSemanticTerminal.extra_claims`: `docs/research/future-version/lean/refine/AspisHonestSemanticTerminal.lean:51`.
- `AspisRefine.HonestSemanticTerminal.terminal`: `docs/research/future-version/lean/refine/AspisHonestSemanticTerminal.lean:60`.

```lean
import AspisHonestRestoredFinalChecks
import AspisHonestSumcheckChecks

/-! Identify the unchanged semantic terminal at the reached zero challenges
with the placed trace's serialized virtual polynomial. No endpoint is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestSemanticTerminal
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestRestoredFoldChecks HonestRestoredFunctionals
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0P.SemSource.terminalValue R0P.Mask.maskClaimsR0

abbrev zeroAlpha : Fin 10 → SemanticCoefficientCodec.LowWide := fun _ => ⟨0,rfl⟩
abbrev payloads (d : HonestSpend.Data) (root : State) :=
  HonestPlacedSerialization.payloads d rowEquiv 0 0 (fun _ => 0) zeroAlpha root
abbrev sem (w : CanonicalCutEnrichedTranscript.Words) (d : HonestSpend.Data) (root : State) :=
  SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2)
    (payloads d root) (fun _ => 0)
abbrev view (w : CanonicalCutEnrichedTranscript.Words) (d : HonestSpend.Data) (root : State) :=
  HonestReaderAssembly.view w (sem w d root) (by simp only [sem,SemanticPayloadView.pairs,List.length_ofFn])

theorem getD_zeros {K : Type} [Zero K] (n i : Nat) :
    (List.ofFn (fun _ : Fin n => (0 : K))).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split <;> rfl

theorem alpha_zero : SelectedOpeningFunctionals.alpha (zeroCS.map Subtype.val) =
    fun _ : Fin 10 => (0 : WideExact) := by
  funext j
  rw [zeroCS_values,HonestOpeningAlpha.alpha_ofFn]

theorem rows_read (d : HonestSpend.Data) :
    R0P.SemSource.rowsOf rowEquiv (tuple (m d)) =
      HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d) := by
  rw [HonestOpeningConstruction.tuple_read]
  exact HonestCommittedWords.rows_read d rowEquiv

theorem point_claims (d : HonestSpend.Data) (root : State) (j : Fin 3) (lane : Fin 29) :
    SelectedOpeningClaims.Y (openingData d zeroCS root).row25 (openingData d zeroCS root).row26
      (openingData d zeroCS root).row27 ⟨j.val,by omega⟩ lane =
    R0P.SemSource.honestClaims (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
      (fun _ => 0) j lane := by
  have h := HonestOpeningConstruction.honest_point_claims d zeroCS 0 0 gamma 0 0 0 root j lane
  rw [alpha_zero,rows_read] at h
  exact h

theorem extra_claims (d : HonestSpend.Data) (root : State) (lane : Fin 29) :
    SelectedOpeningClaims.Y (openingData d zeroCS root).row25 (openingData d zeroCS root).row26
      (openingData d zeroCS root).row27 3 lane =
    R0P.Mask.honestExtra rowEquiv (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
      (fun _ => 0) lane := by
  have h := HonestOpeningConstruction.honest_extra_claims d zeroCS 0 0 gamma 0 0 0 root lane
  rw [alpha_zero,rows_read] at h
  exact h

theorem terminal (d : HonestSpend.Data) (root semRoot : State)
    (pub : R0P.Public SemanticPublicWire.M31) (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → InitialWord WideExact) (V : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact) :
    R3SemanticRemainingJoins.terminal pub (view w d semRoot)
      (SelectedOpeningData.data (openingData d zeroCS root) W V F F0 gamma 0 0 0) =
    HonestSelectedSerialized.G rowEquiv (HonestPlacedSerialization.pub d)
      (HonestPlacedSerialization.cells d) 0 0 (fun _ => 0) (fun _ => 0) := by
  have hy : (fun j : Fin 3 => fun lane => SelectedOpeningClaims.Y
      (openingData d zeroCS root).row25 (openingData d zeroCS root).row26
      (openingData d zeroCS root).row27 ⟨j.val,by omega⟩ lane) =
      R0P.SemSource.honestClaims (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun _ => 0) := funext (fun j => funext (point_claims d root j))
  have hx : SelectedOpeningClaims.Y (openingData d zeroCS root).row25
      (openingData d zeroCS root).row26 (openingData d zeroCS root).row27 3 =
      R0P.Mask.honestExtra rowEquiv (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun _ => 0) := funext (extra_claims d root)
  simp only [R3SemanticRemainingJoins.terminal,view,HonestReaderAssembly.view,
    sem,semantic_values,getD_zeros,SelectedOpeningData.data]
  simp only [R0P.Mask.terminalZ,zero_mul,add_zero]
  change R0P.Mask.maskClaimsR0 ConcretePackBasis.basis
    (fun lane => SelectedOpeningClaims.Y _ _ _ 0 lane) (SelectedOpeningClaims.Y _ _ _ 3) (fun _ => 0) = _
  have hy0 := congrFun hy 0
  change (fun lane => SelectedOpeningClaims.Y (openingData d zeroCS root).row25
    (openingData d zeroCS root).row26 (openingData d zeroCS root).row27 0 lane) = _ at hy0
  rw [hy0,hx]
  unfold HonestSelectedSerialized.G R0P.Mask.virtualPolyZ
  simp only [zero_mul,add_zero]

#print axioms getD_zeros
#print axioms alpha_zero
#print axioms rows_read
#print axioms point_claims
#print axioms extra_claims
#print axioms terminal
end AspisRefine.HonestSemanticTerminal
```

## AspisHonestTowerOperations.lean

- `AspisRefine.HonestTowerOperations.field_mul`: `docs/research/future-version/lean/refine/AspisHonestTowerOperations.lean:9`.
- `AspisRefine.HonestTowerOperations.wide_mul`: `docs/research/future-version/lean/refine/AspisHonestTowerOperations.lean:17`.

```lean
import AspisOneTxDecision

/-! Symbolic operation projection through a quadratic field instance. This
keeps concrete tower parameters out of definitional normalization. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestTowerOperations

theorem field_mul {K : Type} [Field K] (a b : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]
    (x y : QuadraticAlgebra K a b) :
    @HMul.hMul _ _ _ (@instHMul _
      (@instDistribOfSemiring _
        (inferInstance : Field (QuadraticAlgebra K a b)).toSemifield.toCommSemiring.toSemiring).toMul) x y =
    @HMul.hMul _ _ _ (@instHMul _ QuadraticAlgebra.instMul) x y := rfl

theorem wide_mul (x y : AspisWideTower.WideExact) :
    @HMul.hMul _ _ _ (@instHMul _
      (@instDistribOfSemiring _
        (inferInstance : Field AspisWideTower.WideExact).toDivisionRing.toRing.toSemiring).toMul) x y = x * y :=
  field_mul _ _ x y

#print axioms wide_mul
#print axioms field_mul
end AspisRefine.HonestTowerOperations
```

## AspisHonestVerifyAssembly.lean

- `AspisRefine.HonestVerifyAssembly.verify`: `docs/research/future-version/lean/refine/AspisHonestVerifyAssembly.lean:12`.

```lean
import AspisHonestDecisionAssembly
import AspisR33Decision

/-! Symbolic forward Boolean assembly. The concrete run independently proves
each local reader and arithmetic component before applying this theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestVerifyAssembly
open AspisR1
attribute [local instance] Classical.propDecidable

theorem verify (rs : AspisAcceptance.Rounds) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hr : LiteralMatchingData.read (rs.take 33) = some i.data)
    (hb : AspisOneTx.Boundaries i.data)
    (hs : R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data)
    (hf : ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
      AspisAcceptance.FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) i.data q ∧
      AspisR33.FinalPartR33 rs i.data q (SelectedChallengeMap.rhoOf i.rho)) :
    AspisR33.verifySR33 rs i = true := by
  rw [AspisR33.verifySR33,hr]
  simp only [decide_eq_true_eq]
  exact ⟨True.intro,hb,hs,hf⟩

#print axioms verify
end AspisRefine.HonestVerifyAssembly
```

## AspisHonestWitnessEquations.lean

- `AspisRefine.HonestWitnessEquations.boundaries`: `docs/research/future-version/lean/refine/AspisHonestWitnessEquations.lean:20`.
- `AspisRefine.HonestWitnessEquations.first_batch`: `docs/research/future-version/lean/refine/AspisHonestWitnessEquations.lean:26`.
- `AspisRefine.HonestWitnessEquations.final_check`: `docs/research/future-version/lean/refine/AspisHonestWitnessEquations.lean:33`.
- `AspisRefine.HonestWitnessEquations.semantic`: `docs/research/future-version/lean/refine/AspisHonestWitnessEquations.lean:45`.

```lean
import AspisHonestAcceptedWitnessData
import AspisHonestDecisionAssembly

/-! All terminal arithmetic equations on the fixed stored witness. These
are derived from placed data and selected-map readback, with no check premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestWitnessEquations
open AspisR1 AspisV8R19.SourceDuplexStep
open OraclePortStoredDecisionDraftC4
open HonestAcceptedWitnessData HonestRestoredFunctionals
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

variable (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)

theorem boundaries : AspisOneTx.Boundaries (data d n0 n1 n2) := by
  unfold data
  rw [opening_eq]
  exact HonestRestoredBoundaries.restored d zeroCS (roots d 2) (roots d 0) (semantic d)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d) HonestMergedOrder.queries

theorem first_batch (rho : AspisV8R15.ExactTowerBase.QM31Exact) :
    AspisAcceptance.FirstBatch LiteralOpeningView.eK rho (data d n0 n1 n2) HonestMergedOrder.queries := by
  unfold data
  rw [opening_eq]
  exact HonestRestoredFoldChecks.first_batch d zeroCS (roots d 2) (roots d 0) (semantic d)
    salts n0 n1 n2 (HonestFinalPairs.pairs d) rho

theorem final_check : AspisAcceptance.FinalCheck LiteralOpeningView.eK (HonestFinalPairs.rounds d)
    ((data d n0 n1 n2).p1.eval (data d n0 n1 n2).alpha1)
    (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0
      (QueryResidualBridge.values (data d n0 n1 n2) HonestMergedOrder.queries))
    0 0 (data d n0 n1 n2) HonestMergedOrder.queries := by
  unfold data
  rw [opening_eq]
  have h := HonestRestoredFinalChecks.final_check d (roots d 2) (roots d 0) (semantic d)
    salts n0 n1 n2 (HonestFinalPairs.pairs d) 0 0 (fun _ => 0)
  rw [HonestFinalPairs.rounds_agree] at h
  exact h

theorem semantic (D : LiteralByteProtocol.Decoder) (decoded : R0P.Public SemanticPublicWire.M31) :
    R3SemanticRemainingJoins.EquationEndpoint decoded
      ((typedRows (stored d n0 n1 n2) HonestMergedOrder.queries
        (LiteralTranscript.erasePrefix (run D d n0 n1 n2))).take 33) (data d n0 n1 n2) := by
  rw [HonestDecisionAssembly.typed_take]
  change R3SemanticRemainingJoins.EquationEndpoint decoded
    (HonestRestoredMatching.rows D (AspisRows40.Protocol.protocol D).extract (roots d 0)
      (HonestPublic.protocolPublic d) (HonestAcceptedWitnessData.semantic d) (opening d)
      (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d) HonestMergedOrder.queries
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)) _
  unfold data
  rw [semantic_eq,opening_eq]
  exact HonestSemanticEquations.restored D (AspisRows40.Protocol.protocol D).extract d
    (roots d 2) (roots d 1) (roots d 0) (HonestPublic.protocolPublic d)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d) HonestMergedOrder.queries
    (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d) decoded

#print axioms boundaries
#print axioms first_batch
#print axioms final_check
#print axioms semantic
end AspisRefine.HonestWitnessEquations
```

## AspisHonestWitnessPayloads.lean

- `AspisRefine.HonestWitnessPayloads.set_serialized`: `docs/research/future-version/lean/refine/AspisHonestWitnessPayloads.lean:13`.
- `AspisRefine.HonestWitnessPayloads.semantic_root`: `docs/research/future-version/lean/refine/AspisHonestWitnessPayloads.lean:24`.
- `AspisRefine.HonestWitnessPayloads.folded_root`: `docs/research/future-version/lean/refine/AspisHonestWitnessPayloads.lean:29`.

```lean
import AspisHonestSemanticEquations
import AspisHonestFrozenRoots

/-! Replacing computed commitment bytes preserves the constructed arithmetic
payloads. Proofs inspect symbolic constructors, never field recurrences. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestWitnessPayloads
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open HonestPolynomialCodec
attribute [local instance] Classical.propDecidable

theorem set_serialized (G : (Fin 10 → WideExact) → WideExact)
    (hd : R0P.Sumcheck.IndDeg 27 10 G)
    (closed : ∀ v, (∀ i, v i ∈ lowField) → G v ∈ lowField)
    (alpha : Fin 10 → WideExact) (ha : ∀ i, alpha i ∈ lowField) (root root' : State) :
    HonestStoredRoots.setRoot (HonestSemanticSerialization.payloads G hd closed alpha ha root) root' =
      HonestSemanticSerialization.payloads G hd closed alpha ha root' := by
  funext i
  by_cases h : i.val = 2
  · simp only [HonestStoredRoots.setRoot,HonestSemanticSerialization.payloads,dif_pos h]
  · simp only [HonestStoredRoots.setRoot,HonestSemanticSerialization.payloads,dif_neg h]

theorem semantic_root (d : HonestSpend.Data) (root root' : State) :
    HonestStoredRoots.setRoot (HonestSemanticTerminal.payloads d root) root' =
      HonestSemanticTerminal.payloads d root' :=
  set_serialized ..

theorem folded_root (m : HonestOpeningClaims.Coeffs) (r : HonestOpeningClaims.Rows)
    (g k a0 a1 : WideExact) (root root' : State) :
    HonestStoredRoots.setFoldedRoot (HonestOpeningFolds.payloads m r g k a0 a1 root) root' =
      HonestOpeningFolds.payloads m r g k a0 a1 root' := rfl

#print axioms set_serialized
#print axioms semantic_root
#print axioms folded_root
end AspisRefine.HonestWitnessPayloads
```

## AspisHonestWitnessReadRun.lean

- `AspisRefine.HonestWitnessReadRun.constructed`: `docs/research/future-version/lean/refine/AspisHonestWitnessReadRun.lean:18`.

```lean
import AspisHonestAcceptedWitnessData
import AspisHonestDerivedReadRun

/-! Joint parsing, authentication, input and causal row-33 read on the fixed
placed/serialized witness data and fixed certificate family. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestWitnessReadRun
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open OraclePortStoredDecisionDraftC4 OraclePortSelectedDraft
open HonestAcceptedWitnessData HonestCausalSchedule
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

theorem constructed (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data) :
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
    let result := stored d n0 n1 n2
    let P := run D d n0 n1 n2
    let tr := LiteralTranscript.erasePrefix P
    AspisOneTx.parseReachedS result.wire tr = some result ∧
    queries (AspisOneTx.take33 tr) = some HonestMergedOrder.queries ∧
    (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true) ∧
    (eval H (AspisOneTx.verifyMergedAll result HonestMergedOrder.queries)).2 = true ∧
    ∃ i, OraclePortStoredDecisionDraftC4.input result HonestMergedOrder.queries (AspisOneTx.take33 tr) = some i ∧
      i.data = data d n0 n1 n2 ∧ D0InstanceAdmission.Fields (AspisOneTx.take33 tr) i ∧
      AspisR33.read33 result.wire P = some (i.data.p1.eval i.data.alpha1,
        AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
          (QueryResidualBridge.values i.data HonestMergedOrder.queries)) ∧
      P.rounds[33]? = some (AspisR33.claimsMessage (i.data.p1.eval i.data.alpha1)
        (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
          (QueryResidualBridge.values i.data HonestMergedOrder.queries)),
        HonestCausalSchedule.challenge (HonestPublic.protocolPublic d) 33) :=
  HonestDerivedReadRun.constructed D (AspisRows40.Protocol.protocol D).extract d
    (HonestSemanticTerminal.payloads d 0)
    (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
    (c1 d) (c2 d) (folded d) salts (HonestFinalPairs.pairs d)
    (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)

#print axioms constructed
end AspisRefine.HonestWitnessReadRun
```

## AspisHonestWordPacking.lean

- `AspisRefine.HonestWordPacking.initialIndex_child`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:22`.
- `AspisRefine.HonestWordPacking.finalIndex_child`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:27`.
- `AspisRefine.HonestWordPacking.leaf_child`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:32`.
- `AspisRefine.HonestWordPacking.slot_child`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:39`.
- `AspisRefine.HonestWordPacking.position_exists`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:46`.
- `AspisRefine.HonestWordPacking.final_leaf_child`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:54`.
- `AspisRefine.HonestWordPacking.final_slot_child`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:61`.
- `AspisRefine.HonestWordPacking.c1_fibre`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:76`.
- `AspisRefine.HonestWordPacking.c2_fibre`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:96`.
- `AspisRefine.HonestWordPacking.folded_fibre`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:116`.
- `AspisRefine.HonestWordPacking.word_fibre`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:132`.
- `AspisRefine.HonestWordPacking.folded_query`: `docs/research/future-version/lean/refine/AspisHonestWordPacking.lean:142`.

```lean
import AspisHonestSelectedPacked
import AspisHonestOpeningConstruction

/-! Pack fixed global words before queries. Finite modular indexing makes
these total Nat families; on-domain fibres recover the original indices. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestWordPacking
open AspisR1 AspisV8R19.SourceDuplexStep
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable

def initialIndex (leaf : Nat) (slot : Fin 4) : Fin 1048576 :=
  ⟨(4*leaf+slot.val)%1048576, Nat.mod_lt _ (by omega)⟩
def finalIndex (leaf : Nat) (slot : Fin 4) : Fin 262144 :=
  ⟨(4*leaf+slot.val)%262144, Nat.mod_lt _ (by omega)⟩
def c1 (w : LiteralTranscript.C1Word) (leaf : Nat) : C1 := fun slot => w (initialIndex leaf slot)
def c2 (w : LiteralTranscript.C2Word) (leaf : Nat) : C2 := fun slot => w (initialIndex leaf slot)
def folded (w : LiteralTranscript.VWord) (leaf : Nat) : Folded := fun slot => w (finalIndex leaf slot)

theorem initialIndex_child (u : Fin 262144) (slot : Fin 4) :
    initialIndex u.val slot = AspisV5ComponentCConcreteFoldLinearity.childIndex u slot := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by have := u.isLt; have := slot.isLt; omega)

theorem finalIndex_child (u : Fin 65536) (slot : Fin 4) :
    finalIndex u.val slot = AspisV5ComponentCConcreteFoldLinearity.childIndex u slot := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by have := u.isLt; have := slot.isLt; omega)

theorem leaf_child (u : Fin 262144) (slot : Fin 4) :
    TypedRecoveredWords.queryLeaf (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) = u := by
  apply Fin.ext
  simp only [TypedRecoveredWords.queryLeaf, AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
  have := slot.isLt
  omega

theorem slot_child (u : Fin 262144) (slot : Fin 4) :
    TypedRecoveredWords.querySlot (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) = slot := by
  apply Fin.ext
  simp only [TypedRecoveredWords.querySlot, AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
  have := slot.isLt
  omega

theorem position_exists (q : Fin 22 → Fin 262144) (kind pos : Nat) (hlt : pos < 22) :
    ∃ found, selectedPosition q kind (index q kind pos) = some found := by
  cases h : selectedPosition q kind (index q kind pos) with
  | some found => exact ⟨found,rfl⟩
  | none =>
    have no := List.find?_eq_none.mp h pos (List.mem_range.mpr hlt)
    exact False.elim (no (by simp))

theorem final_leaf_child (u : Fin 65536) (slot : Fin 4) :
    MerkleIndexGeometry.foldedIndex (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) = u := by
  apply Fin.ext
  simp only [MerkleIndexGeometry.foldedIndex, AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
  have := slot.isLt
  omega

theorem final_slot_child (u : Fin 65536) (slot : Fin 4) :
    FoldedRecoveredWord.foldedSlot (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) = slot := by
  apply Fin.ext
  simp only [FoldedRecoveredWord.foldedSlot, AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
  have := slot.isLt
  omega

variable (r0 : State) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (w1 : LiteralTranscript.C1Word) (w2 : LiteralTranscript.C2Word) (wV : LiteralTranscript.VWord)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev result := HonestStoredOpening.result r0 p o (c1 w1) (c2 w2) (folded wV) s n0 n1 n2 pairs
abbrev selected := words (result r0 p o w1 w2 wV s n0 n1 n2 pairs) HonestMergedOrder.queries

theorem c1_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).c1
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) =
        w1 (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) := by
  obtain ⟨found,hfound⟩ := position_exists HonestMergedOrder.queries 0 pos.val pos.isLt
  rw [HonestMergedOrder.index_read 0 pos.val pos.isLt] at hfound
  simp only [Nat.reduceEqDiff, ite_false] at hfound
  have hpack := HonestSelectedPacked.packed0 r0 p o (c1 w1) (c2 w2) (folded wV) s n0 n1 n2 pairs
    (4*pos.val)
  rw [hfound] at hpack
  change ((packed _ _ 0 (TypedRecoveredWords.queryLeaf _).val).bind MixedLeafDecoder.decodeC1).getD
    TypedRecoveredWords.zeroC1 _ = _
  rw [leaf_child]
  change ((packed _ _ 0 (4*pos.val)).bind MixedLeafDecoder.decodeC1).getD TypedRecoveredWords.zeroC1 _ = _
  rw [hpack]
  simp only [Option.map_some, Option.bind_some, MixedLeafDecoder.decodeC1_encode,
    Option.getD_some, slot_child, c1]
  change w1 (initialIndex (HonestMergedOrder.queries pos).val slot) = _
  rw [initialIndex_child]

theorem c2_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).c2
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) =
        w2 (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) := by
  obtain ⟨found,hfound⟩ := position_exists HonestMergedOrder.queries 1 pos.val pos.isLt
  rw [HonestMergedOrder.index_read 1 pos.val pos.isLt] at hfound
  simp only [Nat.reduceEqDiff, ite_false] at hfound
  have hpack := HonestSelectedPacked.packed1 r0 p o (c1 w1) (c2 w2) (folded wV) s n0 n1 n2 pairs
    (4*pos.val)
  rw [hfound] at hpack
  change ((packed _ _ 1 (TypedRecoveredWords.queryLeaf _).val).bind MixedLeafDecoder.decodeC2).getD
    TypedRecoveredWords.zeroC2 _ = _
  rw [leaf_child]
  change ((packed _ _ 1 (4*pos.val)).bind MixedLeafDecoder.decodeC2).getD TypedRecoveredWords.zeroC2 _ = _
  rw [hpack]
  simp only [Option.map_some, Option.bind_some, MixedLeafDecoder.decodeC2_encode,
    Option.getD_some, slot_child, c2]
  change w2 (initialIndex (HonestMergedOrder.queries pos).val slot) = _
  rw [initialIndex_child]

theorem folded_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).final
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (⟨pos.val,by have := pos.isLt; omega⟩ : Fin 65536) slot) =
        wV (AspisV5ComponentCConcreteFoldLinearity.childIndex (⟨pos.val,by have := pos.isLt; omega⟩ : Fin 65536) slot) := by
  obtain ⟨found,hfound⟩ := position_exists HonestMergedOrder.queries 2 pos.val pos.isLt
  rw [HonestMergedOrder.index_read 2 pos.val pos.isLt] at hfound
  simp only [ite_true] at hfound
  have hpack := HonestSelectedPacked.packed2 r0 p o (c1 w1) (c2 w2) (folded wV) s n0 n1 n2 pairs pos.val
  rw [hfound] at hpack
  change ((packed _ _ 2 (MerkleIndexGeometry.foldedIndex _).val).bind decodeFolded).getD
    FoldedRecoveredWord.zeroFolded _ = _
  rw [final_leaf_child, hpack]
  simp only [Option.map_some, Option.bind_some, decodeFolded_encode,
    Option.getD_some, final_slot_child, folded]
  exact congrArg wV (finalIndex_child (⟨pos.val,by have := pos.isLt; omega⟩ : Fin 65536) slot)

theorem word_fibre {E : Type} [Field E]
    (eM : AspisV8R15.ExactTowerBase.M31Exact →+* E)
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* E) (lane : Fin 29) (pos : Fin 22) (slot : Fin 4) :
    LiteralTypedWords.word eM eK (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).c1
      (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).c2 lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) =
    LiteralTypedWords.word eM eK w1 w2 lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) := by
  simp only [LiteralTypedWords.word, c1_fibre, c2_fibre]

theorem folded_query (pos : Fin 22) :
    (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).final (HonestMergedOrder.queries pos) =
      wV (HonestMergedOrder.queries pos) :=
  folded_fibre r0 p o w1 w2 wV s n0 n1 n2 pairs pos 0

#print axioms initialIndex_child
#print axioms finalIndex_child
#print axioms leaf_child
#print axioms slot_child
#print axioms final_leaf_child
#print axioms final_slot_child
#print axioms folded_fibre
#print axioms word_fibre
#print axioms folded_query
#print axioms position_exists
#print axioms c1_fibre
#print axioms c2_fibre
end AspisRefine.HonestWordPacking
```
