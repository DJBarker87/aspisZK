# Round 8 statement and interface snapshot

Full theorem types are also printed in the final audit receipt. These unchanged definitions record the scopes of the guarded claims.

## AspisWeightsEqualityTableInputs

```lean
import AspisWeightsEndpointInputs

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisFuture.StageD AspisRefine.Relation
noncomputable section

/-- Pending merge fact, exactly final_equality_tables_refines at
6610991422d, with FinalChallenges/FinalEqTable/finalChallengeAt/finalEqAt
expanded. The lead can discharge this Prop with that theorem after merge.
This is not an axiom and does not assert a Weights output equality. -/
def GeomFact_equalityTables : Prop :=
  ∀ (r : Array aspis_core.field.QM31 6#usize),
    (∀ k : Fin 6, CanonQM31 (r.val.getD k.val aspis_core.field.QM31.ZERO)) →
    ∃ (eq : Array aspis_core.field.QM31 64#usize)
      (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize),
      verifier.candidate.one_tx.equality_tables r = Result.ok (eq,digits) ∧
      (∀ k : Fin 64, CanonQM31 (eq.val.getD k.val aspis_core.field.QM31.ZERO) ∧
        absQM31 (eq.val.getD k.val aspis_core.field.QM31.ZERO) =
          eqw (RingHom.id QM31Exact) (r.val.map absQM31) k.val) ∧
      ∀ (d : Fin 3) (k : Fin 4),
        CanonQM31 ((digits.val[d.val]'(by simp)).val[k.val]'(by simp)) ∧
        absQM31 ((digits.val[d.val]'(by simp)).val[k.val]'(by simp)) =
          eqw (RingHom.id QM31Exact)
            [absQM31 (r.val.getD (2*d.val) aspis_core.field.QM31.ZERO),
             absQM31 (r.val.getD (2*d.val+1) aspis_core.field.QM31.ZERO)] k.val

/-- Generic field-map transport; no concrete recurrence reduction. -/
theorem weights_eqw_map {K E : Type} [Field K] [Field E]
    (e : K →+* E) (rs : List K) (j : Nat) :
    e (eqw (RingHom.id K) rs j) = eqw (RingHom.id E) (rs.map e) j := by
  induction rs generalizing j with
  | nil => simp [eqw]
  | cons r rs ih =>
    simp only [eqw, List.map_cons, map_mul, ih, RingHom.id_apply]
    split_ifs <;> simp

/-- The pending GEOM result supplies all canonicality and value inputs of
WeightsEndpoint, including the lower-to-wide-field digit-table transport. -/
theorem weights_equality_table_inputs
    (geom : GeomFact_equalityTables)
    (r : Array aspis_core.field.QM31 6#usize)
    (eq : Array aspis_core.field.QM31 64#usize)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (cr : ∀ x ∈ r.val, CanonQM31 x)
    (run : verifier.candidate.one_tx.equality_tables r = .ok (eq,digits)) :
    WeightsTableInputs r eq digits := by
  obtain ⟨eq',digits',he,ce,cd⟩ := geom r (fun k => by
    simpa [arrayAt, List.getD, k.isLt] using cr (arrayAt r k)
      (by simp [arrayAt]))
  have same : (eq',digits') = (eq,digits) := Result.ok_injective (he.symm.trans run)
  cases same
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    simpa [arrayAt, List.getD, j.isLt] using (ce j).1
  · intro d m
    exact (cd d m).1
  · intro j
    have ee := congrArg (algebraMap QM31Exact WideExact) (ce j).2
    rw [weights_eqw_map] at ee
    simpa [weights_r_list, weightsR, arrayAt, List.getD, j.isLt] using ee
  · intro d m
    have ed := congrArg (algebraMap QM31Exact WideExact) (cd d m).2
    rw [weights_eqw_map] at ed
    fin_cases d <;>
      simpa [weightsDigitWeights, weightsR, arrayAt, List.getD] using ed

#print axioms weights_eqw_map
#print axioms weights_equality_table_inputs
end
end AspisRefine
```

## AspisJoinInterface

```lean
import AspisAcceptanceSemanticCut
import AspisJoinParserBounds
import AspisDigMsgsRelation
import AspisSemanticPublic

/-! Shared conditional join contracts for the pinned packed two-fold path.
Every endpoint is a Prop-valued definition, never an axiom. They are open
implementation obligations, not cryptographic trust rows. See the round-12
record for ownership and caller-domain confirmation requests. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
open AspisAcceptance (EW KQ Rounds)
open RawCutTranscriptRun (ErasedPrefix)
open RecordedBinaryExperimentBin (SourceInputs)
attribute [local instance] Classical.propDecidable
abbrev E := aspis_core.field.wide_exact.WideExact
abbrev G := Array E 29#usize
abbrev Public := Semantic.EmittedPublic

/-- Exactly the validated-statement caller domain in plan 2.4. -/
def PublicPre (pub : Public) : Prop :=
  ∃ s : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1,
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ()) ∧
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub

/-- A context of actual source/reader equations, used only to scope endpoint
instantiation. It contains no model arithmetic or acceptance predicate. -/
def Context (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State) (mpub : Semantic.ModelPublic)
    (parsed : Parsed) (p : verifier.Prepared) (g : G)
    (q : Fin 22 → Fin 262144) (i : SourceInputs) : Prop :=
  Semantic.absPublic pub = .ok (some mpub) ∧
  AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
  verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE
    (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g) ∧
  queries (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) = some q ∧
  input parsed q (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i

def FoldContext (proof : Slice U8) (p : verifier.Prepared)
    (geometry : verifier.QueryGeometry) (openings : Slice U8) : Prop :=
  verifier.QueryGeometry.for_range p.queries 0#usize compact.QUERIES = .ok (.Ok geometry) ∧
  ∃ a b, compact.OFF_OPENINGS = .ok a ∧ compact.OFF_NODES = .ok b ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      proof { start := a, «end» := b } = .ok openings

def CertificateSlice (proof certificate : Slice U8) : Prop :=
  ∃ a, verifier.candidate.one_tx.format.OFF_CERTIFICATE = .ok a ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      proof { start := a } = .ok certificate

/-- R-BIND/P2-SEM. Checked successful abstraction, decoded public statement,
and the deployed S2 tag. No totality of absPublic is assumed outside Pre.
Composes publicOfBytes_values and Messages.aligned. Owning-lane confirmation
required for the serializer/parser join on this precise validated domain. -/
def PublicEndpoint (pub : Public) : Prop :=
  PublicPre pub → ∃ mpub : Semantic.ModelPublic,
    Semantic.absPublic pub = .ok (some mpub) ∧
    (∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) ∧ mpub.tag = 2

/-- Explicit handed-on relation inputs: coefficient parses, canonical native
inputs and the five model field identities. No boundary/evaluation conclusion
is stored here. Each polynomial uses the model's existing dictionary. -/
def RelationInputs (proof : Slice U8) (p : verifier.Prepared) (d : Relation.ModelData) : Prop :=
  ∀ v a0 a1,
    verifier.candidate.one_tx.relation_view proof = .ok (.Ok v) →
    Array.index_usize p.alpha 0#usize = .ok a0 →
    Array.index_usize p.alpha 1#usize = .ok a1 →
    ∃ c0 c1 : Fin 7 → AspisWideTower.WideExact,
      Relation.Coefficients v.round0 c0 ∧ Relation.Coefficients v.round1 c1 ∧
      CanonE a0 ∧ CanonE a1 ∧ CanonE p.claim ∧
      d.p0 = AspisR1.OpeningPolynomialView.polynomial c0 ∧
      d.p1 = AspisR1.OpeningPolynomialView.polynomial c1 ∧
      d.alpha0 = absE a0 ∧ d.alpha1 = absE a1 ∧
      absE p.claim = JointFunctionalBinding.claimedValue d.Y d.c0 d.gamma d.kappa

/-- P2-SEM, with the prepared sampler/reader handoff needing P0-DIG confirmation.
The producers are the actual verify_unobserved
(via verify_finish_unobserved) and Prepared.new calls, not an assumed model
acceptance. All reader successes, canonicality and relation input projections
needed by the join are explicit outputs. Composes the parser cut, the semantic
Prefix cut, prepared_model_value_fields and finish_relation_round_refines. -/
def SemEndpoint (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (tr : ErasedPrefix) (parsed : Parsed) : Prop :=
  ∀ (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
    (p : verifier.Prepared) (g : G),
    Parser.packedBufferedParsePath proof source → Parser.abstractPackedParsed proof source = parsed →
    r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem) →
    verifier.Prepared.new (dig H) sem source.1 ()
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g) →
    OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧ ∃ q i,
      queries (AspisOneTx.take33 tr) = some q ∧
      input parsed q (AspisOneTx.take33 tr) = some i ∧
      LiteralMatchingData.read ((typedRows parsed q tr).take 33) = some i.data ∧
      R3SemanticRemainingJoins.EquationEndpoint i.decoded ((typedRows parsed q tr).take 33) i.data ∧
      LiteralQueryRead.decode i.queryBytes = some q ∧
      RelationInputs proof p i.data ∧ CanonQM31 p.rho ∧
      absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho

/-- P0-ABS. Both emitted fold outputs and the actual emitted test are used.
Canonicality must be established internally from the admitted/canonical source
context at the instantiation; no model FirstBatch is a premise. Composes the
landed field/fold helper refinements. Source/model context to be confirmed. -/
def FirstFoldEndpoint (openings : Slice U8) (p : verifier.Prepared) (g : G)
    (geometry : verifier.QueryGeometry) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  ∀ sums, verifier.candidate.one_tx.fold_sums openings p.queries p.rho p.alpha g geometry .NONE =
      .ok (.Ok sums) →
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
      sums.lhs1 sums.rhs1 = .ok false →
    AspisAcceptance.FirstBatch LiteralOpeningView.eK rho d q

/-- P1-GEOM: definitionally the already published P0-DIG GeomFact_rhs2.
There is exactly one proposition for this obligation, including canonicality.
Instantiation must use the reached native inputs and matching model data. -/
def SecondFoldEndpoint (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (alpha : Array E 2#usize) (g : G)
    (geometry : verifier.QueryGeometry) (hook : verifier.candidate.one_tx.Hook)
    (d : Relation.ModelData) (q : Fin 22 → Fin 262144) (modelRho : KQ) : Prop :=
  Messages.GeomFact_rhs2 openings queries rho alpha g geometry hook d q modelRho

/-- P2-WTS. Exact constructor, exact alpha prefix, equality_tables result and
mle_at call. The six r coordinates are canonical; the output is canonical and
is the unchanged model relation-weight MLE. Prepared/model compatibility is a
caller obligation at instantiation. Composes relW_mle and scalar_factor helper
results; constructor/mle_at composition remains to be confirmed by P2-WTS. -/
def WeightsEndpoint (p : verifier.Prepared) (d : Relation.ModelData) : Prop :=
  ∀ (r : Array aspis_core.field.QM31 6#usize) eq digits w al value,
    (∀ x ∈ r.val, CanonQM31 x) →
    verifier.candidate.one_tx.equality_tables r = .ok (eq,digits) →
    weights.Weights.new p.variant p.semantic_alpha p.z = .ok (.Ok w) →
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice E)) p.alpha { «end» := 2#usize } = .ok al →
    weights.Weights.mle_at w al p.kappa eq digits = .ok (.Ok value) →
    CanonE value ∧ absE value = foldAll LiteralOpeningView.eK (r.val.map absQM31)
      (AspisAcceptance.natVec (AspisAcceptance.relW d)) 0

/-- FinalCheck pieces apart from the two relation/fold identifications. This
retains all six certificate decodes and their sampled challenges. -/
def FinalPieces (rs : Rounds) (d : Relation.ModelData) (q : Fin 22 → Fin 262144)
    (rho : KQ) (claim rhs : EW) : Prop :=
  ∃ (m33 : LiteralTranscript.Message) (lamV : EW) (state33 : State)
    (rounds : List (KQ × EW × EW)) (hlen : rounds.length = 6),
    rs[33]? = some (m33,(TranscriptView.Value.ordinary lamV,state33)) ∧
    AspisOneTx.decodePairS m33 = some (claim,rhs) ∧
    (∀ b (hb : b < 6), ∃ mb vb sb,
      rs[34+b]? = some (mb,(TranscriptView.Value.ordinary vb,sb)) ∧
      AspisOneTx.decodePairS mb = some ((rounds[b]'(by omega)).2.1,(rounds[b]'(by omega)).2.2) ∧
      (rounds[b]'(by omega)).1 = SelectedChallengeMap.rhoOf vb) ∧
    AspisAcceptance.FinalCheck LiteralOpeningView.eK rounds claim rhs
      (SelectedChallengeMap.rhoOf lamV) rho d q

/-- P1-GEOM. Consumer of the separate weight contract. The producer is the
literal final_sumcheck_stages expansion: final_rounds, equality_tables,
final_message_at, query_weight_mle_pairs and the final comparison. The output
is FinalCheck plus row/codec pieces, with the actual claim/rhs abstractions;
it does not assert their relation-polynomial/rhs2Of identities. Composes
final_sumcheck_stages, claims_supplier, certificate_decode and row33_computed.
This full consumer composition is to be confirmed by the owning lane. -/
def FinalSumcheckEndpoint (H : Bytes → State) (p : verifier.Prepared)
    (message certificate : Slice U8) (claim rhs : E) (geometry : verifier.QueryGeometry)
    (rs : Rounds) (d : Relation.ModelData) (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  CanonE claim → CanonE rhs →
  absE claim = d.p1.eval d.alpha1 →
  absE rhs = rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values d q) →
  WeightsEndpoint p d →
  verifier.candidate.one_tx.final_sumcheck_checks (dig H) p message claim rhs geometry certificate () .NONE =
    .ok (.Ok ()) → FinalPieces rs d q rho (absE claim) (absE rhs)

/-- P1-MERKLE. Exact source continuation containing folded-root extraction and
merged_merkle (merkle_verdict / verify_counting_merged); model verdict includes
all three merged slots. Root/count/padding/traversal joins are not assumed as
separate premises. Composes the landed leaf/key/sort/count helpers. Full
consumer composition is to be confirmed by the owning lane. -/
def MerkleEndpoint (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (p : verifier.Prepared) (parsed : Parsed) (q : Fin 22 → Fin 262144) : Prop :=
  Parser.joinMerkle (dig H) pub proof () .NONE p = .ok (.Ok ()) →
    (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true

/-- The rhs2 contract is literally the published DIG proposition. -/
theorem secondFold_is_geomFact (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (alpha : Array E 2#usize) (g : G)
    (geometry : verifier.QueryGeometry) (hook : verifier.candidate.one_tx.Hook)
    (d : Relation.ModelData) (q : Fin 22 → Fin 262144) (modelRho : KQ) :
    SecondFoldEndpoint openings queries rho alpha g geometry hook d q modelRho ↔
      Messages.GeomFact_rhs2 openings queries rho alpha g geometry hook d q modelRho := Iff.rfl

#print axioms secondFold_is_geomFact
end AspisRefine.Join
end
```

## AspisJoinInterfaceOC

```lean
import AspisJoinInterface
import AspisCollisionConsistency

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
open AspisAcceptance (EW KQ Rounds)
open RawCutTranscriptRun (ErasedPrefix)
open RecordedBinaryExperimentBin (SourceInputs)
attribute [local instance] Classical.propDecidable

/-- First-fold refinement off the all-three-tree duplicate-leaf collision event.
This covers C1 base/tail, C2 extension lanes, and the tree-2 RHS accumulator. -/
def FirstFoldEndpointOC (H : Bytes → State) (parsed : Parsed)
    (openings : Slice U8) (p : verifier.Prepared) (g : G)
    (geometry : verifier.QueryGeometry) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  ¬ Collision.LeafDupColl H parsed q →
  FirstFoldEndpoint openings p g geometry d q rho

/-- Second-fold refinement under the same all-three-tree off-collision premise. -/
def SecondFoldEndpointOC (H : Bytes → State) (parsed : Parsed) (openings : Slice U8)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (alpha : Array E 2#usize) (g : G) (geometry : verifier.QueryGeometry)
    (hook : verifier.candidate.one_tx.Hook) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (modelRho : KQ) : Prop :=
  ¬ Collision.LeafDupColl H parsed q →
  SecondFoldEndpoint openings queries rho alpha g geometry hook d q modelRho

/-- Authenticated first-fold guard. The OC family is retained for the historical
record; composition uses this family with model authentication success. -/
def FirstFoldEndpointOCA (H : Bytes → State) (parsed : Parsed)
    (openings : Slice U8) (p : verifier.Prepared) (g : G)
    (geometry : verifier.QueryGeometry) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true →
  ¬ Collision.LeafDupColl H parsed q →
  FirstFoldEndpoint openings p g geometry d q rho

/-- Authenticated second-fold guard, with the same unchanged collision event. -/
def SecondFoldEndpointOCA (H : Bytes → State) (parsed : Parsed) (openings : Slice U8)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (alpha : Array E 2#usize) (g : G) (geometry : verifier.QueryGeometry)
    (hook : verifier.candidate.one_tx.Hook) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (modelRho : KQ) : Prop :=
  (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true →
  ¬ Collision.LeafDupColl H parsed q →
  SecondFoldEndpoint openings queries rho alpha g geometry hook d q modelRho

/-- Successful authentication supplies payload consistency off the three-tree event. -/
theorem second_payload_consistent (H : Bytes → State) (stored : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed stored = some parsed) (q : Fin 22 → Fin 262144)
    (hm : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q) :
    ∀ i j : Fin 22, (q i).val / 4 = (q j).val / 4 →
      OraclePortPackedChoiceC4.payload parsed 2 i.val =
        OraclePortPackedChoiceC4.payload parsed 2 j.val := by
  intro i j same
  apply Collision.merged_duplicate_payload H stored parsed hp q ⟨2, by omega⟩ i j
    (AspisOneTx.short_accepted H _ hm _ (AspisOneTx.merged_member parsed q 2 (by omega))) clean
  simpa [OraclePortSelectedDraft.index, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using same

#print axioms second_payload_consistent
end AspisRefine.Join
end
```

## AspisDigMsgsRelation

```lean
import AspisDigMsgsParser
import AspisPreparedModelBridge

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft

/-- Identify the actual returned values, rather than existential serializers.
The upstream relation theorem separately supplies both boundary identities. -/
theorem claim_after_two_rounds (b0 b1 : Slice U8)
    (c0 c1 : Fin 7 → AspisWideTower.WideExact)
    (hb0 : Relation.Coefficients b0 c0) (hb1 : Relation.Coefficients b1 c1)
    (alpha0 alpha1 initial claim0 claim1 : aspis_core.field.wide_exact.WideExact)
    (ha0 : CanonE alpha0) (ha1 : CanonE alpha1) (hc : CanonE initial)
    (h0 : verifier.finish_relation_round b0 alpha0 initial 0#usize = .ok (.Ok claim0))
    (h1 : verifier.finish_relation_round b1 alpha1 claim0 1#usize = .ok (.Ok claim1)) :
    CanonE claim1 ∧
      absE claim1 = @Polynomial.eval AspisWideTower.WideExact Relation.wideDirectSemiring
        (absE alpha1) (OpeningPolynomialView.polynomial c1) := by
  obtain ⟨v0,cv0,ev0,hr0⟩ := Relation.finish_relation_round_refines b0 c0 hb0
    alpha0 initial ha0 hc 0#usize
  have e0 : claim0 = v0 := by
    rw [hr0] at h0
    split at h0 <;> simp_all
  subst claim0
  obtain ⟨v1,cv1,ev1,hr1⟩ := Relation.finish_relation_round_refines b1 c1 hb1
    alpha1 v0 ha1 cv0 1#usize
  have e1 : claim1 = v1 := by
    rw [hr1] at h1
    split at h1 <;> simp_all
  subst claim1
  exact ⟨cv1,ev1⟩

/-- Authorized pending P1-GEOM interface: on a successful fold_sums execution,
the returned rhs2 is canonical and denotes the unchanged model's rhs2Of.
The lane lead must discharge this exact implication at merge. -/
def GeomFact_rhs2 (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : verifier.QueryGeometry) (hook : verifier.candidate.one_tx.Hook)
    (d : Relation.ModelData) (q : Fin 22 → Fin 262144)
    (modelRho : AspisAcceptance.KQ) : Prop :=
  ∀ sums, verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry hook =
      .ok (.Ok sums) → CanonE sums.rhs2 ∧
    absE sums.rhs2 = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK modelRho
      (QueryResidualBridge.values d q)

#print axioms claim_after_two_rounds
#print axioms GeomFact_rhs2
end AspisRefine.Messages

namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft

private theorem take33_self (tr : RawCutTranscriptRun.ErasedPrefix)
    (h : tr.rounds.length ≤ 33) : AspisOneTx.take33 tr = tr := by
  cases tr
  simp only [AspisOneTx.take33]
  congr 1
  exact List.take_of_length_le h

/-- Packed row 33, composed from the landed parser/relation results and the
explicit pending geometry interface. Query/input and polynomial projections
remain caller joins; none asserts a claim or message equality. -/
theorem row33_relation_fold
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (proof : Slice U8)
    (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source)
    (H : Bytes → State)
    (hbounds : ParseFact_rowBounds (codecModelBytes proof) (Parser.abstractPackedParsed proof source))
    (hpublic : PublicFact_valid pub) (htag : PublicFact_tag pub (codecModelBytes proof))
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hq : OraclePortSelectedDraft.queries
      (AspisOneTx.take33 (transcript D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33)) = some q)
    (hi : OraclePortStoredDecisionDraftC4.input (Parser.abstractPackedParsed proof source) q
      (AspisOneTx.take33 (transcript D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33)) = some i)
    (c0 c1 : Fin 7 → AspisWideTower.WideExact)
    (hb0 : Relation.Coefficients source.1.round0 c0)
    (hb1 : Relation.Coefficients source.1.round1 c1)
    (alpha0 alpha1 initial claim0 claim1 : aspis_core.field.wide_exact.WideExact)
    (ha0 : CanonE alpha0) (ha1 : CanonE alpha1) (hc : CanonE initial)
    (h0 : verifier.finish_relation_round source.1.round0 alpha0 initial 0#usize = .ok (.Ok claim0))
    (h1 : verifier.finish_relation_round source.1.round1 alpha1 claim0 1#usize = .ok (.Ok claim1))
    (hpoly : i.data.p1 = OpeningPolynomialView.polynomial c1)
    (halpha : i.data.alpha1 = absE alpha1)
    (openings : Slice U8) (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : verifier.QueryGeometry) (hook : verifier.candidate.one_tx.Hook)
    (sums : verifier.candidate.one_tx.FoldSums)
    (hsums : verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry hook = .ok (.Ok sums))
    (GeomFact_rhs2 : GeomFact_rhs2 openings queries rho alpha g geometry hook i.data q
      (SelectedChallengeMap.rhoOf i.rho)) :
    absE claim1 = i.data.p1.eval i.data.alpha1 ∧
    absE sums.rhs2 = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK
      (SelectedChallengeMap.rhoOf i.rho) (QueryResidualBridge.values i.data q) ∧
    msgsOf D E pub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) H 33 =
      AspisR33.claimsMessage (absE claim1) (absE sums.rhs2) ∧
    ∃ raw : Array U8 64#usize,
      verifier.candidate.one_tx.claims_bytes claim1 sums.rhs2 = .ok raw ∧
      LiteralTranscript.erase (msgsOf D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33) =
        .payload (AspisRows40.Protocol.finalMessage (codecModelBytes (Array.to_slice raw))
          (by have hh := raw.property; simp [codecModelBytes,Array.to_slice])) := by
  obtain ⟨cc,ec⟩ := claim_after_two_rounds source.1.round0 source.1.round1 c0 c1
    hb0 hb1 alpha0 alpha1 initial claim0 claim1 ha0 ha1 hc h0 h1
  have ec' : absE claim1 = i.data.p1.eval i.data.alpha1 := by
    rw [hpoly,halpha]
    exact ec.trans (Relation.polynomial_eval_field_agrees _ _).symm
  obtain ⟨cr,er⟩ := GeomFact_rhs2 sums hsums
  have hp := packed_parsed Contract_sliceArrayNe proof source hsource
  have hl := (packed_wire_length Contract_sliceArrayNe proof source hsource).2
  have ha := aligned33 D E pub (codecModelBytes proof)
    (Parser.abstractPackedParsed proof source) H (by omega) hbounds hpublic htag
  have hat : Aligned (Parser.abstractPackedParsed proof source)
      (AspisOneTx.take33 (transcript D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33)) := by
    rw [take33_self _ (by rw [transcript_length D E pub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) H 33])]
    exact ha
  have hr := (AspisR33.read33Bytes_typed_agreement _ _ _ q i hp hat hq hi).1
  have hm : msgsOf D E pub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) H 33 =
      AspisR33.claimsMessage (absE claim1) (absE sums.rhs2) := by
    rw [row33_consistent]
    apply AspisR33.derived33_success
    change AspisR33.read33Bytes _ _ = _
    simpa only [ec',er] using hr
  obtain ⟨raw,hs,hmraw,_⟩ := claims_supplier claim1 sums.rhs2 cc cr
  exact ⟨ec',er,hm,raw,hs,by rw [hm]; exact hmraw⟩

#print axioms row33_relation_fold
end AspisRefine.Messages
```

## contracts/CoreOptionResultCombinators_unwrapOrElse

```lean
import AspisDig

/-! CoreOptionResultCombinators (HM-C), core::result::Result::unwrap_or_else.
The Ok branch does not call the closure. The Err branch calls it once on the
error, propagating its abort, if any. This is a hypothesis, not an axiom. -/
set_option autoImplicit false
namespace AspisX1
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop :=
  ∀ {T E F : Type} (inst : core.ops.function.FnOnce F E T)
      (r : core.result.Result T E) (f : F),
    core.result.Result.unwrap_or_else inst r f =
      match r with
      | .Ok x => .ok x
      | .Err e => inst.call_once f e

end AspisX1
```

## contracts/CoreArraySliceOps_sliceArrayNe

```lean
import AspisX1.Funs

/-! Contract hypothesis for CoreArraySliceOps (HM-D), verifier trust map
ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv at research 3dbb6b35d88, row
`core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne`.
No axiom is declared. Only the concrete emitted u8 comparison is specified.

Pinned MIR toolchain: rustc 1.100.0-nightly (923c95cdf 2026-09-16),
nightly-2026-09-17. library/core/src/array/equality.rs:43-67 implements ne
by returning true for a length mismatch and array inequality otherwise.
https://github.com/rust-lang/rust/blob/923c95cdf/library/core/src/array/equality.rs
-/
namespace AspisX1
open Aeneas Aeneas.Std

/-- Byte slice/array PartialEq::ne returns list inequality, without abort. -/
def _root_.AspisContracts.CoreArraySliceOps.sliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))

#print axioms AspisContracts.CoreArraySliceOps.sliceArrayNe
end AspisX1
```

## contracts/CoreArraySliceOps_arrayMap

```lean
import AspisDig

/-! CoreArraySliceOps / core::array::map. The stateful closure is called in
increasing index order; the output has that same order. Result failures are
closure aborts, not Rust Result values. The discarded final closure is owned
by map. Contract hypothesis only, never an axiom. -/
set_option autoImplicit false
namespace AspisX1
open Aeneas Aeneas.Std

/-- Sequential FnMut semantics, retaining state between elements. -/
def _root_.AspisContracts.CoreArraySliceOps.mapList {T F U : Type}
    (inst : core.ops.function.FnMut F T U) : List T → F → Result (List U × F)
  | [], f => .ok ([], f)
  | x::xs, f => do
      let (y,f') ← inst.call_mut f x
      let (ys,f'') ← AspisContracts.CoreArraySliceOps.mapList inst xs f'
      .ok (y::ys,f'')

def _root_.AspisContracts.CoreArraySliceOps.arrayMap : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapList inst a.val f
        Result.ok ys)

end AspisX1
```
