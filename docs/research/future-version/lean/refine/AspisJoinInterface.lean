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
