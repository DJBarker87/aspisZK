import AspisPublicationBoundary

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The second actual query of a valid row-zero message. It contains the
answer to the first query. This is the existing canonical row-zero codec. -/
def rowZeroAddress (s : State) : Bytes :=
  (PublicInitFrame.row0 SelectedTranscriptParams.params
    (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D]) s).toBytes

theorem rowZeroAddress_injective : Function.Injective rowZeroAddress := by
  intro a b eq
  have h := congrArg (List.take 32) eq
  simp only [rowZeroAddress,PublicInitFrame.row0_prefix] at h
  exact List.ofFn_injective h

/-- Each row's calls are literally included in the complete 40-row verifier,
before its terminal decision. No assumption of acceptance or canonicality. -/
theorem verifier_row_reads (D : LiteralByteProtocol.Decoder) (parse : FullProofParser)
    (H : Bytes → State) (p : Publication) (j : Nat) (bound : j < 40)
    (e : Bytes × State)
    (he : e ∈ (eval H (AspisR33.chainR33 (AspisR33.pr D) p.proofBytes H
      p.statement (parse p.proofBytes) j).toProgram).1) :
    e ∈ verifierReplay D parse H p := by
  unfold verifierReplay verifier
  rw [AspisR33.Decision.verifier_eval]
  apply List.mem_append_left
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr bound,rfl⟩,he⟩

/-- Fixed record, fixed parser: the actual second read varies with the first
oracle answer. This concerns the pinned full verifier, not an added head. -/
theorem verifier_rowZero_read (D : LiteralByteProtocol.Decoder) (parse : FullProofParser)
    (H : Bytes → State) (p : Publication) (root : State)
    (word : LiteralTranscript.C1Word)
    (initial : parse p.proofBytes 0 = .initial root word) :
    rowZeroAddress (H (PublicInitFrame.frame p.statement.pubBytes root)) ∈
      verifierExposedAt D parse H p := by
  apply List.mem_map.mpr
  let a := rowZeroAddress (H (PublicInitFrame.frame p.statement.pubBytes root))
  refine ⟨(a,H a),verifier_row_reads D parse H p 0 (by omega) (a,H a) ?_,rfl⟩
  simp only [AspisR33.chainR33,AspisR33.transcriptR33,AspisR33.pr,
    AspisR33.protocolR33,show (0 : Nat) ≠ 33 by omega,if_false,initial]
  rw [LiteralByteSampler.eval_eq]
  simp only [LiteralTranscript.samp,LiteralTranscript.erase,UnifiedSampler.samp,
    DuplexSamplers.initial_eval,mapView,List.map_cons,List.map_nil]
  simp only [PublicInitFrame.addr_bytes]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- A reconstruction-domain obstruction on the actual full verifier: there
is no single EXACT address list for every oracle at a fixed record whose
row-zero message has the required initial constructor. It does not assert
that the record is accepted under both oracles, or refute recovery restricted
to actual emitted records and their matching programmed oracle. -/
theorem no_oracle_free_exact_verifier_exposure
    (D : LiteralByteProtocol.Decoder) (parse : FullProofParser) (p : Publication)
    (root : State) (word : LiteralTranscript.C1Word)
    (initial : parse p.proofBytes 0 = .initial root word) :
    ¬ ∃ xs : List Bytes, ∀ H : Bytes → State, verifierExposedAt D parse H p = xs := by
  rintro ⟨xs,all⟩
  let H0 : Bytes → State := fun _ => root
  have short : xs.length < Fintype.card State := by
    rw [← all H0]
    simp only [verifierExposedAt,List.length_map]
    rw [PTOP.AspisPrivacyCertificate49P.state_bits49]
    exact lt_of_le_of_lt (verifier_budget D parse H0 p) (by norm_num)
  obtain ⟨s,missing⟩ := missing_injective_image rowZeroAddress rowZeroAddress_injective xs short
  apply missing
  rw [← all (fun _ => s)]
  exact verifier_rowZero_read D parse (fun _ => s) p root word initial

#print axioms rowZeroAddress_injective
#print axioms verifier_row_reads
#print axioms verifier_rowZero_read
#print axioms no_oracle_free_exact_verifier_exposure
end ManySpend2.AspisPublication
