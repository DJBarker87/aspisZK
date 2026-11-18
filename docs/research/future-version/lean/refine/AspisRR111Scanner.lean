import AspisRR110ChosenCoverage
import AspisRR103PriorKernel

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round111
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired Round77
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- The actual bounded eight-block scanner, starting from the selected
chain's absorb answer. No accepted proof or candidate is an input. -/
def scanner (H : Bytes → State) (start : State) : Except Nat (List Nat) :=
  (QueryFirstRead.result SelectedTranscriptParams.params (fun a => H a.toBytes)
    (QuerySampler.state SelectedTranscriptParams.params (fun a => H a.toBytes) start)).1

def ScannerInside (H : Bytes → State) (start : State)
    (S : Finset (Fin 262144)) : Prop :=
  ∃ xs, scanner H start = .ok xs ∧
    ∀ x ∈ xs, (⟨x % 262144,Nat.mod_lt _ (by omega)⟩ : Fin 262144) ∈ S

/-- Exact row-31 output, retaining failure and success of the bounded scanner. -/
theorem row31_output (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase (pf 31) = .payload b) :
    (eval H (LiteralByteSampler.samp 31
      ((LiteralByteProtocol.protocol D).transcript H x pf 31) (pf 31)).toProgram).2.1 =
      .queries (scanner H (queryState D H x pf b 0)) := by
  rw [sampler_erased 31 _ _ b shape,LiteralByteSampler.eval_eq]
  simp only [LiteralTranscript.samp,LiteralTranscript.erase,UnifiedSampler.row_query,
    QuerySamplerBridge.output,mapView]
  rw [OraclePortFrameShapesC6.absorb_bytes]
  rfl

/-- The accepted transcript decoder reads precisely this scanner's output. -/
theorem accepted_scanner (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (q : Fin 22 → Fin 262144)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
    (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase ((AspisR33.Run.input P H).proof 31) = .payload b) :
    scanner H (queryState D H (AspisR33.Run.input P H).statement
      (AspisR33.Run.input P H).proof b 0) =
        .ok (List.ofFn (fun pos : Fin 22 => (q pos).val)) := by
  have atRow := LiteralByteRunFacts.transcript_index D H (AspisR33.Run.input P H).statement
    (AspisR33.Run.input P H).proof 33 31 (by omega)
  rw [AspisR33.Run.reached_take33] at query
  unfold queries at query
  simp only [OraclePortReachedRunC6.reached,LiteralTranscript.erasePrefix,
    List.getElem?_map,atRow,Option.map_some,Option.bind_some] at query
  have output := row31_output D H (AspisR33.Run.input P H).statement
    (AspisR33.Run.input P H).proof b shape
  change (match (eval H (LiteralByteSampler.samp 31
    ((LiteralByteProtocol.protocol D).transcript H (AspisR33.Run.input P H).statement
      (AspisR33.Run.input P H).proof 31) ((AspisR33.Run.input P H).proof 31)).toProgram).2.1 with
    | .queries (.ok bs) => LiteralQueryRead.decode bs
    | _ => none) = some q at query
  rw [output] at query
  cases scan : scanner H (queryState D H (AspisR33.Run.input P H).statement
      (AspisR33.Run.input P H).proof b 0) with
  | error e => simp [scan] at query
  | ok xs =>
      rw [scan] at query
      have decoded : LiteralQueryRead.decode xs = some q := query
      rw [← (LiteralQueryRead.decode_success xs q decoded).1]

/-- Carrier transport retains the scanner's list and all its coordinates. -/
theorem scanner_inside (H : Bytes → State) (start : State)
    (q : Fin 22 → Fin 262144) (S : Finset (Fin 262144))
    (scanned : scanner H start = .ok (List.ofFn (fun pos : Fin 22 => (q pos).val)))
    (covered : Round96.rawChoice q ⊆ S) : ScannerInside H start S := by
  refine ⟨_,scanned,?_⟩
  intro x mem
  obtain ⟨pos,eq⟩ := List.mem_ofFn.mp mem
  subst x
  have bounded := (q pos).isLt
  have same : (⟨(q pos).val % 262144,Nat.mod_lt _ (by omega)⟩ : Fin 262144) = q pos :=
    Fin.ext (Nat.mod_eq_of_lt bounded)
  rw [same]
  exact covered (Finset.mem_image.mpr ⟨pos,Finset.mem_univ _,rfl⟩)

#print axioms row31_output
#print axioms accepted_scanner
#print axioms scanner_inside
end AspisRR.Round111
end
