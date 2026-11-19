import AspisRR161Obstruction
import AspisRR161Nonvacuity

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round161
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

open AspisRefine
attribute [local irreducible] Round157.indexedValue Round157.indexedLog Round157.indexedEvents
  Round157.jointRun Round157.jointLog HonestSpend.explicitData

abbrev zeroC1 : Nat → MixedLeafEncoding.C1 := fun _ _ => (fun _ => 0,0)
abbrev zeroC2 : Nat → MixedLeafEncoding.C2 := fun _ _ _ => 0
abbrev zeroV : Nat → FoldedLeafCodec.Folded := fun _ _ => 0

def fixtureParsed : Parsed := HonestStoredRoots.result 0 0 0
  (HonestSemanticTerminal.payloads HonestSpend.explicitData 0)
  (HonestRestoredFoldChecks.openingData HonestSpend.explicitData HonestRestoredFunctionals.zeroCS 0)
  zeroC1 zeroC2 zeroV (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  (HonestFinalPairs.pairs HonestSpend.explicitData)

def fixtureInput (D : LiteralByteProtocol.Decoder) : Input :=
  {Round158.acceptedInput D with stored := fixtureParsed.wire}

theorem fixture_parse : AspisOneTx.parseSummed fixtureParsed.wire = some fixtureParsed :=
  HonestStoredRun.stored_parse ..

theorem fixture_root : committedRoot fixtureParsed 0 = 0 :=
  HonestStoredRoots.roots _ _ _ _ _ _ _ _ _ _ _ _ _ (0 : Fin 3)

theorem encoded_repeat {A : Type} (a : A) (f : A → Bytes) (k : Nat)
    (block : f a = List.replicate k 0) (n : Nat) :
    (List.replicate n a).flatMap f = List.replicate (n*k) 0 := by
  induction n with
  | zero => simp only [List.replicate_zero,List.flatMap_nil,Nat.zero_mul]
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,block,ih,← List.replicate_add]
    congr 1
    ring

theorem zero_m31_bytes : ExactLeafFieldCodec.encodeM31 0 = List.replicate 4 0 := by rfl
theorem zero_qm31_bytes : ExactLeafFieldCodec.encodeQM31 0 = List.replicate 16 0 := by rfl

theorem zero_slot_bytes : MixedLeafEncoding.encodeC1Slot (fun _ => 0,0) =
    List.replicate 120 0 := by
  rw [MixedLeafEncoding.encodeC1Slot,List.ofFn_const,
    encoded_repeat _ _ 4 zero_m31_bytes,zero_qm31_bytes,← List.replicate_add]

theorem zero_c1_bytes : MixedLeafEncoding.encodeC1 (zeroC1 0) = List.replicate 480 0 := by
  rw [MixedLeafEncoding.encodeC1,List.ofFn_const,encoded_repeat _ _ 120 zero_slot_bytes]

theorem stored_leaf (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → SemanticCoefficientCodec.LowWide) (b y : Fin 29 → SemanticCoefficientCodec.LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (pos : Fin 22) (kind : Fin 3) :
    leaf (HonestStoredRun.parsed r0 r2 p a b y inactive polys c1 c2 v s n0 n1 n2 pairs)
      kind.val pos.val = HonestPackedOpenings.preimage c1 c2 v s kind.val
        (index HonestMergedOrder.queries kind.val pos.val) := by
  have h := HonestPackedOpenings.leaf_read c1 c2 v s
    (HonestStoredProof.front r0 r2 p a b y inactive polys)
    (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2 ++ HonestCertificate.certificate pairs)
    (HonestStoredProof.front_length ..)
    (SemanticPrefixCodec.encodeFull p ++
      [HonestCompactRows.header 25 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow a,
       HonestCompactRows.header 26 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow b]) pos kind
  simpa only [HonestStoredRun.parsed,HonestStoredRun.stored,HonestStoredRun.preCertificate,
    List.append_assoc] using h

theorem fixture_leaf : leaf fixtureParsed 0 0 = Round158.probe := by
  have h : leaf fixtureParsed 0 0 = HonestPackedOpenings.preimage zeroC1 zeroC2 zeroV
      (fun _ _ => 0) 0 (index HonestMergedOrder.queries 0 0) :=
    stored_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (0:Fin 22) (0:Fin 3)
  rw [h]
  simp only [HonestPackedOpenings.preimage,ite_true]
  rw [show MixedLeafEncoding.encodeC1 (zeroC1 (index HonestMergedOrder.queries 0 0)) =
    List.replicate 480 0 from zero_c1_bytes]
  rfl

/-- Symbolic first cell: no reduction of the height-18 tree. -/
theorem first_indexed_log (b : Leaf) (H : Bytes → State) (n : Nat) :
    (Round157.indexedLog b H n 0)[0]? = some (Round157.indexedAddress b 0,H (Round157.indexedAddress b 0)) := by
  induction n with
  | zero => simp only [Round157.indexedLog,List.getElem?_cons_zero]
  | succ n ih =>
    have pos : 0 < Round89.cellCount n := by cases n <;> simp only [Round89.cellCount] <;> omega
    rw [Round157.indexedLog,List.getElem?_append_left (by
      rw [List.length_append,Round157.indexed_log_length,Round157.indexed_log_length]
      omega),List.getElem?_append_left (by
        rw [Round157.indexed_log_length]
        omega)]
    exact ih

theorem first_indexed_event (b : Leaf) (H : Bytes → State) (root : State) (n : Nat) :
    (Round157.indexedEvents b H root n 0 0)[0]? = some
      (.commit .C1 (Round157.indexedLeaf b 0 (H (Round157.indexedAddress b 0)) root)
        (H (Round157.indexedAddress b 0)) false false (H (Round157.indexedAddress b 0),[])) := by
  induction n with
  | zero => simp only [Round157.indexedEvents,Round157.indexedValue,List.getElem?_cons_zero]
  | succ n ih =>
    have pos : 0 < Round89.cellCount n := by cases n <;> simp only [Round89.cellCount] <;> omega
    rw [Round157.indexedEvents,List.getElem?_append_left (by
      rw [List.length_append,Round157.indexed_events_length,Round157.indexed_events_length]
      omega),List.getElem?_append_left (by
        rw [Round157.indexed_events_length]; omega)]
    exact ih

#print axioms fixture_parse
#print axioms fixture_root
#print axioms zero_c1_bytes
#print axioms fixture_leaf
#print axioms first_indexed_log
#print axioms first_indexed_event
end AspisRR.Round161
end
