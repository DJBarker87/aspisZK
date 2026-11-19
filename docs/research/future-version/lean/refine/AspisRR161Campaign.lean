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
  HonestStoredRoots.roots .. (0 : Fin 3)

theorem zero_c1_bytes : MixedLeafEncoding.encodeC1 (zeroC1 0) = List.replicate 480 0 := by
  simp [MixedLeafEncoding.encodeC1,MixedLeafEncoding.encodeC1Slot,
    ExactLeafFieldCodec.encodeM31,ExactLeafFieldCodec.encodeQM31,
    FixedWidthEncoding.leBytes]

theorem fixture_leaf : leaf fixtureParsed 0 0 = Round158.probe := by
  have h := HonestPackedOpenings.leaf_read zeroC1 zeroC2 zeroV (fun _ _ => 0)
    _ _ (HonestStoredProof.front_length ..) _ (0:Fin 22) (0:Fin 3)
  change leaf fixtureParsed 0 0 = _ at h
  rw [h]
  change BinMerkle32Leaf.leafInput 0x71 (MixedLeafEncoding.encodeC1 (zeroC1 0)) (bytes (0:State)) = _
  rw [zero_c1_bytes]
  rfl

/-- Symbolic first cell: no reduction of the height-18 tree. -/
theorem first_indexed_log (b : Leaf) (H : Bytes → State) (n : Nat) :
    (Round157.indexedLog b H n 0)[0]? = some (Round157.indexedAddress b 0,H (Round157.indexedAddress b 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Round157.indexedLog,List.getElem?_append_left (by
      rw [List.length_append,Round157.indexed_log_length,Round157.indexed_log_length]
      have : 0 < Round89.cellCount n := by rw [Round89.cellCount_closed]; omega
      omega),List.getElem?_append_left (by
        rw [Round157.indexed_log_length]
        rw [Round89.cellCount_closed]; omega)]
    exact ih

theorem first_indexed_event (b : Leaf) (H : Bytes → State) (root : State) (n : Nat) :
    (Round157.indexedEvents b H root n 0 0)[0]? = some
      (.commit .C1 (Round157.indexedLeaf b 0 (H (Round157.indexedAddress b 0)) root)
        (H (Round157.indexedAddress b 0)) false false (H (Round157.indexedAddress b 0),[])) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Round157.indexedEvents,List.getElem?_append_left (by
      rw [List.length_append,Round157.indexed_events_length,Round157.indexed_events_length]
      rw [Round89.cellCount_closed]; omega),List.getElem?_append_left (by
        rw [Round157.indexed_events_length,Round89.cellCount_closed]; omega)]
    exact ih

#print axioms fixture_parse
#print axioms fixture_root
#print axioms zero_c1_bytes
#print axioms fixture_leaf
#print axioms first_indexed_log
#print axioms first_indexed_event
end AspisRR.Round161
end
