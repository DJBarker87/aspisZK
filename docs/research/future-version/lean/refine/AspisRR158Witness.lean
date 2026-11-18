import AspisRR158Roots

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round158
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestCommittedWords.baseWord

/-- The C2 leaf's base-field embedding supplies both zero bytes structurally. -/
theorem c2_leaf_zero (d : HonestSpend.Data) (i : Nat) :
    HonestCausalSchedule.H (HonestPackedOpenings.preimage
      (HonestAcceptedWitnessData.c1 d) (HonestAcceptedWitnessData.c2 d)
      (HonestAcceptedWitnessData.folded d) HonestAcceptedWitnessData.salts 1 i) = 0 := by
  have tail := c2_tail (fun k j => HonestCommittedWords.baseWord d HonestWordPacking.rowEquiv
    ⟨26+j.val,by omega⟩ (HonestWordPacking.initialIndex i k))
  apply oracle_zero
  · simp only [HonestPackedOpenings.preimage,show (1:Nat) ≠ 0 by omega,ite_false,ite_true,
      BinMerkle32Leaf.leafInput,List.length_cons,List.length_append,MixedLeafEncoding.encodeC2_length,bytes_length]
    omega
  · change (MixedLeafEncoding.encodeC2 (HonestAcceptedWitnessData.c2 d i) ++ bytes (0:State)).getD 30 1 = 0
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [MixedLeafEncoding.encodeC2_length]; omega)]
    have eq := tail.1
    rw [List.getD_eq_getElem?_getD] at eq
    have hit : (MixedLeafEncoding.encodeC2 (HonestAcceptedWitnessData.c2 d i))[30]? = some 0 := by
      have hlt : 30 < (MixedLeafEncoding.encodeC2 (HonestAcceptedWitnessData.c2 d i)).length := by
        rw [MixedLeafEncoding.encodeC2_length]; omega
      rw [List.getElem?_eq_getElem hlt] at eq ⊢
      exact congrArg some eq
    rw [hit]
    rfl
  · change (MixedLeafEncoding.encodeC2 (HonestAcceptedWitnessData.c2 d i) ++ bytes (0:State)).getD 31 0 = 0
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [MixedLeafEncoding.encodeC2_length]; omega)]
    exact tail.2

theorem c2_layer_zero (d : HonestSpend.Data) (n i : Nat) :
    HonestSparseTree.layer HonestCausalSchedule.H
      (fun j => HonestCausalSchedule.H (HonestPackedOpenings.preimage
        (HonestAcceptedWitnessData.c1 d) (HonestAcceptedWitnessData.c2 d)
        (HonestAcceptedWitnessData.folded d) HonestAcceptedWitnessData.salts 1 j)) n i = 0 := by
  induction n generalizing i with
  | zero => exact c2_leaf_zero d i
  | succ n ih =>
    rw [HonestSparseTree.layer,ih,ih]
    convert node_zero using 1
    congr 1
    simp only [BinMerkle32Path.nodeInput,BinMerkle32Path.nodeBytes,
      OracleDecisionMultiTree.children,BinMerkle32Path.childByte,Fixed.nodeAddress]
    simp [bytes,List.ofFn_succ]

theorem stored_root_one (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :
    OraclePortBatchDraft.committedRoot (HonestAcceptedWitnessData.stored d n0 n1 n2) 1 = 0 := by
  have root := HonestStoredRoots.roots (HonestAcceptedWitnessData.roots d 0)
    (HonestAcceptedWitnessData.roots d 1) (HonestAcceptedWitnessData.roots d 2)
    (HonestSemanticTerminal.payloads d 0) (HonestRestoredFoldChecks.openingData d HonestStoredOpening.zeroCS 0)
    (HonestAcceptedWitnessData.c1 d) (HonestAcceptedWitnessData.c2 d)
    (HonestAcceptedWitnessData.folded d) HonestAcceptedWitnessData.salts n0 n1 n2 (HonestFinalPairs.pairs d) (1:Fin 3)
  exact root.trans (c2_layer_zero d 18 0)

/-- One fixed submitted byte proof, chosen from existing constructive slot data. -/
def acceptedInput (D : LiteralByteProtocol.Decoder) : OraclePortStoredExperimentC4.Input :=
  HonestAcceptedWitnessData.input HonestSpend.explicitData
    (Classical.choose (HonestAcceptedRun.accepted D HonestSpend.explicitData))
    (Classical.choose (Classical.choose_spec (HonestAcceptedRun.accepted D HonestSpend.explicitData)))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec (HonestAcceptedRun.accepted D HonestSpend.explicitData))))

theorem acceptedInput_accepts (D : LiteralByteProtocol.Decoder) :
    Transport.ModelAccepts D HonestCausalSchedule.H (acceptedInput D) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (HonestAcceptedRun.accepted D HonestSpend.explicitData)))

theorem acceptedInput_parse (D : LiteralByteProtocol.Decoder) :
    ∃ p, AspisOneTx.parseSummed (acceptedInput D).stored = some p ∧
      OraclePortBatchDraft.committedRoot p 1 = 0 := by
  unfold acceptedInput
  generalize Classical.choose (HonestAcceptedRun.accepted D HonestSpend.explicitData) = n0
  generalize Classical.choose (Classical.choose_spec (HonestAcceptedRun.accepted D HonestSpend.explicitData)) = n1
  generalize Classical.choose (Classical.choose_spec (Classical.choose_spec (HonestAcceptedRun.accepted D HonestSpend.explicitData))) = n2
  refine ⟨HonestAcceptedWitnessData.stored HonestSpend.explicitData n0 n1 n2,?_,stored_root_one _ _ _ _⟩
  exact HonestStoredOpening.parseSummed_result ..

theorem acceptedInput_new (D : LiteralByteProtocol.Decoder) :
    (acceptedInput D).statement ≠ Round155.fixedPublic := by
  intro eq
  have len := congrArg (fun x : Public => x.pubBytes.length) eq
  change (HonestPublic.protocolPublic HonestSpend.explicitData).pubBytes.length = 0 at len
  rw [HonestPublic.protocolPublic_bytes,HonestPublic.bytes_length] at len
  omega

#print axioms c2_leaf_zero
#print axioms c2_layer_zero
#print axioms stored_root_one
#print axioms acceptedInput_accepts
#print axioms acceptedInput_parse
#print axioms acceptedInput_new
end AspisRR.Round158
end
