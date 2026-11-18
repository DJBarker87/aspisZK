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
attribute [local irreducible] HonestCommittedWords.baseWord HonestFrozenRoots.roots
  HonestSpend.explicitData HonestSemanticTerminal.payloads HonestRestoredFoldChecks.openingData
  HonestStoredRoots.result HonestStoredOpening.result HonestFinalPairs.pairs
  HonestCommittedWords.c1 HonestCommittedWords.c2 HonestOpeningFolds.V

theorem payload_zero (payload : Bytes) (s : State) (len : payload.length = 128)
    (tail : payload.getD 30 0 = 0 ∧ payload.getD 31 0 = 0) :
    HonestCausalSchedule.H (BinMerkle32Leaf.leafInput 0xf1 payload (bytes s)) = 0 := by
  apply oracle_zero
  · simp only [BinMerkle32Leaf.leafInput,List.length_cons,List.length_append,len,bytes_length]
    omega
  · change (payload ++ bytes s).getD 30 1 = 0
    have hit := List.getElem?_eq_getElem (show 30 < payload.length by omega)
    have val : payload[30]'(by omega) = 0 := by
      simpa only [List.getD_eq_getElem?_getD,hit,Option.getD_some] using tail.1
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),hit,val]
    rfl
  · change (payload ++ bytes s).getD 31 0 = 0
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]
    exact tail.2

theorem c2_generic_zero (x : Fin 4 → Fin 2 → AspisV8R15.ExactTowerBase.M31Exact) (s : State) :
    HonestCausalSchedule.H (BinMerkle32Leaf.leafInput 0xf1
      (MixedLeafEncoding.encodeC2 (fun k j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x k j))) (bytes s)) = 0 :=
  payload_zero _ s (MixedLeafEncoding.encodeC2_length _) (c2_tail x)

/-- The C2 leaf's base-field embedding supplies both zero bytes structurally. -/
theorem c2_leaf_zero (d : HonestSpend.Data) (i : Nat) :
    HonestCausalSchedule.H (HonestPackedOpenings.preimage
      (HonestAcceptedWitnessData.c1 d) (HonestAcceptedWitnessData.c2 d)
      (HonestAcceptedWitnessData.folded d) HonestAcceptedWitnessData.salts 1 i) = 0 := by
  change HonestCausalSchedule.H (BinMerkle32Leaf.leafInput 0xf1
    (MixedLeafEncoding.encodeC2 (HonestAcceptedWitnessData.c2 d i)) (bytes (0:State))) = 0
  exact c2_generic_zero (fun k j => HonestCommittedWords.baseWord d AspisR1.rowEquiv
    ⟨26+j.val,by omega⟩ (HonestWordPacking.initialIndex i k)) 0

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

theorem stored_root_one (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :
    OraclePortBatchDraft.committedRoot (HonestAcceptedWitnessData.stored d n0 n1 n2) 1 = 0 := by
  have root := HonestStoredRoots.roots (HonestAcceptedWitnessData.roots d 0)
    (HonestAcceptedWitnessData.roots d 1) (HonestAcceptedWitnessData.roots d 2)
    (HonestSemanticTerminal.payloads d 0) (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
    (HonestAcceptedWitnessData.c1 d) (HonestAcceptedWitnessData.c2 d)
    (HonestAcceptedWitnessData.folded d) HonestAcceptedWitnessData.salts n0 n1 n2 (HonestFinalPairs.pairs d) (1:Fin 3)
  have zeroRoot : HonestAcceptedWitnessData.roots d 1 = 0 := by
    unfold HonestAcceptedWitnessData.roots HonestFrozenRoots.roots
    exact c2_layer_zero d 18 0
  exact root.trans zeroRoot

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
  let n0 := Classical.choose (HonestAcceptedRun.accepted D HonestSpend.explicitData)
  let n1 := Classical.choose (Classical.choose_spec (HonestAcceptedRun.accepted D HonestSpend.explicitData))
  let n2 := Classical.choose (Classical.choose_spec (Classical.choose_spec (HonestAcceptedRun.accepted D HonestSpend.explicitData)))
  refine ⟨HonestAcceptedWitnessData.stored HonestSpend.explicitData n0 n1 n2,?_,stored_root_one _ _ _ _⟩
  exact HonestStoredRun.stored_parse ..

theorem acceptedInput_new (D : LiteralByteProtocol.Decoder) :
    (acceptedInput D).statement ≠ Round155.fixedPublic := by
  intro eq
  have len := congrArg (fun x : Public => x.pubBytes.length) eq
  change (HonestPublic.protocolPublic HonestSpend.explicitData).pubBytes.length = 0 at len
  rw [HonestPublic.protocolPublic_bytes,HonestPublic.bytes_length] at len
  omega

#print axioms payload_zero
#print axioms c2_generic_zero
#print axioms c2_leaf_zero
#print axioms c2_layer_zero
#print axioms stored_root_one
#print axioms acceptedInput_accepts
#print axioms acceptedInput_parse
#print axioms acceptedInput_new
end AspisRR.Round158
end
