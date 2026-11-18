import AspisRR157Result
import AspisHonestAcceptedRun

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

/-- Fixed zero-payload indexed leaves receive zero under the accepted witness oracle. -/
theorem indexed_zero (b : Leaf) (n i : Nat) :
    Round157.indexedValue b HonestCausalSchedule.H n i = 0 := by
  induction n generalizing i with
  | zero =>
    change HonestOracle.oracle HonestQueryWords.block
      ([16,Round50.treeTag .C1] ++ List.replicate 480 0 ++ bytes (Round157.salt b i)) = 0
    simp [HonestOracle.oracle,HonestOracle.absorbed,HonestOracle.code,
      List.getD_eq_getElem?_getD,bytes_length]
  | succ n ih =>
    rw [Round157.indexedValue,ih,ih]
    change HonestOracle.oracle HonestQueryWords.block ([18] ++ bytes (0:State) ++ bytes (0:State)) = 0
    simp [HonestOracle.oracle,HonestOracle.absorbed,HonestOracle.code,bytes,
      List.getD_eq_getElem?_getD,List.ofFn_succ]

/-- The last two bytes of an embedded base-field QM31 encoding vanish. -/
theorem qm_tail (x : AspisV8R15.ExactTowerBase.M31Exact) :
    (ExactLeafFieldCodec.encodeQM31 (algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact x)).getD 14 0 = 0 ∧
    (ExactLeafFieldCodec.encodeQM31 (algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact x)).getD 15 0 = 0 := by
  simp [ExactLeafFieldCodec.encodeQM31,ListFieldCodec.encodeQM31Bytes,
    RetainedExactLimbCodec.qm31ExactLimbEquiv,RetainedExactLimbCodec.qm31ExactToLimbs,
    RetainedFieldByteCodec.encodeQM31LE,RetainedFieldByteCodec.encodeM31LE,
    RetainedFieldByteCodec.encodeWordLE,RetainedFieldByteCodec.m31AsRawWord,
    RetainedExactLimbCodec.m31ResidueEquiv,List.getD_eq_getElem?_getD]

#print axioms indexed_zero
#print axioms qm_tail
end AspisRR.Round158
end
