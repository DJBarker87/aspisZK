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

theorem code_zero : HonestOracle.code 0 = (0:State) := by
  funext j
  simp [HonestOracle.code]

/-- A length and two byte facts suffice for the fixed oracle's zero branch. -/
theorem oracle_zero (a : Bytes) (len : a.length ≠ 33)
    (b32 : a.getD 32 1 = 0) (b33 : a.getD 33 0 = 0) : HonestCausalSchedule.H a = 0 := by
  simp only [HonestCausalSchedule.H,HonestOracle.oracle,if_neg len,b32,ite_true,b33,
    HonestOracle.absorbed,show (0:Fin 256) ≠ 191 from by decide,ite_false,code_zero]

/-- Fixed zero-payload indexed leaves receive zero under the accepted witness oracle. -/
theorem zero_leaf (tag : Fin 256) (s : State) (n : Nat) (hn : 34 ≤ n) :
    HonestCausalSchedule.H ([16,tag] ++ List.replicate n 0 ++ bytes s) = 0 := by
  apply oracle_zero
  · simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]
    omega
  · change (List.replicate n (0:Fin 256) ++ bytes s).getD 30 1 = 0
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
    simp [List.getElem?_replicate,show 30 < n by omega]
  · change (List.replicate n (0:Fin 256) ++ bytes s).getD 31 0 = 0
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
    simp [List.getElem?_replicate,show 31 < n by omega]

theorem indexed_leaf_zero (b : Leaf) (i : Nat) :
    HonestCausalSchedule.H (Round157.indexedAddress b i) = 0 :=
  zero_leaf (Round84.treeTag .C1) (Round157.salt b i) 480 (by omega)

theorem node_zero : HonestCausalSchedule.H (Fixed.nodeAddress 0 0) = 0 := by
  apply oracle_zero
  · simp [Fixed.nodeAddress,bytes_length]
  · change (bytes (0:State) ++ bytes (0:State)).getD 31 1 = 0
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [bytes_length]; omega)]
    simp [bytes]
  · change (bytes (0:State) ++ bytes (0:State)).getD 32 0 = 0
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [bytes_length]),bytes_length]
    simp [bytes]

theorem indexed_zero (b : Leaf) (n i : Nat) :
    Round157.indexedValue b HonestCausalSchedule.H n i = 0 := by
  induction n generalizing i with
  | zero => exact indexed_leaf_zero b i
  | succ n ih => rw [Round157.indexedValue,ih,ih]; exact node_zero

/-- The last two bytes of an embedded base-field QM31 encoding vanish. -/
theorem qm_tail (x : AspisV8R15.ExactTowerBase.M31Exact) :
    (ExactLeafFieldCodec.encodeQM31 (algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact x)).getD 14 0 = 0 ∧
    (ExactLeafFieldCodec.encodeQM31 (algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact x)).getD 15 0 = 0 := by
  have component : ((algebraMap AspisV8R15.ExactTowerBase.M31Exact
      AspisV8R15.ExactTowerBase.QM31Exact) x).im.im = 0 := rfl
  change RetainedFieldByteCodec.encodeM31LE (RetainedExactLimbCodec.m31ResidueEquiv.symm
    (((algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact) x).im.im)) 2 = 0 ∧
    RetainedFieldByteCodec.encodeM31LE (RetainedExactLimbCodec.m31ResidueEquiv.symm
    (((algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact) x).im.im)) 3 = 0
  rw [component,map_zero]
  exact ⟨rfl,rfl⟩

theorem c2_slot_tail (x : Fin 2 → AspisV8R15.ExactTowerBase.M31Exact) :
    (MixedLeafEncoding.encodeC2Slot (fun j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x j))).getD 30 0 = 0 ∧
    (MixedLeafEncoding.encodeC2Slot (fun j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x j))).getD 31 0 = 0 := by
  simp only [MixedLeafEncoding.encodeC2Slot,List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right
    (by rw [ExactLeafFieldCodec.encodeQM31_length]; omega :
      (ExactLeafFieldCodec.encodeQM31 (algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x 0))).length ≤ 30),
    List.getElem?_append_right
    (by rw [ExactLeafFieldCodec.encodeQM31_length]; omega :
      (ExactLeafFieldCodec.encodeQM31 (algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x 0))).length ≤ 31),
    ExactLeafFieldCodec.encodeQM31_length]
  exact qm_tail (x 1)

theorem c2_tail (x : Fin 4 → Fin 2 → AspisV8R15.ExactTowerBase.M31Exact) :
    (MixedLeafEncoding.encodeC2 (fun k j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x k j))).getD 30 0 = 0 ∧
    (MixedLeafEncoding.encodeC2 (fun k j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x k j))).getD 31 0 = 0 := by
  rw [MixedLeafEncoding.encodeC2,List.ofFn_succ,List.flatMap_cons]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left
    (by rw [MixedLeafEncoding.encodeC2Slot_length]; omega :
      30 < (MixedLeafEncoding.encodeC2Slot (fun j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x 0 j))).length),
    List.getElem?_append_left
    (by rw [MixedLeafEncoding.encodeC2Slot_length]; omega :
      31 < (MixedLeafEncoding.encodeC2Slot (fun j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x 0 j))).length)]
  exact c2_slot_tail (x 0)

#print axioms code_zero
#print axioms oracle_zero
#print axioms zero_leaf
#print axioms indexed_leaf_zero
#print axioms node_zero
#print axioms indexed_zero
#print axioms qm_tail
#print axioms c2_slot_tail
#print axioms c2_tail
end AspisRR.Round158
end
