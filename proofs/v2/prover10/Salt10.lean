import FirstSalt10
import Seeds9
import MerkleTreeRefine

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Prover9
open V2.ProverRefine2 V2.ProverRefine4 V2.Sound.RO.Exchange
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

set_option linter.concreteInstances false

theorem seed [t : Tape] : tree aspis_core.r0.merkle.C1_TAG = blockOfBytes tree1Bytes := by
  have e : salt 125#u8 = blockOfBytes treeSeedBytes := by
    rw [salt_exact,← t.answers.treeSeed_eq]
    apply congrArg Tape.O
    decide +kernel
  rw [tree,e,octets_value,bytes_blockOfBytes _ (by decide),context_exact,← t.answers.tree1_eq]
  apply congrArg Tape.O
  decide +kernel

def c1Key (i : ℕ) : Bytes := tree1Bytes ++ le32 i

theorem c1_injective : Function.Injective (fun i : Fin 2097152 => c1Key i.val) := by
  intro i j h
  have read (n : Fin 2097152) : readWord tree1Bytes (c1Key n.val) = n.val := by
    rw [readWord,c1Key,List.drop_left,← List.append_nil (le32 n.val)]
    exact counter _ (by omega) []
  exact Fin.ext ((read i).symm.trans ((congrArg (readWord tree1Bytes) h).trans (read j)))

theorem outside (i : ℕ) : recordedOracle (c1Key i) = blockOfBytes [] := by
  have len : (c1Key i).length = 36 := by rw [c1Key,List.length_append]; rfl
  have hd : (c1Key i).head? = some 182 := rfl
  have ne (k : Bytes) (hk : k.head? ≠ some 182) : c1Key i ≠ k :=
    fun eq => hk ((congrArg List.head? eq).symm.trans hd)
  simp only [recordedOracle,len,hd]
  norm_num
  unfold fixedReply
  iterate 17 rw [ite_eq_right (ne _ (by decide +kernel))]

theorem salt_call [t : Tape] (i : Usize) (h : i.val < 2097152) :
    f5w24_prover.salt_at alg () (tree aspis_core.r0.merkle.C1_TAG) i =
      Result.ok (Tape.O (c1Key i.val)) := by
  rw [V2.ProverRefine4.salt_at_refines alg () Tape.O (pureDigest32_spec _) _ i (by omega),
    saltBlock,seed,octets_value,bytes_blockOfBytes _ (by decide)]
  rfl

theorem wrong_reply : recordedOracle firstKey ≠ sha256Real firstKey := by
  change recordedOracle (c1Key 929484) ≠ blockOfBytes (Sha256.hashBytes firstKey)
  rw [outside,firstSalt_hash]
  decide +kernel

#print axioms seed
#print axioms c1_injective
#print axioms outside
#print axioms salt_call
#print axioms wrong_reply
end
end V2.Prover10
