import Window10
import Withdrawal9
import Table9

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Prover9 V2.ProverRefine2 V2.ProverRefine4 V2.ProverRefine3
open V2.ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  openingBytes tree Events.combined

theorem zero_salt (i : ℕ) : Events.combined (c1Key i) = blockOfBytes [] := by
  have len : (c1Key i).length = 36 := by rw [c1Key,List.length_append]; rfl
  have hd : (c1Key i).head? = some 182 := rfl
  have e : Events.early (c1Key i) = true := by rw [Events.early,len,hd]; decide
  rw [Events.combined,e,ite_eq_left rfl,outside]

theorem disagreement : Events.combined firstKey ≠ sha256Real firstKey := by
  change Events.combined (c1Key 929484) ≠ _
  rw [zero_salt,← outside]
  exact wrong_reply

theorem necessary_salt {t : Tape} {proof} (h : @layout t proof) :
    ∃ i < 2^21, window (bytes proof.val) = octets (value (t.O (c1Key i))) := by
  let : Tape := t
  obtain ⟨base,d,h1,h2,sem,o,i,a,b,f,c,root,q,hq,is,_,hs,ho,hi,ha,hb,hf,_,eq⟩ := h
  let u := Exchange.line (is 0)
  refine ⟨u.val,u.isLt,?_⟩
  have hp := prefix_length sem.val o i a b f root hs ho hi ha hb hf
  have salt_eq : saltBlock t.O (tree aspis_core.r0.merkle.C1_TAG) u.val = t.O (c1Key u.val) := by
    rw [saltBlock,seed,octets_value,bytes_blockOfBytes _ (by decide)]
    rfl
  rw [eq,← salt_eq]
  iterate 4 rw [List.append_assoc]
  refine first_window _ _ _ hp _ ?_ ?_
  · exact opening_salt _ _ _ _ _ _ _ _ _ u.val u.isLt
  · rw [octets_value,V2.ProverRefine2.bytes,List.length_map]
    exact Array.property _

#print axioms zero_salt
#print axioms disagreement
#print axioms necessary_salt
end
end V2.Prover10
