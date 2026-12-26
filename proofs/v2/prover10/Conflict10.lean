import WireSalt10
import Events9
import Replay8

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Sound.RO.Exchange
open V2.Prover9 V2.ProverRefine2 V2.ProverRefine4 V2.Prover8.Witness
open V2.ZK3.Campaign.Seeded.Online hiding body
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
attribute [local irreducible] proofVec recordedProof body log opensPart0 Events.combined

theorem recorded_window (tail : Bytes) : window (body ++ tail) = firstSaltBytes := by
  let pre := startBytes ++ sumcheck ++ folds
  have len : pre.length = 12952 := by
    simp only [pre,List.length_append,startBytes_len,sumcheck_len,folds_len]
  have first : ((opensPart0.drop 672).take 32) = firstSaltBytes := by decide +kernel
  unfold body
  iterate 4 rw [List.append_assoc]
  change window (pre ++ (opens ++ _)) = _
  rw [opens,List.flatten_cons,List.append_assoc opensPart0,window_at _ _ _ len
    (by rw [opensPart0_len]; decide),first]

theorem no_prefix {proof} (h : @layout Events.tape proof) (tail : Bytes) :
    bytes proof.val ≠ body ++ tail := by
  obtain ⟨i,_,hw⟩ := necessary_salt h
  change window (bytes proof.val) = octets (value (Events.combined (c1Key i))) at hw
  intro he
  rw [he,recorded_window,zero_salt,octets_value] at hw
  exact absurd hw (by decide +kernel)

theorem no_layout : ¬ @layout Events.tape proofVec := by
  intro h
  apply no_prefix h (cert ++ inverse)
  rw [zero_tail.1,encode,recordedProof,List.append_assoc]

#print axioms recorded_window
#print axioms no_prefix
#print axioms no_layout
end
end V2.Prover10
