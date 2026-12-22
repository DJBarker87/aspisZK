import Encoding8
import Record8
import Seeds7

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine3
open V2.Prover7.Withdrawal
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem payload_eq : payload = recorded := by
  obtain ⟨v,hv,h⟩ := Encoding.statement_exact stmt payment rfl valid
  have eq : pub = v := by
    have he := encoded.choose_spec.1.symm.trans hv
    simpa only [pub,Result.ok.injEq,core.result.Result.Ok.injEq] using he
  have val : (alloc.vec.Vec.deref pub).val = pub.val := by simp [alloc.vec.Vec.deref]
  rw [payload,val,eq,h]
  decide +kernel

#print axioms payload_eq

theorem statement_digest : digest0 = blockOfBytes publicBytes := by
  rw [digest0,payload_eq,sha256Real,public_hash]

theorem nonce_digest : nonce = blockOfBytes maskNonceBytes := by
  rw [nonce,secret,payload_eq,sha256Real]
  exact congrArg blockOfBytes maskNonce_hash

theorem leaf_digest : leaf = blockOfBytes leafSeedBytes := by
  rw [leaf,secret,payload_eq,sha256Real]
  exact congrArg blockOfBytes leafSeed_hash

theorem entropy_digest : entropy = blockOfBytes fieldEntropyBytes := by
  rw [entropy,secret,payload_eq,sha256Real]
  exact congrArg blockOfBytes fieldEntropy_hash

private theorem nonzero {bs : V2.Sound.RO.Exchange.Bytes} (len : bs.length = 32)
    (nz : bs.head? ≠ some 0) : blockOfBytes bs ≠ zeroBlk := by
  intro h
  have he := bytes_blockOfBytes bs len
  rw [h] at he
  apply nz
  rw [← he]
  simp [zeroBlk,bytes,Array.repeat_val,byte]

theorem nonce_ne : nonce ≠ zeroBlk := by
  rw [nonce_digest]
  exact nonzero rfl (by decide +kernel)

theorem leaf_ne : leaf ≠ zeroBlk := by
  rw [leaf_digest]
  exact nonzero rfl (by decide +kernel)

theorem entropy_ne : entropy ≠ zeroBlk := by
  rw [entropy_digest]
  exact nonzero rfl (by decide +kernel)

#print axioms statement_digest
#print axioms nonce_digest
#print axioms leaf_digest
#print axioms entropy_digest
#print axioms nonce_ne
#print axioms leaf_ne
#print axioms entropy_ne
end
end V2.Prover8
