import Part14_noise_8193

namespace V2.Prover14
open V2.Prover9 V2.ProverRefine2 V2.Sound.RO.Exchange
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem right_segment {key : ℕ → Bytes} {lo hi : ℕ} {xs ys : List ℕ}
    (len : 1 + xs.length = lo) (h : Segment key lo hi ys)
    (j : ℕ) (a : lo ≤ j) (b : j < hi) :
    sha256Real (key j) = reply (xs ++ ys) (j - 1) := by
  rw [h.2 j a b]
  unfold reply
  rw [List.getElem?_append_right (by omega : xs.length ≤ j - 1),
      show j - 1 - xs.length = j - lo by omega]

theorem tail_noise (j : ℕ) (a : 8193 ≤ j) (b : j < 8245) :
    sha256Real (noisePre ++ le64 j) = noiseAt j := by
  rw [noiseAt, if_neg (by omega : j ≠ 0), if_neg (Nat.ne_of_lt b)]
  unfold Record.noise
  refine right_segment (key := key_noise) ?_ Part14_noise_8193.checked j a b
  simp only [List.length_append]
  decide +kernel

#print axioms tail_noise
end V2.Prover14
