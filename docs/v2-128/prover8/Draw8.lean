import Seeds8
import Contracts8

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange V2.Sound.RO
open V2.Prover7.Withdrawal V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.PrivateDraws
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 512

def hit (seed : Block) (k : ℕ) :=
  (blockLowWords (sha256Real (traceNoiseKey seed k)) 0).val < p

private theorem head_hit (w : Fin 8 → Fin (2^31)) (h : (w 0).val < p) :
    ∃ m, PrivateDraws.first (V2.ZK.draw baseEquiv) 8 w = some m := by
  have limit : 2^31 - 2^31 % p = p := by decide
  rw [PrivateDraws.first]
  simp only [V2.ZK.draw,limit,ite_eq_left h,Option.isSome_some,ite_true]
  exact ⟨_,rfl⟩

theorem one_block (seed : Block) (k : ℕ) (h : hit seed k) :
    ∃ m, rustRunningStep sha256Real seed k = some (m,k+1) := by
  obtain ⟨m,hm⟩ := head_hit (blockLowWords (sha256Real (traceNoiseKey seed k))) h
  have h1 : firstBlockDraw sha256Real seed k = some m := hm
  exact ⟨m,by rw [rustRunningStep,h1]⟩

theorem sequence (seed : Block) (n k : ℕ) (h : ∀ j < n, hit seed (k+j)) :
    ∃ ms, rustRunningSeq sha256Real seed n k = some (ms,k+n) := by
  induction n generalizing k with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := one_block seed k (h 0 (by omega))
    obtain ⟨ms,hs⟩ := ih (k+1) (fun j hj => by
      rw [show k+1+j = k+(j+1) by omega]
      exact h (j+1) (by omega))
    refine ⟨m::ms,?_⟩
    rw [rustRunningSeq,hm]
    simp only [hs,show k+1+n=k+(n+1) by omega]

theorem noise_edges : hit (salt 126#u8) 0 ∧ hit (salt 126#u8) 8245 := by
  have key0 : traceNoiseKey (blockOfBytes noiseSeedBytes) 0 = noiseStartKey8 := by
    rw [traceNoiseKey,octets_value]
    decide +kernel
  have key1 : traceNoiseKey (blockOfBytes noiseSeedBytes) 8245 = noiseEndKey8 := by
    rw [traceNoiseKey,octets_value]
    decide +kernel
  simp only [hit,noise_seed,key0,key1,sha256Real,noiseStart_hash,noiseEnd_hash]
  decide +kernel

theorem running (h : ∀ k, 0 < k → k < 8245 → hit (salt 126#u8) k) :
    ∃ ms, rustRunningSeq sha256Real (salt 126#u8) 8246 0 = some (ms,8246) := by
  apply sequence
  intro j hj
  rw [Nat.zero_add]
  by_cases hl : j = 0
  · exact hl.symm ▸ noise_edges.1
  by_cases hr : j = 8245
  · exact hr.symm ▸ noise_edges.2
  exact h j (by omega) (by omega)

def accepts (seed : Block) (r : Fin 1024) :=
  let j : U32 := UScalar.ofNatCore r.val (by change r.val < 2^32; omega)
  (value (sha256Real (fRowKey0 seed j))).val < radix - radix % p^5

theorem sample_ok (seed : Block) (r : Fin 1024) (h : accepts seed r) :
    (colRowDraw sha256Real seed r).isSome = true := by
  unfold accepts at h
  simp only [colRowDraw,samplePair,V2.ZK.draw,ite_eq_left h,Option.isSome_some,ite_true]

theorem column_ok (dom : Slice U8) (edges : accepts (columnSeed dom) 0 ∧ accepts (columnSeed dom) 1023)
    (rest : ∀ j : Fin 1024, j ≠ 0 → j ≠ 1023 → accepts (columnSeed dom) j) :
    drawn dom := by
  intro j
  apply sample_ok
  change accepts (columnSeed dom) j
  by_cases hl : j = 0
  · exact hl.symm ▸ edges.1
  by_cases hr : j = 1023
  · exact hr.symm ▸ edges.2
  exact rest j hl hr

theorem edges (seed : Block) (a b : Bytes)
    (ha : Sha256.hashBytes (bytes seed.val ++ le32 0) = a)
    (hb : Sha256.hashBytes (bytes seed.val ++ le32 1023) = b)
    (la : (value (blockOfBytes a)).val < radix - radix % p^5)
    (lb : (value (blockOfBytes b)).val < radix - radix % p^5) :
    accepts seed 0 ∧ accepts seed 1023 := by
  constructor
  · change (value (blockOfBytes (Sha256.hashBytes (bytes seed.val ++ le32 0)))).val < _
    rw [ha]
    exact la
  · change (value (blockOfBytes (Sha256.hashBytes (bytes seed.val ++ le32 1023)))).val < _
    rw [hb]
    exact lb

theorem d_edges : accepts (columnSeed maskDDomain) 0 ∧ accepts (columnSeed maskDDomain) 1023 := by
  rw [columns.1]
  exact edges _ _ _ dStart_hash dEnd_hash (by decide +kernel) (by decide +kernel)

theorem h1_edges : accepts (columnSeed h1PadDom) 0 ∧ accepts (columnSeed h1PadDom) 1023 := by
  rw [columns.2.1]
  exact edges _ _ _ h1Start_hash h1End_hash (by decide +kernel) (by decide +kernel)

theorem h2_edges : accepts (columnSeed h2PadDom) 0 ∧ accepts (columnSeed h2PadDom) 1023 := by
  rw [columns.2.2]
  exact edges _ _ _ h2Start_hash h2End_hash (by decide +kernel) (by decide +kernel)

#print axioms one_block
#print axioms sequence
#print axioms noise_edges
#print axioms running
#print axioms sample_ok
#print axioms column_ok
#print axioms d_edges
#print axioms h1_edges
#print axioms h2_edges
end
end V2.Prover8
