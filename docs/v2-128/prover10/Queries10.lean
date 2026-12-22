import Locality10
import Recording9

namespace V2.Prover10
open V2.Prover9 V2.ProverRefine2 V2.Sound.RO.Exchange
noncomputable section

/-- Exactly the domain of the five streams and the fixed seed queries. -/
inductive Initial : Bytes → Prop
  | stmt : Initial publicKey
  | nonce : Initial maskNonceKey
  | bind : Initial bindKey
  | entropy : Initial fieldEntropyKey
  | leaf : Initial leafSeedKey
  | mask : Initial maskSeedKey
  | source : Initial sourceSeedKey
  | salt : Initial saltBindKey
  | noiseSeed : Initial noiseSeedKey
  | helper : Initial helperSeedKey
  | seedD : Initial dSeedKey
  | seedH1 : Initial h1SeedKey
  | seedH2 : Initial h2SeedKey
  | seedT : Initial treeSeedKey
  | tree1 : Initial tree1Key
  | tree2 : Initial tree2Key
  | tree3 : Initial tree3Key
  | legacy (j : ℕ) (h : j < 2669) : Initial (legacyPre ++ le64 j)
  | noise (j : ℕ) (h : j < 8246) : Initial (noisePre ++ le64 j)
  | d (j : ℕ) (h : j < 1024) : Initial (dPre ++ le32 j)
  | h1 (j : ℕ) (h : j < 1024) : Initial (h1Pre ++ le32 j)
  | h2 (j : ℕ) (h : j < 1024) : Initial (h2Pre ++ le32 j)

def Agrees (q : Bytes → Prop) (O P : Oracle) : Prop := ∀ k, q k → O k = P k

theorem initial_iff {O P : Oracle} (a : Answers O) :
    Answers P ↔ Agrees Initial O P := by
  constructor
  · intro b k h
    cases h
    · exact a.public_eq.trans b.public_eq.symm
    · exact a.maskNonce_eq.trans b.maskNonce_eq.symm
    · exact a.bind_eq.trans b.bind_eq.symm
    · exact a.fieldEntropy_eq.trans b.fieldEntropy_eq.symm
    · exact a.leafSeed_eq.trans b.leafSeed_eq.symm
    · exact a.maskSeed_eq.trans b.maskSeed_eq.symm
    · exact a.sourceSeed_eq.trans b.sourceSeed_eq.symm
    · exact a.saltBind_eq.trans b.saltBind_eq.symm
    · exact a.noiseSeed_eq.trans b.noiseSeed_eq.symm
    · exact a.helperSeed_eq.trans b.helperSeed_eq.symm
    · exact a.dSeed_eq.trans b.dSeed_eq.symm
    · exact a.h1Seed_eq.trans b.h1Seed_eq.symm
    · exact a.h2Seed_eq.trans b.h2Seed_eq.symm
    · exact a.treeSeed_eq.trans b.treeSeed_eq.symm
    · exact a.tree1_eq.trans b.tree1_eq.symm
    · exact a.tree2_eq.trans b.tree2_eq.symm
    · exact a.tree3_eq.trans b.tree3_eq.symm
    · exact (a.legacy_eq _ ‹_›).trans (b.legacy_eq _ ‹_›).symm
    · exact (a.noise_eq _ ‹_›).trans (b.noise_eq _ ‹_›).symm
    · exact (a.d_eq _ ‹_›).trans (b.d_eq _ ‹_›).symm
    · exact (a.h1_eq _ ‹_›).trans (b.h1_eq _ ‹_›).symm
    · exact (a.h2_eq _ ‹_›).trans (b.h2_eq _ ‹_›).symm
  · intro h
    exact ⟨(h _ .stmt).symm.trans a.public_eq,(h _ .nonce).symm.trans a.maskNonce_eq,
      (h _ .bind).symm.trans a.bind_eq,(h _ .entropy).symm.trans a.fieldEntropy_eq,
      (h _ .leaf).symm.trans a.leafSeed_eq,(h _ .mask).symm.trans a.maskSeed_eq,
      (h _ .source).symm.trans a.sourceSeed_eq,(h _ .salt).symm.trans a.saltBind_eq,
      (h _ .noiseSeed).symm.trans a.noiseSeed_eq,(h _ .helper).symm.trans a.helperSeed_eq,
      (h _ .seedD).symm.trans a.dSeed_eq,(h _ .seedH1).symm.trans a.h1Seed_eq,
      (h _ .seedH2).symm.trans a.h2Seed_eq,(h _ .seedT).symm.trans a.treeSeed_eq,
      (h _ .tree1).symm.trans a.tree1_eq,(h _ .tree2).symm.trans a.tree2_eq,
      (h _ .tree3).symm.trans a.tree3_eq,
      fun j b => (h _ (.legacy j b)).symm.trans (a.legacy_eq j b),
      fun j b => (h _ (.noise j b)).symm.trans (a.noise_eq j b),
      fun j b => (h _ (.d j b)).symm.trans (a.d_eq j b),
      fun j b => (h _ (.h1 j b)).symm.trans (a.h1_eq j b),
      fun j b => (h _ (.h2 j b)).symm.trans (a.h2_eq j b)⟩

#print axioms initial_iff
end
end V2.Prover10
