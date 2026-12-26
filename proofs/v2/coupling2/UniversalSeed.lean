import UniversalPayment
import UniversalMask

noncomputable section
namespace V2.Coupling.Universal
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ProverRefine5 Prover8.Term
open aspis_statement.pool_v1.f5w24_types aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open ZK3.Campaign.Seeded.Online ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable (H : MultiRho3.Hash) (p : ZK3.Hybrid.Lazy.Forest.Derivation.Public)
  (s : Digest) (i : Fin 8) (e : Fin orderF ≃ F)
local notation "O" => (block ∘ H)
local notation "alg" => (pureDigest32 O)
local notation "D" => (stmt H p)
local notation "N₀" => (word H p s i 1)
local notation "K₀" => (word H p s i 4)
local notation "E₀" => (word H p s i 2)
local notation "digest" => (H (List.ofFn p.bytes))

def legacySeed := block (MultiRho3.expandSeed H p digest s (i,0))

theorem entropy (ok : (MultiRho3.permSeed MultiRho3.traceOrder e p digest H s).ok i = true) : E₀ ≠ zeroBlk := by
  intro h
  have z : value zeroBlk = 0 := by decide +kernel
  simp only [MultiRho3.permSeed] at ok
  split at ok
  next yes =>
    apply yes.2.1
    rw [← roundtrip (MultiRho3.row H p digest s i 2)]
    exact (congrArg value h).trans z
  next => contradiction

theorem construct (lib : Prover11.Pinned11) (fp : p.fingerprints = pinnedFingerprints)
    (ok : (MultiRho3.permSeed MultiRho3.traceOrder e p digest H s).ok i = true) (reads : Mask.Samples alg (legacySeed H p s i)) :
    ∃ m, build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () K₀ (attemptContext D N₀) E₀ (Mask.reserved D N₀ false) =
        .ok (.Ok m,Mask.reserved D N₀ true) := by
  apply Mask.material alg D N₀ K₀ E₀ _ _ reads lib
  obtain ⟨enc,_,he,hb⟩ := context_encode_refines D N₀
  refine (derive_mask_seed_refines alg () O (pureDigest32_spec _) K₀ _ enc he E₀
    (entropy H p s i e ok)).trans ?_
  have dom : ProverRefine2.bytes MASK_SEED_DOMAIN.val = seedDomain 0 := by
    rw [mask_seed_domain_eq]; rfl
  simp only [key_four,Array.val_to_slice,hb,dom,← octets_value,word,stmt,roundtrip,
    legacySeed,MultiRho3.expandSeed,ZK3.Hybrid.Lazy.Forest.Derivation.values,
    MultiRho3.rowAt,Function.comp_apply,← fp]
  rfl

#print axioms entropy
#print axioms construct
end V2.Coupling.Universal
