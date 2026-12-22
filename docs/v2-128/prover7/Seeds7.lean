import Checkpoint7
import Contracts7
import MaskMaterialRefine

namespace V2.Prover7.Withdrawal
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def pub := encoded.choose
def payload := bytes (alloc.vec.Vec.deref pub).val
def digest0 := sha256Real payload
def secret (dom : Slice U8) :=
  sha256Real (bytes dom.val ++ bytes master.val ++ payload ++ [2])
def nonce := secret fixtureMaskNonceDom
def leaf := secret fixtureLeafSeedDom
def entropy := secret fixtureFieldEntropyDom
def contextBytes : Bytes := [1] ++ octets (value digest0) ++
  (octets (value nonce) ++ List.ofFn pinnedFingerprints)
def binding := sha256Real (bytes privateAttemptDom.val ++ payload ++ [2] ++ contextBytes)
def salt (tag : U8) := modelLeafSalt sha256Real binding digest0 nonce leaf tag 0#u32
def tree (tag : U8) := sha256Real (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++
  octets (value (salt 125#u8)) ++ contextBytes ++ [byte tag])
def alg := pureDigest32 sha256Real

theorem derive (v : alloc.vec.Vec U8) (h : stmt.encode_public_bytes = .ok (.Ok v)) :
    digest0 = sha256Real (bytes (alloc.vec.Vec.deref v).val) ∧
    nonce = sha256Real (bytes fixtureMaskNonceDom.val ++ bytes master.val ++ bytes (alloc.vec.Vec.deref v).val ++ [2]) ∧
    leaf = sha256Real (bytes fixtureLeafSeedDom.val ++ bytes master.val ++ bytes (alloc.vec.Vec.deref v).val ++ [2]) ∧
    entropy = sha256Real (bytes fixtureFieldEntropyDom.val ++ bytes master.val ++ bytes (alloc.vec.Vec.deref v).val ++ [2]) ∧
    binding = sha256Real (bytes privateAttemptDom.val ++ bytes (alloc.vec.Vec.deref v).val ++ [2] ++ contextBytes) := by
  have e : pub = v := by
    have he := encoded.choose_spec.1.symm.trans h
    simpa only [pub,Result.ok.injEq,core.result.Result.Ok.injEq] using he
  subst v
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem secret_eq (dom : Slice U8) :
    f5w24_prover.prove_f5w24_attempt.fixture_secret alg () (Array.to_slice master)
      (alloc.vec.Vec.deref pub) dom = .ok (secret dom) := by
  rw [fixture_secret_refines alg () sha256Real (pureDigest32_spec _), Array.val_to_slice]
  rfl

theorem context_eq :
    ∃ enc, (attemptContext digest0 nonce).encode = Result.ok enc ∧
      bytes enc.val = contextBytes ∧
      alg.digest () (Array.to_slice (Array.make 4#usize [privateAttemptDom, alloc.vec.Vec.deref pub,
        Array.to_slice (Array.make 1#usize [2#u8]), Array.to_slice enc])) = Result.ok binding := by
  obtain ⟨enc,_,he,hb⟩ := context_encode_refines digest0 nonce
  refine ⟨enc,he,hb,?_⟩
  rw [alg, (pureDigest32_spec sha256Real).1, key_four, Array.val_to_slice, Array.val_to_slice,
      Array.make_val, hb]
  rfl

theorem masks (nz : entropy ≠ zeroBlk) :
    ∃ seed, derive_state_only_mask_seed_from_entropy_ref alg () binding
      (attemptContext digest0 nonce) entropy = Result.ok (.Ok seed) ∧
      ∀ j, state_only_mask_expander_block alg () seed j =
        Result.ok (maskExpanderBlockSpec sha256Real seed j) := by
  obtain ⟨enc,he,_,_⟩ := context_eq
  exact ⟨_,derive_mask_seed_refines alg () _ (pureDigest32_spec _) binding _ enc he entropy nz,
    state_only_mask_expander_block_refines alg () _ (pureDigest32_spec _) _⟩

def drawn (dom : Slice U8) := ∀ j : Fin 1024,
  (colRowDraw sha256Real (sha256Real (bytes dom.val ++ bytes (salt 127#u8).val ++ contextBytes)) j).isSome = true

/-- The same material and draw conditions as the end theorem suffice for
its trace premise. No successful commitment is needed as an input. -/
theorem at_helpers (lib : Contracts pinned)
    (hn : nonce ≠ zeroBlk) (hl : leaf ≠ zeroBlk)
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (run : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext digest0 nonce) entropy
      { statement_digest := digest0, mask_nonce := nonce, consumed := false } =
      Result.ok (.Ok mat,pr))
    (ms : List M) (cnt : ℕ) (seq : rustRunningSeq sha256Real (salt 126#u8) 8246 0 = some (ms,cnt))
    (d : drawn maskDDomain) (h1 : drawn h1PadDom) (h2 : drawn h2PadDom)
    (lo hi : f5w24_prover.SharedLoPoints) :
    ∀ u, beforeHelpers alg stmt (trace recovered) lo hi () master = Result.ok (.Ok u) →
      TraceStateRefines u.noised.state (Payment.base (masked (clean recovered) ms)) := by
  obtain ⟨ep,ne⟩ := mask_material_success_sets_consumed alg () digest0 nonce binding entropy mat pr run
  exact checkpoint_state alg () _ (pureDigest32_spec sha256Real)
    lib.less_eq lib.contains_eq lib.fresh_eq lib.wrapper_eq lib.box_eq
    stmt pub encoded.choose_spec.1 recovered lo hi master hn ne hl mat
    ⟨pr,run,by rw [ep]⟩ ms cnt seq d h1 h2

#print axioms derive
#print axioms secret_eq
#print axioms context_eq
#print axioms masks
#print axioms at_helpers
end
end V2.Prover7.Withdrawal
