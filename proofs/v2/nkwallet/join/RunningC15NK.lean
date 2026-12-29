import nkwallet.join.ParametricNK

namespace V2.Coupling.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 AspisV2Prover.f5w24_prover AspisV2ProverPin8.f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ProverRefine2 ProverRefine2.NK
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable (H : MultiRho3.Hash)
def host (parts : Slice (Slice U8)) := Result.ok (block (H (keyBytes parts)))
def fast (input : Slice U8) := Result.ok (block (H (ProverRefine2.bytes input.val)))

variable (p : PairForestTerminalStatement24) (tr : Trace24)
  (s : Digest) (lo hi : SharedLoPoints)

def driver := OpenHashPin8.AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed
  (host H) (fast H) p tr .S2 (block s)

theorem specialise (hh : HostOracle (block ∘ H)) (hf : FastOracle (block ∘ H)) :
    driver H p tr s = prove_f5w24_with_master_seed p tr .S2 (block s) := by
  have a : host H = aspis_prover.host_hashv := (funext hh).symm
  have b : fast H = speed_kernels.sha256_fast.sha256 := (funext hf).symm
  rw [driver,a,b]
  rfl

theorem seed (i : Fin 8) :
    OpenHashPin8.V2.Retry5.NK.seedAt (host H) (fast H) (block s) (idx i) =
      .ok (block (MultiRho3.attemptSeed H s i)) := by
  rw [← shared_seed]
  have zero : idx i = 0#u8 ↔ i.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.val_eq_imp _ _ eq⟩
  unfold OpenHashPin8.V2.Retry5.NK.seedAt attemptSeed
  by_cases hi : i.val = 0
  · rw [ite_eq_left (zero.mpr hi),ite_eq_left hi]
  rw [ite_eq_right (mt zero.mp hi), ite_eq_right hi]
  simp only [bind_lift]
  unfold OpenHashPin8.AspisV2ProverPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest host
  rw [key_three, octets_value, ← retryDomain_eq]
  simp only [Array.val_to_slice, Array.make_val]
  rfl

def trial (i : Fin 8) : Retry5.NK.Trial :=
  OpenHashPin8.AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt (host H) (fast H)
    (pureDigest32 (block ∘ H)) p tr lo hi () (block (MultiRho3.attemptSeed H s i))

theorem row (i : Fin 8) :
    OpenHashPin8.V2.Retry5.NK.schedule (host H) (fast H) p tr (block s) lo hi 0#u8 8 rfl i =
      (idx i,trial H p tr s lo hi i) := by
  have eq : UScalar.ofNatCore (ty := .U8) ((0#u8).val + i.val)
      (by change 0 + i.val < 256; omega) = idx i :=
    UScalar.val_eq_imp _ _ (Nat.zero_add _)
  unfold OpenHashPin8.V2.Retry5.NK.schedule
  dsimp only
  rw [eq, OpenHashPin8.V2.Retry5.NK.attempt, seed, bind_ok]
  rfl

theorem running
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    PMF.pure (driver H p tr s) =
      ZK3.Hybrid.Lazy.stop Retry5.NK.classify Retry5.NK.finish 8
        (fun i => (idx i, trial H p tr s lo hi i)) [] := by
  rw [driver, OpenHashPin8.V2.Retry5.NK.driver_stop _ _ _ _ _ _ _ hl hh, funext (row H p tr s lo hi)]

#print axioms specialise
#print axioms seed
#print axioms running
end
end V2.Coupling.NK
