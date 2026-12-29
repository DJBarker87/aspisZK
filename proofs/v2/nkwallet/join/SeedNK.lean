import nkwallet.join.DriverNK
import nkwallet.join.RetryScheduleNK
import Model12

noncomputable section
namespace V2.Coupling.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8
open Sound.RO Sound.RO.Exchange ProverRefine2 ProverRefine2.NK
open ZK3.Hybrid.Lazy.Forest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def block (s : Digest) := blockOfBytes (octets s)

theorem roundtrip (s : Digest) : value (block s) = s := by
  rw [value, block, bytes_blockOfBytes _ (by simp [octets])]
  simpa only [List.nil_append, List.append_nil, List.length_nil] using
    ZK3.Hybrid.Lazy.Forest.recover [] [] s

def idx (i : Fin 8) : U8 :=
  UScalar.ofNatCore i.val (by change i.val < 256; omega)

def retryKey (s : Digest) (i : Fin 8) : Bytes :=
  Derivation.retry ++ octets s ++ [i.val.toUInt8]

theorem translated_seed {O : Bytes → Block} (h : HostOracle O)
    (m : Block) (i : Fin 8) :
    Retry5.NK.seedAt m (idx i) = .ok (attemptSeed O m i) := by
  have zero : idx i = 0#u8 ↔ i.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.val_eq_imp _ _ eq⟩
  unfold Retry5.NK.seedAt attemptSeed
  by_cases hi : i.val = 0
  · rw [ite_eq_left (zero.mpr hi),ite_eq_left hi]
  rw [ite_eq_right (mt zero.mp hi), ite_eq_right hi]
  simp only [bind_lift]
  unfold f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest
  rw [h, key_three, octets_value, ← retryDomain_eq]
  simp only [Array.val_to_slice, Array.make_val]
  rfl

theorem shared_seed (H : MultiRho3.Hash) (s : Digest) (i : Fin 8) :
    attemptSeed (block ∘ H) (block s) i = block (MultiRho3.attemptSeed H s i) := by
  unfold attemptSeed MultiRho3.attemptSeed
  rw [roundtrip]
  by_cases hi : i = 0
  · subst i; rfl
  rw [ite_eq_right (show i.val ≠ 0 from fun e => hi (Fin.ext e)), ite_eq_right hi]
  rfl

#print axioms roundtrip
#print axioms translated_seed
#print axioms shared_seed
end V2.Coupling.NK
