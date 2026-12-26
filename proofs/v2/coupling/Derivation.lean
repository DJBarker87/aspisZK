import Setup
import AttemptRefine5

noncomputable section
namespace V2.Coupling
open Aeneas Aeneas.Std AspisV2Prover
open Sound.RO Sound.RO.Exchange ProverRefine2 ProverRefine3
open ZK3.Hybrid.Lazy.Forest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (H : MultiRho3.Hash) (p : Derivation.Public) (s : Digest) (i : Fin 8)

def stmt := block (H (List.ofFn p.bytes))
def word (j : Fin 10) := block (MultiRho3.row H p (H (List.ofFn p.bytes)) s i j)
def contextBytes :=
  [1] ++ octets (value (stmt H p)) ++
    (octets (value (word H p s i 1)) ++ List.ofFn pinnedFingerprints)
def salt (tag : U8) :=
  modelLeafSalt (block ∘ H) (word H p s i 4) (stmt H p) (word H p s i 1)
    (word H p s i 3) tag 0#u32

private theorem tagNonce : ProverRefine2.bytes fixtureMaskNonceDom.val = Derivation.nonce := by
  unfold Derivation.nonce Derivation.text; decide
private theorem tagLeaf : ProverRefine2.bytes fixtureLeafSeedDom.val = Derivation.secret := by
  unfold Derivation.secret Derivation.text; decide
private theorem tagField : ProverRefine2.bytes fixtureFieldEntropyDom.val = Derivation.entropy := by
  unfold Derivation.entropy Derivation.text; decide
private theorem tagPre : ProverRefine2.bytes privateAttemptDom.val = Derivation.pre := by
  unfold Derivation.pre Derivation.text; decide

local notation "B" => ProverRefine2.bytes


theorem derived (v : Bytes) (hv : v = List.ofFn p.bytes) :
    stmt H p = block (H v) ∧
    word H p s i 1 = block (H (B fixtureMaskNonceDom.val ++ B (block (MultiRho3.attemptSeed H s i)).val ++ v ++ [2])) ∧
    word H p s i 3 = block (H (B fixtureLeafSeedDom.val ++ B (block (MultiRho3.attemptSeed H s i)).val ++ v ++ [2])) ∧
    word H p s i 2 = block (H (B fixtureFieldEntropyDom.val ++ B (block (MultiRho3.attemptSeed H s i)).val ++ v ++ [2])) := by
  rw [hv,tagNonce,tagLeaf,tagField,← octets_value,roundtrip]
  simp only [List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem binding (fp : p.fingerprints = pinnedFingerprints) (v : Bytes) (hv : v = List.ofFn p.bytes) :
    word H p s i 4 = block (H (B privateAttemptDom.val ++ v ++ [2] ++ contextBytes H p s i)) := by
  rw [hv,tagPre,contextBytes,← fp]
  simp only [stmt,word,roundtrip]
  rfl

theorem nonzero (e : Fin orderF ≃ Sound.F)
    (ok : (MultiRho3.permSeed MultiRho3.traceOrder e p (H (List.ofFn p.bytes)) H s).ok i = true) :
    word H p s i 1 ≠ zeroBlk ∧ word H p s i 3 ≠ zeroBlk := by
  have nz (j : Fin 10) (h : MultiRho3.row H p (H (List.ofFn p.bytes)) s i j ≠ 0) :
      word H p s i j ≠ zeroBlk := by
    intro eq
    have z : value zeroBlk = 0 := by decide +kernel
    apply h
    rw [← roundtrip (MultiRho3.row H p (H (List.ofFn p.bytes)) s i j)]
    exact (congrArg value eq).trans z
  simp only [MultiRho3.permSeed] at ok
  split at ok
  next yes => exact ⟨nz 1 yes.1, nz 3 yes.2.2.1⟩
  next => contradiction

theorem rootSalt (fp : p.fingerprints = pinnedFingerprints) :
    salt H p s i 125#u8 = word H p s i 6 := by
  unfold salt modelLeafSalt
  simp only [Function.comp_apply,stmt,word,roundtrip,← fp,List.append_assoc]
  rfl

theorem treeSalts (fp : p.fingerprints = pinnedFingerprints) :
    let key := fun tag => block (H (leafDomain ++ octets (value (salt H p s i 125#u8)) ++
      contextBytes H p s i ++ [tag]))
    word H p s i 7 = key (byte aspis_core.r0.merkle.C1_TAG) ∧
    word H p s i 8 = key (byte aspis_core.r0.merkle.C2_TAG) ∧
    word H p s i 9 = key (byte 114#u8) := by
  simp only [rootSalt H p s i fp,contextBytes,word,stmt,roundtrip,← fp]
  unfold aspis_core.r0.merkle.C1_TAG aspis_core.r0.merkle.C2_TAG
  refine ⟨?_,?_,?_⟩ <;> rfl

#print axioms derived
#print axioms binding
#print axioms nonzero
#print axioms rootSalt
#print axioms treeSalts
end V2.Coupling
