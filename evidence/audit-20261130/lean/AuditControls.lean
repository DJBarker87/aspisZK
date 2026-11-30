import AuditSimulator
import PrivacyGame5

noncomputable section
open Classical
open scoped BigOperators
namespace PrivacyAudit
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 400000

-- (a) The actual headline accepts a serializer closing over a secret bit.
def leakPublish (secret : Bool) (_ : PVSim.Causal.Publication) : Bool := secret

theorem leakPublish_reveals (secret : Bool) (p : PVSim.Causal.Publication) :
    leakPublish secret p = secret := rfl

theorem no_public_only_serializer :
    ¬ ∃ f : PVSim.Causal.Publication → Bool, ∀ secret p, f p = leakPublish secret p := by
  rintro ⟨f,h⟩
  let p : PVSim.Causal.Publication := ⟨(0,0,0),[],[],[]⟩
  have a := h false p
  have b := h true p
  simp only [leakPublish] at a b
  exact Bool.false_ne_true (a.symm.trans b)

-- Same real payment, same twenty discharged premises, leaked bit on both sides.
-- The statement is deliberately inferred from the *published headline*, not a replacement game.
def headline_accepts_leak (secret : Bool) :=
  @PTOP.Satisfier.Payment.audit_payment_any_publication Bool inferInstance (leakPublish secret)

-- Also test the lower-level uniform public-kernel requirement with a single
-- fixed family. That requirement correctly rejects a plaintext secret.
def clearFamily (secret : Bool) (_ : Unit) : Tree Unit Bool Bool 0 := .done secret

theorem clear_rejected_by_T1 (pub : (↥(∅ : Finset Unit) → Bool) → Bool → ℚ) :
    ¬ T1 (∅ : Finset Unit) clearFamily (fun _ => True) pub := by
  intro h
  let sigma : ↥(∅ : Finset Unit) → Bool := fun _ => false
  have a := h false trivial sigma false
  have b := h true trivial sigma false
  simp [SameLaw, clearFamily, fresh, mass_uniform_average, average_const] at a b
  linarith

-- (b) A constant private-coin law, hence constant mask seed coordinates.
def constantPC : PC50 := fun _ => 0
def constantMu (pc : PC50) : ℚ := if pc = constantPC then 1 else 0

theorem constant_masks_rejected (nu : CoinCoord50 → State → ℚ) :
    ¬ KeysProduct55 (Equiv.refl PC50) PTOP.AspisPrivacyCertificate62.nonceKey63
      constantMu 190 nu := by
  intro h
  have hb := (keysEntropy_of_product55 _ _ _ _ _ h).coinUniform
    (0, CoinField50.root 0) (by simp [PTOP.AspisPrivacyCertificate62.nonceKey63]) 0
  have hm : mass constantMu (fun pc => (Equiv.refl PC50 pc) (0, CoinField50.root 0) = 0) = 1 := by
    unfold mass
    rw [Finset.sum_eq_single constantPC]
    · simp [constantMu, constantPC]
    · intro b _ hb
      simp [constantMu, hb]
    · intro hn
      simp only [Finset.mem_univ, not_true_eq_false] at hn
  rw [hm, AspisV8R19.UniformStateFirstHit.state_card] at hb
  norm_num at hb

-- (c) No payload leak: the first attempt refuses iff the witness bit is true.
def retryAttempt (secret : Bool) (k : Nat) (_ : Unit) : Outcome31 Unit :=
  if secret = true ∧ k = 0 then .inr none else .inr (some ())

def retryRun (secret : Bool) : PTOP.CallLawPivot.Publication (Outcome31 Unit) 8 :=
  call31 (retryAttempt secret) retry31 8 0 (fun _ => ())

theorem retryRun_false : retryRun false = some (0, .inr (some ())) := by
  simp [retryRun, retryAttempt, call31, retry31]

theorem retryRun_true : retryRun true = some (1, .inr (some ())) := by
  simp [retryRun, retryAttempt, call31, retry31]

-- The normal observation keeps the success index, so this is a real leak in
-- the exact published observation type, even though the payload is Unit.
def retryObservation (secret : Bool) : Observation31 Unit := modelOutput31 (retryRun secret)

theorem retries_visible : retryObservation false ≠ retryObservation true := by
  simp only [retryObservation, retryRun_false, retryRun_true, modelOutput31]
  decide

-- Embed the observed bit in the same oracle-query Tree used by the theorem.
def retryFamily (secret : Bool) (_ : Unit) : Tree Unit Bool Bool 0 :=
  .done (decide (retryObservation secret = retryObservation true))

theorem retry_rejected_by_T1 (pub : (↥(∅ : Finset Unit) → Bool) → Bool → ℚ) :
    ¬ T1 (∅ : Finset Unit) retryFamily (fun _ => True) pub := by
  intro h
  let sigma : ↥(∅ : Finset Unit) → Bool := fun _ => false
  have a := h false trivial sigma false
  have b := h true trivial sigma false
  simp [SameLaw, retryFamily, retries_visible, fresh, mass_uniform_average, average_const] at a b
  linarith

#print axioms leakPublish_reveals
#print axioms no_public_only_serializer
#print axioms headline_accepts_leak
#print axioms clear_rejected_by_T1
#print axioms constant_masks_rejected
#print axioms retryRun_false
#print axioms retryRun_true
#print axioms retries_visible
#print axioms retry_rejected_by_T1
end PrivacyAudit
