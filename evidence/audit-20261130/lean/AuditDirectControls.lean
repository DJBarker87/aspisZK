import AuditControls
noncomputable section
open Classical
namespace PrivacyAudit
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false

-- A zero-mask prover, distinct from the coin-law control: XOR masking with
-- the constant zero bit publishes the witness unchanged in this very game.
def zeroMask (_ : Unit) : Bool := false

def constantMaskFamily (secret : Bool) (coin : Unit) : Tree Unit Bool Bool 0 :=
  .done (xor secret (zeroMask coin))

theorem constant_mask_prover_rejected (pub : (↥(∅ : Finset Unit) → Bool) → Bool → ℚ) :
    ¬ T1 (∅ : Finset Unit) constantMaskFamily (fun _ => True) pub := by
  have same : constantMaskFamily = clearFamily := by
    funext secret coin
    cases secret <;> rfl
  rw [same]
  exact clear_rejected_by_T1 pub

-- The leaking callback is actually in the exact headline's native output,
-- not merely an unused parameter in its type.
def publishedBit : Observation31 (Bool × List (Bytes × State)) → Option Bool
  | .inr (some (_,p)) => some p.1
  | _ => none

theorem native_publication_leaks {C D : Type} (s : PVSim.Causal.CallInputs21 C D)
    (H : AspisV8R19.MemoizedProgramLaw.Hash) (trace : Trace62)
    (store : PVSim.Prelude.Store) (k : Nat) (p : PVSim.Causal.Publication)
    (hk : k < PTOP.CallLawPivot.K) (secret : Bool) :
    publishedBit (nativeEmitX62 s (leakPublish secret) H
      (trace, ⟨store, .published k p, []⟩)) = some secret := by
  simp only [nativeEmitX62, hk, dif_pos, publishedBit, leakPublish]

#print axioms constant_mask_prover_rejected
#print axioms native_publication_leaks
end PrivacyAudit
