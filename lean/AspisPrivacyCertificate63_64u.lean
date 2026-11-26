import AspisPrivacyCertificate63_64s9

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Pure entropy core: preserving every previously usable root/salt pair
preserves success and its nonce, though an earlier usable fill may be chosen.
ADDED usable_added and success_added are exact local input relations. -/
theorem entropy_preserve_usable64 (nonce : State) (old new : PrivateTape)
    (available : Fin 16 → Bool) (sec : Secrets)
    (usable_added : ∀ i, nonzero (old i).1 ∧ nonzero (old i).2 →
      nonzero (new i).1 ∧ nonzero (new i).2) :
    ∀ is, entropy nonce old available is = .ok sec →
      ∃ sec', entropy nonce new available is = .ok sec' ∧ sec'.nonce = nonce := by
  intro is
  induction is with
  | nil => intro success_added; simp only [entropy] at success_added; cases success_added
  | cons i is ih =>
    intro success_added
    cases hav : available i with
    | false => simp only [entropy,hav,Bool.not_false,ite_true] at success_added; cases success_added
    | true =>
      by_cases good : nonzero (new i).1 ∧ nonzero (new i).2
      · exact ⟨⟨nonce,(new i).1,(new i).2⟩,by simp only [entropy,hav,Bool.not_true,Bool.false_eq_true,ite_false,if_pos good],rfl⟩
      · have bad : ¬(nonzero (old i).1 ∧ nonzero (old i).2) := fun h => good (usable_added i h)
        have tail : entropy nonce old available is = .ok sec := by
          simpa only [entropy,hav,Bool.not_true,Bool.false_eq_true,ite_false,if_neg bad] using success_added
        obtain ⟨sec',hs,hn⟩ := ih tail
        exact ⟨sec',by simpa only [entropy,hav,Bool.not_true,Bool.false_eq_true,ite_false,if_neg good] using hs,hn⟩

/-- Complete getSecrets form of the pure core, including the native nonce
nonzero check. ADDED nonce_added and usable_added describe input changes. -/
theorem getSecrets_preserve_usable64 (old new : Coins) (available : Fin 16 → Bool) (sec : Secrets)
    (success_added : getSecrets old available = .ok sec)
    (nonce_added : new.1 = old.1)
    (usable_added : ∀ i, nonzero (old.2 i).1 ∧ nonzero (old.2 i).2 →
      nonzero (new.2 i).1 ∧ nonzero (new.2 i).2) :
    ∃ sec', getSecrets new available = .ok sec' ∧ sec'.nonce = sec.nonce := by
  have fields := get_secrets_fields50 old available sec success_added
  unfold getSecrets at success_added ⊢
  split at success_added
  · rename_i nonzero_added
    rw [nonce_added,if_pos nonzero_added]
    obtain ⟨sec',hs,hn⟩ := entropy_preserve_usable64 old.1 old.2 new.2 available sec usable_added _ success_added
    exact ⟨sec',hs,hn.trans fields.1.symm⟩
  · cases success_added

#print axioms entropy_preserve_usable64
#print axioms getSecrets_preserve_usable64
end PTOP.AspisPrivacyCertificate62
