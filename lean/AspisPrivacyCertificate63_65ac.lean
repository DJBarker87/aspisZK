import AspisPrivacyCertificate63_65ab

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The actual entropy branch index. Unavailable fills stop the scan, exactly
as in entropy; equality with an unused cell is never an origin witness. -/
def entropyFill65 (t : PrivateTape) (available : Fin 16 → Bool) :
    List (Fin 16) → Option (Fin 16)
  | [] => none
  | i :: tail => if !(available i) then none
      else if nonzero (t i).1 ∧ nonzero (t i).2 then some i
      else entropyFill65 t available tail

def secretFill65 (c : Coins) (available : Fin 16 → Bool) : Option (Fin 16) :=
  if nonzero c.1 then entropyFill65 c.2 available (List.finRange 16) else none

/-- The successful entropy result retains its exact fill index, not just
an existential coordinate with the same value. success_added is local. -/
theorem entropy_exact_fill65 (nonce : State) (t : PrivateTape)
    (available : Fin 16 → Bool) (sec : Secrets) :
    ∀ indices, entropy nonce t available indices = .ok sec →
      ∃ i, entropyFill65 t available indices = some i ∧
        sec.nonce = nonce ∧ sec.root = (t i).1 ∧ sec.saltSeed = (t i).2 := by
  intro indices
  induction indices with
  | nil => intro success_added; simp [entropy] at success_added
  | cons i tail ih =>
    intro success_added
    simp only [entropy] at success_added
    split at success_added
    · cases success_added
    · rename_i available_added
      split at success_added
      · rename_i usable_added
        have fields := Except.ok.inj success_added
        subst sec
        exact ⟨i, by simp only [entropyFill65, if_neg available_added, if_pos usable_added], rfl, rfl, rfl⟩
      · rename_i unusable_added
        obtain ⟨j,fill,hn,hr,hs⟩ := ih success_added
        exact ⟨j, by simpa only [entropyFill65, if_neg available_added, if_neg unusable_added] using fill, hn,hr,hs⟩

theorem getSecrets_exact_fill65 (c : Coins) (available : Fin 16 → Bool) (sec : Secrets)
    (success_added : getSecrets c available = .ok sec) :
    ∃ i, secretFill65 c available = some i ∧
      sec.nonce = c.1 ∧ sec.root = (c.2 i).1 ∧ sec.saltSeed = (c.2 i).2 := by
  unfold getSecrets at success_added
  split at success_added
  · rename_i nonce_added
    obtain ⟨i,fill,hn,hr,hs⟩ := entropy_exact_fill65 c.1 c.2 available sec _ success_added
    exact ⟨i, by simpa only [secretFill65,if_pos nonce_added] using fill,hn,hr,hs⟩
  · cases success_added

#print axioms entropy_exact_fill65
#print axioms getSecrets_exact_fill65
end PTOP.AspisPrivacyCertificate62
