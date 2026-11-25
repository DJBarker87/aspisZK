import ComposeReplayXvs
import AspisPrivacyCertificate62p2

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeFactor39P PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeReadback50P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 role_split33

/-- The pure trace-selected output is exactly the replay-carrying model on
one collision-free role run, including all non-publication outcomes. -/
theorem role_extended_output62 {C D Pi : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} (publish0 : Publication → Pi)
    (t : Fin CallLawPivot.K → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)) :
    emit62 s publish0 (G.g.evs.map (fun e => (e.ra,e.val)),G.g.out) =
      modelOutput31 (call31 (attemptFX s store sigma publish0 (dig38 s store sigma) ()) retry31 CallLawPivot.K 0 t) := by
  rw [extended_call_attach62,base_call_run62 t G]
  cases branch : G.g.out.outcome with
  | published k pub =>
    obtain ⟨st,reached,⟨q⟩⟩ := glob_published_stage62 G k pub branch
    have hk : k < 8 := by
      have range := reached_range50 _ s 8 0 store k st reached
      omega
    have hkK : k < CallLawPivot.K := hk
    have selected := selectReads_run62 t G k st reached pub q
    have modIndex : (⟨k%8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨k,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [modIndex] at selected
    have anchor := sourceHash_anchorX s store (cut38 store) (replay38 s store G.g) sigma
    rw [anchor] at selected
    simp only [emit62,sourceOutput31,branch,dif_pos hkK,attachObservation62,id_eq,attachAttemptX]
    rw [selected]
    rfl
  | terminal tag => simp only [emit62,sourceOutput31,branch,attachObservation62]
  | exhausted => simp only [emit62,sourceOutput31,branch,attachObservation62]
  | invalidPublic => simp only [emit62,sourceOutput31,branch,attachObservation62]
  | invalidVariant => simp only [emit62,sourceOutput31,branch,attachObservation62]

#print axioms role_extended_output62
end PTOP.AspisPrivacyCertificate62
