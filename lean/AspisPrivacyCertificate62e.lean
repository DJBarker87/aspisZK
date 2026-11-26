import AspisPrivacyCertificate62c
import AspisPrivacyCertificate62d

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate51P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PTOP.ComposeFactor38P PTOP.ComposeReadback50P PTOP.ComposeWidths35P PTOP.ComposeArithmetic27P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The old observation formed from exactly the X publication and its opening data. -/
def certificateObs62 (H : Hash) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc : Reader40) : Obs51 :=
  obs51 H ⟨p,transcriptAnswersX tc⟩ x variant pv nonce (pubPaths62 p)

/-- ADDED named premise `faithful_added` identifies candidate answers with H.
No permutation or duplicate convention is assumed. -/
theorem decoder_eq51_of_answers62 (H : Hash) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc : Reader40)
    (tr : Block33 → Nat → State) (S : Bytes → Prop)
    (faithful_added : ∀ e ∈ replayLogX x p variant pv nonce tc tr, H e.1 = e.2) :
    detOfLog39 S (replayLogX x p variant pv nonce tc tr) =
      det51 x S (some (certificateObs62 H x p variant pv nonce tc)) := by
  have hf := forest_replay62 x H tr p (fun e he => faithful_added e (by
    simp only [replayLogX,List.mem_append]; tauto))
  have hh := head_replay62 x H variant pv nonce tr (fun e he => faithful_added e (by
    simp only [replayLogX,List.mem_append]; tauto))
  change detOfLog39 S (replayLogX x p variant pv nonce tc tr) =
    detOfLog39 S (wholeReads48 x (toObs48 (certificateObs62 H x p variant pv nonce tc)))
  have members : ∀ e, e ∈ replayLogX x p variant pv nonce tc tr ↔
      e ∈ wholeReads48 x (toObs48 (certificateObs62 H x p variant pv nonce tc)) := by
    intro e
    simp only [wholeReads48,toObs48,certificateObs62,obs51,replayLog51,hf,hh,
      replayLogX,transcriptLogX,List.mem_append]
    tauto
  have consistent : ∀ e ∈ replayLogX x p variant pv nonce tc tr,
      ∀ f ∈ replayLogX x p variant pv nonce tc tr, e.1 = f.1 → e.2 = f.2 := by
    intro e he f hmem ha
    have h1 := faithful_added e he
    have h2 := faithful_added f hmem
    rw [ha] at h1
    exact h1.symm.trans h2
  exact detOfLog_ext62 S _ _ consistent
    (fun e he f hmem ha => consistent e ((members e).mpr he) f ((members f).mpr hmem) ha) members

section Run
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State}
  (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
  (k : Nat) (st : Store)
  (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
  (pub : Publication)
  (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
    (attemptData7 (backbone21 s).data k st) pub)
include reached q

/-- The X decoder and det51 give the same partial map on every published
collision-free run. No added premise. -/
theorem decoder_eq51_run62 (S : Bytes → Prop) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let tc := tcReader40 (guarded33 s store) (t ⟨k % 8,Nat.mod_lt _ (by omega)⟩).1
    let tr := trAt50 s store (t ⟨k % 8,Nat.mod_lt _ (by omega)⟩).2.2
    detOfLog39 S (replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes)
      (s.data k).coins.1 tc tr) =
      det51 s.publicInput S (some (certificateObs62 H s.publicInput pub s.variant
        (H s.publicInput.pubBytes) (s.data k).coins.1 tc)) := by
  intro H tc tr
  exact decoder_eq51_of_answers62 H s.publicInput pub s.variant (H s.publicInput.pubBytes)
    (s.data k).coins.1 tc tr S (replay_answers62 t G k st reached pub q)
end Run

#print axioms decoder_eq51_of_answers62
#print axioms decoder_eq51_run62
end PTOP.AspisPrivacyCertificate62
