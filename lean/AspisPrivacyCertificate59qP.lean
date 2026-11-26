import AspisPrivacyCertificate59pP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59q.lean (sha256 3a5facb814ce8dab): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59qP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate39P PTOP.ComposeFactor38P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048

def RunReadback59 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (rho : Occurrence33 → State)
    (G : Glob38 s store sigma rho) : Prop :=
  ∀ o, runObs59 s store sigma rho G = some o → ∀ e ∈ o.2,
    ∃ ev ∈ G.g.evs, (ev.ra.2, ev.val) = e

/-- ADDED premise `readback`: every observation pair is an actual labelled run event. -/
theorem decoder_event_of_readback59 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (rho : Occurrence33 → State)
    (G : Glob38 s store sigma rho) (readback : RunReadback59 s store sigma rho G)
    (o : ExtObs59) (ho : runObs59 s store sigma rho G = some o)
    (shared : Bytes → Prop) (a : Bytes) (b : State)
    (hd : detOfLog39 shared o.2 a = some b) :
    ¬ shared a ∧ ∃ ev ∈ G.g.evs, ev.ra.2 = a ∧ ev.val = b := by
  obtain ⟨hn, hm⟩ := detOfLog_some39 hd
  obtain ⟨ev, he, heq⟩ := readback o ho (a,b) hm
  exact ⟨hn, ev, he, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

#print axioms decoder_event_of_readback59

end PTOP.AspisPrivacyCertificate59qP
