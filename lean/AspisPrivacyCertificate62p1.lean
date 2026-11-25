import AspisPrivacyCertificate62p0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeReadback50P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Attach fields to an observable successful index without changing terminals. -/
def attachObservation62 {X A B : Type} (attach : Nat → X → A → B)
    (t : Fin CallLawPivot.K → X) : Observation31 A → Observation31 B
  | .inl tag => .inl tag
  | .inr none => .inr none
  | .inr (some (i,p)) => .inr (some (i,attach i.val (t i) p))

/-- No added premise. -/
theorem observation_map_at62 {X A B : Type} (attach : Nat → X → A → B)
    (t : Fin CallLawPivot.K → X) (o : CallLawPivot.Publication (Outcome31 A) CallLawPivot.K) :
    modelOutput31 (mapCallAt62 attach 0 t o) = attachObservation62 attach t (modelOutput31 o) := by
  cases o with
  | none => rfl
  | some z =>
    rcases z with ⟨i,o⟩
    cases o with
    | inl tag => rfl
    | inr o => cases o <;> simp only [modelOutput31,mapCallAt62,Option.map_some,mapOutcomeX,attachObservation62,Nat.zero_add]

/-- The replay model is an attachment to the original publication-valued
model using the selected attempt's own index, coins and slice. -/
theorem extended_call_attach62 {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (publish0 : Publication → Pi) (pv : State)
    (t : Fin CallLawPivot.K → Slice38 s store) :
    modelOutput31 (call31 (attemptFX s store sigma publish0 pv ()) retry31 CallLawPivot.K 0 t) =
      attachObservation62 (fun k x p => attachAttemptX s store publish0 pv k x p) t
        (modelOutput31 (call31 (attemptF38 s store sigma id ()) retry31 CallLawPivot.K 0 t)) := by
  have attempt : (attemptFX s store sigma publish0 pv ()) =
      (fun k x => mapOutcomeX (attachAttemptX s store publish0 pv k x) (attemptF38 s store sigma id () k x)) := by
    funext k x
    unfold attemptFX attemptF38
    exact (att_mapX (attachAttemptX s store publish0 pv k x) id _).symm
  rw [attempt,call_map_at62,observation_map_at62]

/-- The base law's role-run observation identifies the selected source
publication before attaching the replay. No added premise. -/
theorem base_call_run62 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} (t : Fin CallLawPivot.K → Slice38 s store)
    (G : Glob38 s store sigma (rhoT38 s store t)) :
    modelOutput31 (call31 (attemptF38 s store sigma id ()) retry31 CallLawPivot.K 0 t) =
      sourceOutput31 id G.g.out := by
  have independent := independent_reader38 G id
  have indices := call31_eq38 retry31 (iaModel38 id s store sigma (rhoT38 s store t))
    (attemptF38 s store sigma id ()) CallLawPivot.K 0 t (fun j => by
      simpa only [Nat.zero_add] using ia_slice38 s store sigma id t j)
  rw [indices] at independent
  exact independent.symm

#print axioms observation_map_at62
#print axioms extended_call_attach62
#print axioms base_call_run62
end PTOP.AspisPrivacyCertificate62
