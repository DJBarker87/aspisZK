import AspisPrivacyCertificate62p3

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeFactor39P PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeReadback50P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 role_split33

/-- Kill exactly the original call's collision event, retaining only the
trace-selected extended output on surviving runs. -/
def PhiExtended62 {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Option (Res38 (AdS38 s store) CallResult21) →
      Option (Observation31 (Pi × List (Bytes × State)))
  | some r => if CollEv38 (kfn38 s store) r.evs then none else
      some (emit62 s publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out))
  | none => none

section Factor
variable {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) (publish0 : Publication → Pi)
local notation "DR" rho => (fun (_ : Nat) (ra : Occurrence33) => rho ra)

theorem law_point_extended62 (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (t : Fin CallLawPivot.K → Slice38 s store) :
    (if BadT38 s store sigma t then none else
      some (modelOutput31 (call31 (attemptFX s store sigma publish0 (dig38 s store sigma) ()) retry31 CallLawPivot.K 0 t))) =
    PhiExtended62 s store publish0 (run38 (sourceShared35 s store) (enc38 s store) (DR (rhoT38 s store t)) sigma
      28427056 0 (guarded33 s store) (fun _ => none)) := by
  obtain ⟨g,hg⟩ := guarded_total38 s store (DR (rhoT38 s store t)) sigma
  rw [hg]
  simp only [PhiExtended62]
  by_cases hc : CollEv38 (kfn38 s store) g.evs
  · rw [if_pos hc,if_pos ⟨g,hg,hc⟩]
  · have nb : ¬ BadT38 s store sigma t := by
      rintro ⟨g',hg',hc'⟩
      rw [hg] at hg'
      cases hg'
      exact hc hc'
    rw [if_neg hc,if_neg nb]
    let G : Glob38 s store sigma (rhoT38 s store t) := ⟨g,hg,guard,precheck,c2width,hc⟩
    rw [← role_extended_output62 publish0 t G]


attribute [local irreducible] average

theorem factor_core_extended62 (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (z : Option (Observation31 (Pi × List (Bytes × State)))) :
    average (fun u : Fin 28427056 → State =>
      if PhiExtended62 s store publish0 (posRun38 (sourceShared35 s store) (enc38 s store) sigma 28427056
        (guarded33 s store) (fun _ => none) u) = z then (1:ℚ) else 0) =
    average (fun t : Fin CallLawPivot.K → Slice38 s store =>
      if (if BadT38 s store sigma t then none else
        some (modelOutput31 (call31 (attemptFX s store sigma publish0 (dig38 s store sigma) ()) retry31 CallLawPivot.K 0 t))) = z
      then (1:ℚ) else 0) := by
  rw [occurrence_split_run38 (sourceShared35 s store) (enc38 s store)
    (fullEncode33 (guarded33 s store))
    (role_split33 (guarded33 s store) : _root_.Equiv _ (Fin CallLawPivot.K → Slice38 s store)) sigma 28427056
    (guarded33 s store) (fun _ => none)
    (guarded_range33 s store).2
    (full_separates33 _ (all_mono33 _ (guarded_range33 s store).1 (fun r h => h.2)))
    (fun o => if PhiExtended62 s store publish0 o = z then (1:ℚ) else 0)]
  apply congrArg average
  funext t
  rw [law_point_extended62 s store sigma publish0 guard precheck c2width t]
  rfl

end Factor
#print axioms law_point_extended62
#print axioms factor_core_extended62
end PTOP.AspisPrivacyCertificate62
