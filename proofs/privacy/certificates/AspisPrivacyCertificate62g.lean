import AspisPrivacyCertificate62d

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeFactor33P
open PVSim PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Internal recording retains labels so an output function can select the
published attempt's transcript coordinates. The internal trace is not itself
the public observation. -/
def recordRoles62 {O : Type} : Code33 O → Code33 (List ((Occurrence33 × Bytes) × State) × O)
  | .done o => .done ([],o)
  | .ask ra k => .ask ra fun v => bind (recordRoles62 (k v)) fun r =>
      .done ((ra,v)::r.1,r.2)

/-- Recording adds no asks and changes neither the run's cache nor its events. -/
theorem run_recordRoles62 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (draw : Nat → Occurrence33 → State) (sigma : ↥S → State) :
    ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State),
    run38 S ad draw sigma n i (recordRoles62 p) c =
      (run38 S ad draw sigma n i p c).map
        (fun r => ⟨(r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩) := by
  intro n i p
  induction p generalizing n i with
  | done o => intro c; rw [recordRoles62]; simp only [run_done38]; rfl
  | ask ra k ih =>
    intro c
    cases n with
    | zero => rfl
    | succ n =>
      rw [recordRoles62,run_ask38,run_ask38]
      simp only [run_bind38,ih]
      cases h : run38 S ad draw sigma n (i+1) (k (bAt38 S ad draw sigma i c ra))
          (cAt38 S ad draw sigma i c ra) with
      | none => rfl
      | some r' =>
        simp only [Option.map_some,Option.bind_some,run_done38,cons38,List.append_nil,List.map_cons]
        rfl

/-- Any pure selection of output fields from the internal record performs no
new oracle asks. No correctness of a particular selector is assumed here. -/
def outputProgram62 {O P : Type} (p : Code33 O)
    (emit : List ((Occurrence33 × Bytes) × State) × O → P) : Code33 P :=
  bind (recordRoles62 p) (fun r => .done (emit r))

/-- ADDED named premise `run_added` is the original execution. The emitted
output and its entire original cache/events are identified. -/
theorem run_outputProgram62 {Addr O P : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (draw : Nat → Occurrence33 → State) (sigma : ↥S → State)
    (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O)
    (emit : List ((Occurrence33 × Bytes) × State) × O → P)
    (run_added : run38 S ad draw sigma n i p c = some r) :
    run38 S ad draw sigma n i (outputProgram62 p emit) c =
      some ⟨emit (r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩ := by
  simp only [outputProgram62,run_bind38,run_recordRoles62,run_added,Option.map_some,
    Option.bind_some,run_done38,List.append_nil]

#print axioms run_recordRoles62
#print axioms run_outputProgram62
end PTOP.AspisPrivacyCertificate62
