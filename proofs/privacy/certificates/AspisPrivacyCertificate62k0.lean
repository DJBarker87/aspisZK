import AspisPrivacyCertificate62g

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate39P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Trace62 := List ((Occurrence33 × Bytes) × State)

/-- Internal log lookup, used only to select the carried replay output. -/
def traceHash62 (es : Trace62) (a : Bytes) : State :=
  (detOfLog39 (fun _ => False) (es.map (fun e => (e.1.2,e.2))) a).getD zero

/-- A faithful internal trace reproduces the run oracle on every logged address.
ADDED named premise `faithful_added` is discharged for the concrete run below. -/
theorem traceHash_mem62 (H : Hash) (es : Trace62)
    (faithful_added : ∀ e ∈ es, H e.1.2 = e.2)
    (e : (Occurrence33 × Bytes) × State) (member : e ∈ es) :
    traceHash62 es e.1.2 = e.2 := by
  have consistent : ∀ x ∈ es.map (fun e => (e.1.2,e.2)),
      ∀ y ∈ es.map (fun e => (e.1.2,e.2)), x.1 = y.1 → x.2 = y.2 := by
    intro x hx y hy heq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact (faithful_added a ha).symm.trans ((congrArg H heq).trans (faithful_added b hb))
  have hit := (detOfLog_mem62 (fun _ => False) _ consistent e.1.2 e.2).mpr
    ⟨by trivial,List.mem_map.mpr ⟨e,member,rfl⟩⟩
  simp only [traceHash62,hit,Option.getD_some]

/-- The concrete original trace is faithful; no extra run-readback premise. -/
theorem traceHash_run62 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (ev : Ev38 (AdS38 s store)) (member : ev ∈ G.g.evs) :
    traceHash62 (G.g.evs.map (fun e => (e.ra,e.val))) ev.ra.2 = ev.val := by
  refine traceHash_mem62 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    (G.g.evs.map (fun e => (e.ra,e.val))) ?_ (ev.ra,ev.val) ?_
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact hash_events38 s store sigma (fun _ ra => rho ra) G.g G.hg a ha
  · exact List.mem_map.mpr ⟨ev,member,rfl⟩

#print axioms traceHash_mem62
#print axioms traceHash_run62
end PTOP.AspisPrivacyCertificate62
