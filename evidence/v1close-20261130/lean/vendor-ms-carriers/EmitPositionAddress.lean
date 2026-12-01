import PositionAddress
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62.AdaptiveDecoder
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

theorem emit_pos_address {C D Pi Addr : Type} [Fintype Addr]
    (s : CallInputs21 C D) (publish0 : Publication → Pi) (allowed : Finset Bytes)
    (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)
    (n : Nat) (p : Code33 CallResult21) (cache : Cache Addr State) (u : Fin n → State)
    (r : Res38 Addr CallResult21) (hr : posRun38 S ad sigma n p cache u = some r)
    (covered : ComposeP.addresses n (erase33 p) ⊆ allowed) :
    ∀ pair : Bytes × State,
      pair ∈ outputReads62 (emit62 s publish0 (r.evs.map (fun e : Ev38 Addr => (e.ra,e.val)),r.out)) →
      pair.1 ∈ allowed := by
  intro pair hp
  trace "decoder: introduced"
  have sub : pair ∈ (r.evs.map (fun e : Ev38 Addr => (e.ra.2,e.val))) := by
    have raw := @emit_reads_sub62 C D Pi s publish0
      (r.evs.map (fun e : Ev38 Addr => (e.ra,e.val)),r.out) pair hp
    simpa only [List.map_map,Function.comp_def] using raw
  trace "decoder: emit subset"
  trace "decoder: flattened"
  obtain ⟨e,he,heq⟩ := List.mem_map.mp sub
  trace "decoder: chose event"
  have raw := pos_address S ad sigma n p cache u r hr e he
  trace "decoder: address induction"
  have mem := covered raw
  trace "decoder: cover"
  have pairaddr : e.ra.2 = pair.1 := congrArg Prod.fst heq
  rwa [pairaddr] at mem
#print axioms emit_pos_address
end PTOP.AspisPrivacyCertificate62.AdaptiveDecoder
