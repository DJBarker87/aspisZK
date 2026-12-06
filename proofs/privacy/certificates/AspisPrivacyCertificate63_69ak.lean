import AspisPrivacyCertificate63_69ai

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Generic reached-precommit log membership, before any native hash or
simulator substitution. ADDED facts name precheck, reach and entropy. -/
theorem reached_precommit_read69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (k : Fin 8) (target : Store) (sec : Secrets)
    (precheck_added : publicPrecheck21 s = true)
    (reached_added : Reached35 H s 8 0 store k.val target)
    (entropy_added : getSecrets (s.data k.val).coins (s.data k.val).available = .ok sec) :
    let a := (ExtraFrame.precommit s.publicInput.pubBytes s.variant
      (answer H (.statement s.publicInput.pubBytes)) sec.nonce).address
    (a,H a) ∈ (eval H (honestCallGuarded21 s store)).1 := by
  let d := attemptData7 (backbone21 s).data k.val target
  let f := ExtraFrame.precommit s.publicInput.pubBytes s.variant
    (answer H (.statement s.publicInput.pubBytes)) sec.nonce
  have member_added := prelude_precommit_member69 H ⟨s.publicInput,d.variant⟩ d.witness
    d.coins (eraseEncoder d.encoder) d.available d.store sec entropy_added
  have read_added := prelude_trace_read50 H d s.publicInput f member_added
  exact prelude_reached_reads35 H s store k.val target precheck_added reached_added _ read_added

#print axioms reached_precommit_read69
end PTOP.AspisPrivacyCertificate62
