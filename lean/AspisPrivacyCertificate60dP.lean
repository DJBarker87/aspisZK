import AspisPrivacyCertificate60cP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate60d.lean (sha256 b81691d9490d35d0): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! The exact interface of the existing publication-only tree. No change to
that tree, its privacy theorem, or the oracle-relative contract is made. -/
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate60dP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate60bP PTOP.AspisPrivacyCertificate59bP
open PTOP.ComposeFactor38P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048

/-- The existing output can agree with replay at two oracle tables only if
those replay observations coincide. ADDED named premises: `first` and `second`
are the two requested output identifications; neither is assumed by a privacy
result in this pass. No pair of actual runs is asserted. -/
theorem sourceOutput_forces_replay_invariance60
    (publish : Publication → ExtObs59)
    (replay : Publication → State → (Bytes → State) → ExtObs59)
    (r : CallResult21) (k : Nat) (p : Publication)
    (hp : r.outcome = .published k p) (hk : k < CallLawPivot.K)
    (nonce : State) (H1 H2 : Bytes → State)
    (first : sourceOutput31 publish r = .inr (some (⟨k,hk⟩, replay p nonce H1)))
    (second : sourceOutput31 publish r = .inr (some (⟨k,hk⟩, replay p nonce H2))) :
    replay p nonce H1 = replay p nonce H2 := by
  have h1 := (PTOP.AspisPrivacyCertificate60cP.sourceOutput_oracle_iff60
    publish replay r k p hp hk nonce H1).mp first
  have h2 := (PTOP.AspisPrivacyCertificate60cP.sourceOutput_oracle_iff60
    publish replay r k p hp hk nonce H2).mp second
  exact h1.symm.trans h2

#print axioms sourceOutput_forces_replay_invariance60
end PTOP.AspisPrivacyCertificate60dP
