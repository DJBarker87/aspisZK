import AspisPrivacyCertificate60bP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate60c.lean (sha256 55a1ee12326cfe95): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! The exact interface of the existing publication-only tree. No change to
that tree, its privacy theorem, or the oracle-relative contract is made. -/
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate60cP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate60bP PTOP.AspisPrivacyCertificate59bP
open PTOP.ComposeFactor38P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048

/-- An oracle-dependent observation fits the published branch of sourceOutput31
exactly when its value equals the publication-only value. -/
theorem sourceOutput_oracle_iff60 (publish : Publication → ExtObs59)
    (replay : Publication → State → (Bytes → State) → ExtObs59)
    (r : CallResult21) (k : Nat) (p : Publication)
    (hp : r.outcome = .published k p) (hk : k < CallLawPivot.K) (nonce : State) (H : Bytes → State) :
    sourceOutput31 publish r = .inr (some (⟨k,hk⟩, replay p nonce H)) ↔
      publish p = replay p nonce H := by
  simp only [sourceOutput31, hp, dif_pos hk, Sum.inr.injEq, Option.some.injEq,
    Prod.mk.injEq, true_and]

/-- OracleFactor60 does not remove the publication-only interface of
privacy_final58. This equivalence isolates the remaining equality, without
adopting it as a premise of a privacy theorem. -/
theorem oracle_factor_game_interface60 {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (publish : Publication → ExtObs59)
    (replay : Publication → State → (Bytes → State) → ExtObs59)
    (factor : OracleFactor60 s store replay)
    (sigma : ↥(sourceShared35 s store) → State) (rho : Occurrence33 → State)
    (G : Glob38 s store sigma rho) (k : Nat) (p : Publication)
    (hp : G.g.out.outcome = .published k p) :
    runObs59 s store sigma rho G = some (publish p) ↔
      publish p = replay p (s.data k).coins.1 (runTable60 G) := by
  rw [factor sigma rho G k p hp, Option.some.injEq]
  exact eq_comm

#print axioms sourceOutput_oracle_iff60
#print axioms oracle_factor_game_interface60
end PTOP.AspisPrivacyCertificate60cP
