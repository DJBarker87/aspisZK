import AspisParserControl
set_option autoImplicit false
namespace AspisE2E.PortH.G1.Labelled
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

/-- The three returns needed at programs/r1-cost-probe/src/lib.rs:55.
This is an explicit condition on the interpretation of the emitted external.
No assumption on arbitrary log messages or their contents is used. -/
def runtimeLogReturns : Prop :=
  solana_msg.sol_log (toStr "r1:error:Relation") = .ok () ∧
  solana_msg.sol_log (toStr "r1:error:Parse") = .ok () ∧
  solana_msg.sol_log (toStr "r1:error:Merkle") = .ok ()

theorem runtime_log_iff_unchanged_error : runtimeLogReturns ↔
    ∀ e : verifier.Error, (e = .Relation ∨ e = .Parse ∨ e = .Merkle) →
      AspisX1.error e = .ok .InvalidInstructionData := by
  constructor
  · rintro ⟨r,p,m⟩ e (h|h|h) <;> subst e <;>
      simp only [AspisX1.error, error_log, bind_ok, r, p, m]
  · intro unchanged
    have extract : ∀ e : verifier.Error, (e = .Relation ∨ e = .Parse ∨ e = .Merkle) →
        ∀ msg, error_log e = .ok msg → solana_msg.sol_log msg = .ok () := by
      intro e mem msg tag
      have h := unchanged e mem
      simp only [AspisX1.error, tag, bind_ok] at h
      obtain ⟨⟨⟩,ret,_⟩ := (AspisRefine.Parser.bind_eq_ok_iff _ _ _).mp h
      exact ret
    exact ⟨extract .Relation (.inl rfl) _ rfl, extract .Parse (.inr (.inl rfl)) _ rfl,
      extract .Merkle (.inr (.inr rfl)) _ rfl⟩

#print axioms runtime_log_iff_unchanged_error
end AspisE2E.PortH.G1.Labelled
