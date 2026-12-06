import AspisPrivacyCertificate63_69bx
import AspisPrivacyCertificate63_69bp

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62

/-- Every reached root-seed read is hidden even when the call publishes.
ADDED facts name precheck, reach and material entry. Nonpublication, Good,
distinctness, stability and output equality are not premises. -/
theorem reached_root_hidden69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (target : Store) (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (entry_added : MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) s0.publicInput) :
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (maskFrame (PTOP.ComposeObligations26P.preludeContext26 (nativeHash68 s0 store x u)
        ⟨s0.publicInput,s0.variant⟩ entry_added.sec) entry_added.sec.root).address := by
  have guard_added := (Bool.and_eq_true_iff.mp precheck_added).2
  let f := maskFrame (PTOP.ComposeObligations26P.preludeContext26 (nativeHash68 s0 store x u)
    ⟨s0.publicInput,s0.variant⟩ entry_added.sec) entry_added.sec.root
  have nonshared_added : f.address ≠ s0.publicInput.pubBytes := by
    intro shared_added
    have kind_added := shared_only_statement35 s0.publicInput guard_added .maskSeed f.address
      (extra_shape35 s0.publicInput guard_added f trivial) shared_added
    cases kind_added
  change hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) f.address
  refine ⟨nonshared_added,?_,?_⟩
  · simp only [AspisRR.Round139.freshCache,if_neg nonshared_added]
    exact (AspisRR.Round147.cache_domain _ _).mpr
      ⟨_,reached_root_log69 s0 store publish0 x u k target precheck_added reached_added entry_added⟩
  · exact mask_absent_output69 s0 store publish0 x u guard_added _ _

#print axioms reached_root_hidden69
end PTOP.AspisPrivacyCertificate62
