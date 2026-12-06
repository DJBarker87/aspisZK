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

/-- Exact fill selection on every nonpublishing call: precisely reached
material entries. ADDED facts are public precheck and native nonpublication.
Good and distinctness are unnecessary. -/
theorem nonpublished_fill_iff_material69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (precheck_added : publicPrecheck21 s0 = true)
    (nonpublished_added : ∀ j p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published j p) :
    Sum.inr (k,CoinField50.root 0) ∈ commonInventory69 s0 store publish0 x u ↔
      ∃ target, Reached35 (nativeHash68 s0 store x u)
        (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target ∧
        Nonempty (MaterialEntry35 (nativeHash68 s0 store x u)
          (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) s0.publicInput) := by
  constructor
  · exact common_fill_material69 s0 store publish0 x u k
  · rintro ⟨target,reached_added,⟨entry_added⟩⟩
    have guard_added := (Bool.and_eq_true_iff.mp precheck_added).2
    let f := maskFrame (PTOP.ComposeObligations26P.preludeContext26 (nativeHash68 s0 store x u)
      ⟨s0.publicInput,s0.variant⟩ entry_added.sec) entry_added.sec.root
    have nonshared_added : f.address ≠ s0.publicInput.pubBytes := by
      intro shared_added
      have kind_added := shared_only_statement35 s0.publicInput guard_added .maskSeed f.address
        (extra_shape35 s0.publicInput guard_added f trivial) shared_added
      cases kind_added
    have read_added := reached_root_log69 s0 store publish0 x u k target precheck_added reached_added entry_added
    have hidden_added := nonpublished_read_hidden69 s0 store publish0 x u _ _
      nonshared_added read_added nonpublished_added
    exact hidden_root_fill_selected69 s0 store publish0 x u k target guard_added reached_added entry_added hidden_added

#print axioms nonpublished_fill_iff_material69
end PTOP.AspisPrivacyCertificate62
