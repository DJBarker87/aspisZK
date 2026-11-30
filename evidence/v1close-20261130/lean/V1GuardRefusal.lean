import V1RefusalKernel
import V1PublicOutputs

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeArithmetic27P PTOP.ComposeStaged32P PTOP.ComposeInstance42P
open PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- The source guard sees exactly ten alpha values, even if unused later
coordinates of the source decoder are absent. -/
theorem received_alpha_length (c : ReceivedPublic27) :
    (unpack_public27 c).alpha.length = 10 := by
  exact List.length_ofFn _

theorem source_guard_refuses {C D : Type} (s : CallInputs21 C D)
    (noPass : ∀ alpha : List Q4, alpha.length = 10 → s.arith4.extraMaskOk alpha = false)
    (c : ControlChallenges32) : (sourceGates32 s).extraMask9 c = false :=
  noPass _ (received_alpha_length c.1)

theorem installed_guard_refuses {C D : Type} (s : CallInputs21 C D) (store : Store)
    (noPass : ∀ alpha : List Q4, alpha.length = 10 → s.arith4.extraMaskOk alpha = false) :
    ∀ tc, (gates42 s store).extraMask9 tc = false := by
  intro tc
  exact source_guard_refuses s noPass _

theorem public_guard_refuses (early : List Q4 → Bool)
    (trace guard : PublicChallenges7 → Bool)
    (noPass : ∀ alpha : List Q4, alpha.length = 10 → early alpha = false) :
    ∀ r, (publicChallengeGates early trace guard).extraMask9 r = false := by
  intro r
  exact noPass _ (received_alpha_length _)

/-- This is an exhaustive split on a PUBLIC guard. In the right branch,
expect_attemptLaw_declines applies through installed_guard_refuses without
any later-coordinate coverage. The passing branch still needs its path. -/
theorem guard_pass_or_refuses (early : List Q4 → Bool) :
    (∃ alpha : List Q4, alpha.length = 10 ∧ early alpha = true) ∨
    (∀ alpha : List Q4, alpha.length = 10 → early alpha = false) := by
  by_cases h : ∃ alpha : List Q4, alpha.length = 10 ∧ early alpha = true
  · exact Or.inl h
  · right
    intro alpha hl
    cases he : early alpha with
    | false => rfl
    | true => exact False.elim (h ⟨alpha,hl,he⟩)

#print axioms received_alpha_length
#print axioms source_guard_refuses
#print axioms installed_guard_refuses
#print axioms public_guard_refuses
#print axioms guard_pass_or_refuses
end V1Close
