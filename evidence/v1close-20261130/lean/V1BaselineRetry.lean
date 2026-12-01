import V1BoundedRetry
import ComposeReplayXvn

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.CallLawPivot PTOP.ComposeTerminal31P PTOP.ComposeReplayX
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem mass_expect_indicator {X : Type} [Fintype X] (w : X → ℚ) (event : X → Prop) :
    mass w event = expect w (fun x => indicator (event x)) := by
  unfold mass expect indicator
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : event x <;> simp only [he,ite_true,ite_false,mul_one,mul_zero]

/-- Pure observation transport, before introducing a recursive law. -/
theorem decoded_observation_test {P Q : Type} (decode : P → Q) (observe : Observation31 Q → Prop) :
    (fun z : PTOP.CallLawPivot.Publication (Outcome31 P) 8 =>
      indicator (observe (mapObservationX decode (modelOutput31 z)))) =
    (fun z => indicator (observe (modelOutput31 (z.map (fun p => (p.1,mapOutcomeX decode p.2)))))) := by
  funext z
  rw [← observation_mapX]
  rfl

attribute [local irreducible] callExpectation

/-- Eight-attempt baseline transport, retaining terminals, retry exhaustion,
and the successful attempt index. Only the used eight attempt laws are needed. -/
theorem finite_retry_public {P Q : Type} [Fintype P] (decode : P → Q)
    (laws : Nat → Outcome31 P → ℚ)
    (sim : Nat → (Outcome31 Q → ℚ) → ℚ)
    (ha : ∀ k, k < 8 → ∀ test, expect (laws k) (test ∘ mapOutcomeX decode) = sim k test)
    (observe : Observation31 Q → Prop) :
    mass (callLaw31 laws retry31 8 0)
      (fun z => observe (mapObservationX decode (modelOutput31 z))) =
    callExpectation sim retry31 8 0 (fun z => indicator (observe (modelOutput31 z))) := by
  rw [mass_expect_indicator,expect_callLaw]
  rw [decoded_observation_test decode observe]
  exact callExpectation_map_bounded (mapOutcomeX decode) (fun k => expect (laws k)) sim
    retry31 retry31 8 ha (fun o => (retry_mapX decode o).symm) 8 0 (by omega) (fun z => indicator (observe (modelOutput31 z)))

#print axioms mass_expect_indicator
#print axioms decoded_observation_test
#print axioms finite_retry_public
end V1Close
