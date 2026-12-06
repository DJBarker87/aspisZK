import AspisHonestPlacedRegistry
import R0P.LogUpChain

/-! Selected chi-zero Copy equations, with a symbolic sparse-slot proof.
This does not invoke the off-pole LogUp soundness implication. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCopyZero
open R0P
variable {K : Type} [Field K]
attribute [local instance] Classical.propDecidable

def ConsumerDouble (b : Fin 1024) : Prop :=
  b = 428 ∨ b = 540 ∨ b = 1014 ∨ b = 1015 ∨ b = 1017

theorem consumer_support (link : CopyLink) (hl : link ∈ copyLinks) (hs : link.consumer.slot = 1) : ConsumerDouble link.consumer.row := by
  simp only [copyLinks, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · simp only [copyLinksBeforePositivity, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp_all [ConsumerDouble, copyPositivityLink0, copyPositivityLink1,
      copyPositivityLink2, copyPositivityLink3]
  · simp only [copyPositivityLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    all_goals simp_all [ConsumerDouble, copyPositivityLink0, copyPositivityLink1,
      copyPositivityLink2, copyPositivityLink3]
  · simp only [copyLinksAfterPositivity, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp_all [ConsumerDouble, copyPositivityLink0, copyPositivityLink1,
      copyPositivityLink2, copyPositivityLink3]

theorem producer_absent (link : CopyLink) (hl : link ∈ copyLinks) (hb : ConsumerDouble link.producer.row) : link.producer.slot ≠ 1 := by
  simp only [copyLinks, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · simp only [copyLinksBeforePositivity, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp_all [ConsumerDouble, copyPositivityLink0, copyPositivityLink1,
      copyPositivityLink2, copyPositivityLink3]
  · simp only [copyPositivityLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    all_goals simp_all [ConsumerDouble, copyPositivityLink0, copyPositivityLink1,
      copyPositivityLink2, copyPositivityLink3]
  · simp only [copyLinksAfterPositivity, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp_all [ConsumerDouble, copyPositivityLink0, copyPositivityLink1,
      copyPositivityLink2, copyPositivityLink3]

theorem empty_slot (pub : Public K) (A : Trace K) (lam : K) (b : Fin 1024)
    (endpoint : CopyLink → CopyEndpoint)
    (h : ∀ link ∈ copyLinks, ¬ ((endpoint link).row = b ∧ (endpoint link).slot = 1)) :
    copyRowValues A lam b endpoint 1 = 0 ∧ copyRowWeights pub b endpoint 1 = 0 := by
  constructor
  all_goals
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨link, hl, rfl⟩ := List.mem_map.mp hx
    exact ite_eq_right (h link hl)

/-- The exact cleared-denominator family at chi zero, on arbitrary trace data. -/
theorem copy_holds (pub : Public K) (A : Trace K) (lam : K) :
    CHolds copyFamily pub lam 0 A := by
  rw [copy_holds_iff]
  intro b _
  by_cases hb : ConsumerDouble b
  · have hz := empty_slot pub A lam b CopyLink.producer (by
      intro link hl ⟨hr,hs⟩
      exact producer_absent link hl (hr ▸ hb) hs)
    dsimp only
    rw [hz.1, hz.2]
    simp only [sub_zero, zero_sub, mul_zero, zero_mul, add_zero, zero_add]
  · have hz := empty_slot pub A lam b CopyLink.consumer (by
      intro link hl ⟨hr,hs⟩
      exact hb (hr ▸ consumer_support link hl hs))
    dsimp only
    rw [hz.1, hz.2]
    simp only [sub_zero, zero_sub, mul_zero, zero_mul, add_zero, zero_add]

#print axioms consumer_support
#print axioms producer_absent
#print axioms empty_slot
#print axioms copy_holds
end AspisRefine.HonestCopyZero
