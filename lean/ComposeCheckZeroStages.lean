import ComposeCheckZeroSpend

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Semantic arithmetic core: the only permitted stop is the separately
charged pole. The premises are data equalities at this helper/padding site. -/
theorem semantic_only_pole_or_success (x : AspisRR.Public) (H : Hash)
    (a : Nat) (coins : Coins) (store : Store) (ready : Ready) (st : State)
    (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (public_error_absent : ∀ lambda chi, helper lambda chi ≠ .error .publicError)
    (padding_added : ∀ lambda chi raw, helper lambda chi = .ok raw →
      ∃ hs, pad raw = .ok hs ∧ hs.length = 1024 ∧ Semantic.sum hs = Semantic.zero) :
    (semanticFrom3 x H a coins store ready st prior helper pad enc mask).outcome =
        .stopped (.helper .activePole) ∨
      ∃ sem, (semanticFrom3 x H a coins store ready st prior helper pad enc mask).outcome = .success sem := by
  unfold semanticFrom3
  dsimp only
  split
  · rename_i why he
    cases why with
    | activePole => exact Or.inl rfl
    | publicError => exact False.elim (public_error_absent _ _ he)
  · rename_i raw he
    obtain ⟨hs,hp,hl,hz⟩ := padding_added _ _ raw he
    simp only [hp, hl, ne_eq, not_true_eq_false, ite_false, hz]
    exact Or.inr ⟨_,rfl⟩

/-- The allocation law is independent of every witness. Query exhaustion is
still an allowed refusal after both successful allocations. -/
theorem opening_only_query_or_success {D : Type} (a : Arith5 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (st : State) (attempt : Nat) (ctx : Context) (seed : State)
    (weights_total_added : ∀ m k, a.weights m k ≠ none)
    (evaluation_total_added : ∀ q, a.evaluate q ≠ none) :
    (closedOpening6 a m x H 2 st attempt ctx seed).cut = .queryExhausted ∨
    (closedOpening6 a m x H 2 st attempt ctx seed).cut = .success := by
  unfold closedOpening6
  simp only [ne_eq, not_true_eq_false, ite_false]
  split
  · rename_i he
    exact False.elim (weights_total_added _ _ he)
  · split
    · rename_i he
      exact False.elim (evaluation_total_added _ he)
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl

#print axioms semantic_only_pole_or_success
#print axioms opening_only_query_or_success
end PTOP.ComposeCheckZero
end
