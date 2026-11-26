import ComposeCheckZeroPadNative
import ComposeCheckZeroNonzero

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open EarlyRows TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The native validCov counterexample survives EVERY correctly constructed
Ready21 padding, not just the zero-source fixture. No sampled-tape claim. -/
theorem exists_validCov_padded_nonzero
    {F E A B I : Type} [Field F] [Field E] [Fintype F] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (hpivot : pivot ∉ g.inactive) (index : Nat) (variant : R0P.Variant)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E (SemanticChallenges22 F) 10 m nq)
    (cov : Prop) (clear : I → Prop) :
    let rep := canonicalRep22 base words tower
    ∃ pre : Columns F 10, pre ∈ typedColumns base ∧
      ComposeFinalW.validCov pivot base aSource bSource offCubeTerminal bTyped issued cov clear (fun _ => pre) ∧
      (∀ (U : Fin 3 → Fin 17 → F) (ch : SemanticChallenges22 F), offCubeTerminal U (List.replicate 10 2) ch ≠ 0) ∧
      ∃ chi : F, helperClear23 pre index variant 1 chi ∧ ∀ ready : Ready21,
      ∃ raw hs : List Q4,
        helper23 pivot g layout rep pre index variant (rep.symm 1) (rep.symm chi) = .ok raw ∧
        Semantic.applyPadding (padding23 pivot g base layout words tower rep ready) raw = .ok hs ∧
        hs.length = 1024 ∧ Semantic.sum hs ≠ Semantic.zero := by
  intro rep
  obtain ⟨pre,typed,valid,nterm,chi,clearHelper,raw,success,hlen,nonzero⟩ :=
    exists_nondegenerate_validCov_unbalanced pivot g base layout words tower index variant
      aSource bSource bTyped issued cov clear
  refine ⟨pre,typed,valid,nterm,chi,clearHelper,?_⟩
  intro ready
  obtain ⟨hs,padded,hl,hsum⟩ := padding23_preserves_sum pivot g base layout words tower hpivot ready raw hlen
  exact ⟨raw,hs,success,padded,hl,fun hz => nonzero (hsum.symm.trans hz)⟩

#print axioms exists_validCov_padded_nonzero
end PTOP.ComposeCheckZero
end
