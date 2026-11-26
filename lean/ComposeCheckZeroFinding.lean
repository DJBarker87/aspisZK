import ComposeCheckZeroRaw

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open EarlyRows TypedSpecPivot ComposeArithmetic23P ComposeArithmetic22P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- FINDING: typed pre, native helper23, no helper pole, nonzero checked sum,
and the exact validCov predicate coexist. Zero terminal is displayed, not
hidden. This does not assert a whole-tape collision-free execution. -/
theorem validCov_native_counterexample
    {F E A B I : Type} [Field F] [Field E] [Fintype F] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : ComposeArithmetic18P.CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (index : Nat) (variant : R0P.Variant)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E (SemanticChallenges22 F) 10 m nq)
    (cov : Prop) (clear : I → Prop) :
    let rep := canonicalRep22 base words tower
    ∃ pre : Columns F 10, pre ∈ typedColumns base ∧
      ComposeFinalW.validCov pivot base aSource bSource (fun _ _ _ => 0)
        bTyped issued cov clear (fun _ => pre) ∧
      ∃ chi : F, helperClear23 pre index variant 1 chi ∧ ∃ raw : List Q4,
        helper23 pivot g layout rep pre index variant (rep.symm 1) (rep.symm chi) = .ok raw ∧
        raw.length = 1024 ∧ Semantic.sum raw ≠ Semantic.zero := by
  intro rep
  obtain ⟨pre,typed,chi,hc,raw,hh,hl,hz⟩ :=
    exists_helper23_clear_nonzero pivot g base layout words tower index variant
  exact ⟨pre,typed,validCov_zero_terminal pivot base aSource bSource bTyped issued cov clear (fun _ => pre),
    chi,hc,raw,hh,hl,hz⟩

#print axioms validCov_native_counterexample
end PTOP.ComposeCheckZero
end
