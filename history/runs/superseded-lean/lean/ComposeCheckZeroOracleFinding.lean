import ComposeCheckZeroSuffixOracle

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open EarlyRows TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Actual sampled semantic suffix, with no added draw, operand, or address
hypotheses. It has a typed validCov witness and nonzero terminal, is non-pole,
and its six query answers are injective. Prelude/C1 reachability remains
separate; this does not assert positive CheckedCut45 mass. -/
theorem exists_validCov_sampled_helperSum_suffix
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
      (∀ U ch, offCubeTerminal U (List.replicate 10 2) ch ≠ 0) ∧
      ∃ chi : F, helperClear23 pre index variant 1 chi ∧
      ∀ (x : AspisRR.Public) (a : Nat) (coins : Coins) (store : Store)
        (ready : Ready) (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum),
        ∃ (H : Hash) (u0 s1 u1 : State),
        Set.InjOn H (Set.range (twoDrawAddresses x s u0 s1 u1)) ∧
        (semanticFrom3 x H a coins store ready s prior (helper23 pivot g layout rep pre index variant)
          (Semantic.applyPadding (padding23 pivot g base layout words tower rep (restrictReady21 ready))) enc mask).outcome =
          .stopped .helperSum := by
  intro rep
  obtain ⟨pre,typed,valid,chi,hclear,suffix⟩ :=
    exists_validCov_helperSum_suffix pivot g base layout words tower hpivot index variant
      aSource bSource bTyped issued cov clear
  refine ⟨pre,typed,valid,(fun U ch => offCubeTerminal_nonzero U ch base words),chi,hclear,?_⟩
  intro x a coins store ready s prior enc mask
  obtain ⟨H,u0,s1,u1,hl,hchi,_,hinj,_⟩ :=
    exists_two_draw_oracle x s (rep.symm 1) (rep.symm chi) (fun _ => zero) ∅ (by decide)
  exact ⟨H,u0,s1,u1,hinj,suffix x H a coins store ready s prior enc mask hl hchi⟩

#print axioms exists_validCov_sampled_helperSum_suffix
end PTOP.ComposeCheckZero
end
