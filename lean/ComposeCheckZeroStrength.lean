import ComposeCheckZeroPadding

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] zeroSourcesReady padding23 canonicalRep22

/-- FINDING: even setting the terminal callback to zero does not turn a
validCov witness into a validSpend_added witness. The distinguishing failure
is at genuine full-length, canonically parsed zero-source mask material. -/
theorem exists_validCov_not_validSpend
    {F E A B I : Type} [Field F] [Field E] [Fintype F] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (index : Nat) (variant : R0P.Variant)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E (SemanticChallenges22 F) 10 m nq)
    (cov : Prop) (clear : I → Prop) :
    let rep := canonicalRep22 base words tower
    ∃ pre : Columns F 10, pre ∈ typedColumns base ∧ ∀ W : I → Columns F 10,
      ComposeFinalW.validCov pivot base aSource bSource (fun _ _ _ => 0) bTyped issued cov clear W ∧
      ¬ validSpend_added pivot base aSource bSource (fun _ _ _ => 0) bTyped issued cov clear W
        (instance23 pivot g base layout words tower rep ext pre index variant (fun _ _ _ => 0)
          data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
        rep (boundaryValue23 g rep) (fun z _ alpha => oracle23 g rep (fun _ _ _ => 0) z (alpha.map rep)) := by
  intro rep
  obtain ⟨pre,typed,chi,hc,raw,hh,hl,hz⟩ :=
    exists_helper23_clear_nonzero pivot g base layout words tower index variant
  refine ⟨pre,typed,?_⟩
  intro W
  refine ⟨validCov_zero_terminal pivot base aSource bSource bTyped issued cov clear W,?_⟩
  intro v
  let ready := zeroSourcesReady pivot g base layout words tower
  have hp := padding_zero_values (padding23 pivot g base layout words tower rep ready)
    (zeroSourcesReady_padding pivot g base layout words tower) raw hl
  exact hz (v.helper_total ready (rep.symm 1) (rep.symm chi) raw raw hh hp)

#print axioms exists_validCov_not_validSpend
end PTOP.ComposeCheckZero
end
