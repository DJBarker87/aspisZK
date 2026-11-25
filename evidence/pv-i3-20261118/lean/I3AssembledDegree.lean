import I3SemanticPackedDegree
import I3CopyOraclePolynomial
import I3ProjectedPoseidonDegree26
import I3TerminalPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

/-- Component model only; the emitted composition/oracle source bridge remains outstanding. -/
def assembledCompositionPolynomial
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (lambda : aspis_core.field.QM31) (chi theta : QM31Exact) (append : U64) (variant : CopyVariant)
    (high low z succ xor digest : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact) :=
  compositionPolynomial theta (copyOraclePolynomial lambda chi high low z helper append variant)
    (semanticPackedPolynomial sp high low z succ xor digest)
    (fun group => projectedPoseidonPolynomial z succ xor low (highRangePolynomial high 0 57) group)

theorem assembledCompositionPolynomial_degree
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (lambda : aspis_core.field.QM31) (chi theta : QM31Exact) (append : U64) (variant : CopyVariant)
    (high low z succ xor digest : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact)
    (dh dl : Nat) (disjoint : dh+dl ≤ 1)
    (hh : ∀ j, (high j).natDegree ≤ dh) (hl : ∀ j, (low j).natDegree ≤ dl)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (hd : ∀ j, (digest j).natDegree ≤ 3)
    (hhelper : helper.natDegree ≤ 1) :
    (assembledCompositionPolynomial sp lambda chi theta append variant high low z succ xor digest helper).natDegree ≤ 26 := by
  apply compositionPolynomial_degree
  · exact (copyOraclePolynomial_degree lambda chi high low z helper append variant dh dl disjoint hh hl hz hhelper).trans (by decide)
  · exact fun i _ => semanticPackedPolynomial_degree sp high low z succ xor digest
      (fun j => (hh j).trans (by omega)) (fun j => (hl j).trans (by omega)) hz hs hx hd i
  · intro group hg
    exact projectedPoseidonPolynomial_degree26 z succ xor low (highRangePolynomial high 0 57) group dl dh hg (by omega)
      (fun i _ => hz i) (fun i _ => hs i) (fun i _ => hx i) (fun i _ => hl i) (highRangePolynomial_degree high 0 57 dh hh)

theorem assembledTerminalPolynomial_degree
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (lambda : aspis_core.field.QM31) (chi theta mu : QM31Exact) (append : U64) (variant : CopyVariant)
    (high low z succ xor digest : Nat → Polynomial QM31Exact) (helper eq h1 active : Polynomial QM31Exact)
    (dh dl : Nat) (disjoint : dh+dl ≤ 1)
    (hh : ∀ j, (high j).natDegree ≤ dh) (hl : ∀ j, (low j).natDegree ≤ dl)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (hd : ∀ j, (digest j).natDegree ≤ 3)
    (hhelper : helper.natDegree ≤ 1) (heq : eq.natDegree ≤ 1) (hh1 : h1.natDegree ≤ 1) (ha : active.natDegree ≤ 1) :
    (terminalPartsPolynomial mu eq
      (assembledCompositionPolynomial sp lambda chi theta append variant high low z succ xor digest helper) h1 active).natDegree ≤ 27 := by
  exact terminalPartsPolynomial_degree mu eq _ h1 active heq
    (assembledCompositionPolynomial_degree sp lambda chi theta append variant high low z succ xor digest helper dh dl disjoint hh hl hz hs hx hd hhelper) hh1 ha

#print axioms assembledCompositionPolynomial_degree
#print axioms assembledTerminalPolynomial_degree
end I3
