import I3CompleteCompositionReadback
import I3TerminalCompositionCalls
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def completeTerminalPolynomial (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi theta mu : QM31Exact)
    (zc : Fin 10 → QM31Exact) (p coord : Nat → Polynomial QM31Exact) :=
  terminalPartsPolynomial mu (equalityPolynomial zc (fun i => coord i.val))
    (completeCompositionPolynomial sp lambda chi theta p coord) (p 26)
    (activePrefixPolynomial (pointHighPolynomial coord) (pointLowPolynomial coord) 64)

theorem complete_terminal_parts_polynomial (platform : I1.PlatformWord64)
    (mapRow : StdArrayMapPointwise19) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (claims : Array aspis_core.field.QM31 84#usize) (point : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta mu out g : aspis_core.field.QM31)
    (zc : Array aspis_core.field.QM31 10#usize)
    (czc : ∀ q ∈ zc.val, CanonQM31 q) (cmu : CanonQM31 mu)
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (cc : ∀ q ∈ claims.val, CanonQM31 q) (cpoint : ∀ q ∈ point.val, CanonQM31 q)
    (clambda : CanonQM31 lambda) (cchi : CanonQM31 chi) (ctheta : CanonQM31 theta)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (p coord : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 84 → (p j).eval x=absQM31 claims[j]!)
    (ecoord : ∀ j, j < 10 → (coord j).eval x=absQM31 point[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts sp claims point lambda chi theta zc mu=
      ok (.Ok (out,c1,mask,g))) :
    CanonQM31 out ∧ absQM31 out=(completeTerminalPolynomial sp lambda (absQM31 chi) (absQM31 theta) (absQM31 mu)
      (fun i => absQM31 zc[i.val]!) p coord).eval x := by
  obtain ⟨comp,helper,active,hcomp⟩ := terminal_composition_calls sp claims point zc lambda chi theta mu out g c1 mask success
  obtain ⟨ccmp,ch,ca1,ecmp,eh,ea⟩ := complete_composition_polynomial platform mapRow cloneRow sp cpub claims point
    lambda chi theta comp g helper active c1 mask cc cpoint clambda cchi ctheta ca cw p coord x ep ecoord hcomp
  exact terminal_parts_polynomial platform sp claims point zc lambda chi theta mu comp helper active g out c1 mask
    ccmp ch ca1 cmu cpoint czc (fun i => coord i.val) _ _ _ x
    (fun i => ecoord i.val i.isLt) ecmp.symm eh.symm ea.symm hcomp success

#print axioms complete_terminal_parts_polynomial
end I3
