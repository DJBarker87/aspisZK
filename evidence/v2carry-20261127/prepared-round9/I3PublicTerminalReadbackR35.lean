import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3PublicTerminalCalls
import I3FlattenSelectedReadback
import I3CompleteTerminalReadback
import I3CompleteTerminalReadbackR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem public_terminal_polynomial_r35 (platform : I1.PlatformWord64)
    (mapRow : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize) (c : aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ w : Fin 3, ∀ q ∈ (claims[w.val]!).val, CanonQM31 q)
    (cpoint : ∀ q ∈ point.val, CanonQM31 q)
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ctheta : CanonQM31 c.theta)
    (cmu : CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, CanonQM31 q)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (p : Nat → Nat → Polynomial QM31Exact) (coord : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ w l, w < 3 → l < 29 → (p w l).eval x=absQM31 (claims[w]!)[l]!)
    (ecoord : ∀ j, j < 10 → (coord j).eval x=absQM31 point[j]!)
    (out : aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31 self claims point c=ok (.Ok out)) :
    CanonQM31 out ∧ absQM31 out=(completeTerminalPolynomial sp c.lambda (absQM31 c.chi) (absQM31 c.theta) (absQM31 c.mu)
      (fun i => absQM31 c.zc[i.val]!) (flattenPolynomial p) coord).eval x := by
  obtain ⟨selected,c1,mask,g,hselected,hterminal⟩ := public_terminal_calls self sp claims point c out hsp success
  obtain ⟨cs,es⟩ := flatten_selected_polynomial claims cc p x ep selected hselected
  exact complete_terminal_parts_polynomial_r35 platform mapRow cloneRow sp cpub selected point
    c.lambda c.chi c.theta c.mu out g c.zc czc cmu c1 mask cs cpoint clambda cchi ctheta ca cw
    (flattenPolynomial p) coord x es ecoord hterminal

#print axioms public_terminal_polynomial_r35
end I3
