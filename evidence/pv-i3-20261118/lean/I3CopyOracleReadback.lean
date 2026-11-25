import I3CopyOraclePolynomial
import I3CopyFoldReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem copy_oracle_polynomial (platform : I1.PlatformWord64)
    (openings : Array aspis_core.field.QM31 16#usize) (helper lambda chi : aspis_core.field.QM31)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) (append : U64) (variant : CopyVariant)
    (out : aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledCopyTerminalV1)
    (co : ∀ q ∈ openings.val, CanonQM31 q) (ch : CanonQM31 helper) (clambda : CanonQM31 lambda) (cchi : CanonQM31 chi)
    (chs : ∀ q ∈ selectors.high.val, CanonQM31 q) (cls : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (high low opening : Nat → Polynomial QM31Exact) (ph : Polynomial QM31Exact) (x : QM31Exact)
    (eo : ∀ i, (opening i).eval x=absQM31 openings[i]!) (eh : ph.eval x=absQM31 helper)
    (ehigh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!) (elow : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors openings helper selectors lambda chi append variant=ok out) :
    CanonQM31 out.residual ∧ CanonQM31 out.active ∧
    absQM31 out.residual=(copyOraclePolynomial lambda (absQM31 chi) high low opening ph append variant).eval x ∧
    absQM31 out.active=(activePrefixPolynomial high low 64).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors at success
  obtain ⟨patterns,hpatterns,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨pv,pw,cv,cw⟩,hfold,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨active,hactive,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨residual,hresidual,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨selected,hselected,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  obtain ⟨cp,ep⟩ := pattern_values_polynomial platform openings lambda patterns co clambda opening x eo hpatterns
  obtain ⟨cdata,edata⟩ := copy_fold_polynomial platform selectors append variant patterns (pv,pw,cv,cw) cp chs cls
    high low (compressedPatternPolynomial lambda opening) x (fun i => (ep i).symm) ehigh elow hfold
  obtain ⟨ca,ea⟩ := active_selector_polynomial platform selectors active chs cls high low x ehigh elow hactive
  obtain ⟨cr,er⟩ := copy_residual_polynomial (nativeCopyRow (pv,pw,cv,cw)) helper chi residual
    (nativeCopyRow_canonical _ cdata) ch cchi ph
    (copyPolyRow (copyFoldPolynomial high low (compressedPatternPolynomial lambda opening) append variant 136)) x
    eh (copyPolyRow_readback _ _ x edata) hresidual
  obtain ⟨cs,es⟩ := returned_total (qm31_mul_refines active residual ca cr) hselected
  refine ⟨cs,ca,?_,ea⟩
  rw [es,ea,er]
  simp only [copyOraclePolynomial,Polynomial.eval_mul]

#print axioms copy_oracle_polynomial
end I3
