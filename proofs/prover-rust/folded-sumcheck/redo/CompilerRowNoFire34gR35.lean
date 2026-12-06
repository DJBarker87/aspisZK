import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import Pin3RedoFoldOk
import I3FeeBundlesS7
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
attribute [local irreducible] Pin3Redo.hostEvalCompose actualMaskPolynomial actualTerminalPolynomial actualExtraPolynomial completeTerminalPolynomial selectedMaskPolynomial extraPolynomial

/-- R35 folded-sumcheck corollary: from the emitted `host_sumcheck.prove_sumcheck_folded` returning `Ok (pF, rF)`,
`pF` and `rF` are canonical and `rF` equals `roundOracleTerm` at round 9 evaluated at `pF[9]`. -/
theorem prove_sumcheck_corollary34_r35
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64) (mapRow : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (hcols : ColumnShape columns)
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ctheta : CanonQM31 c.theta)
    (cmu : CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, CanonQM31 q)
    (ceta : CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, CanonQM31 q)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum columns=ok total)
    (hf0 : host_semantic.side_fold coefficients 0#usize=ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32=ok q1)
    (ha0 : aspis_core.field.QM31.add total q1=ok s1)
    (hf1 : host_semantic.side_fold coefficients 1#usize=ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32=ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3=ok s2)
    (hterm : (∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0)+
      ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1=0)
    (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
    (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8)
    (hok : host_sumcheck.prove_sumcheck_folded digest
      (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit)
      transcript output s2 columns (self,c,eta,coefficients) = ok (.Ok (pF,rF),tF,oF)) :
    (∀ q ∈ pF.val, CanonQM31 q) ∧ CanonQM31 rF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pF[9]!)=absQM31 pF[i]!) ∧
        absQM31 rF=(roundOracleTerm(sp,columns,c,eta,coefficients,base,9#u32)).eval (absQM31 pF[9]!) := by
  have hcolsF : Pin3Fold.ColumnShape columns := by
    intro l hl
    have hl' : l < columns.val.length := by rw [columns.property]; exact hl
    have hmem : columns.val[l]! ∈ columns.val := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl']
      exact List.getElem_mem hl'
    exact (hcols _ hmem).1
  have ccolsF : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x := by
    intro l hl x hx
    have hl' : l < columns.val.length := by rw [columns.property]; exact hl
    have hmem : columns.val[l]! ∈ columns.val := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl']
      exact List.getElem_mem hl'
    exact (hcols _ hmem).2 x hx
  have hpc := Pin3Redo.point_claims_spec platform columns hcolsF ccolsF
  have hcap : ∀ claims pt out capOut,
      (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit).call_mut
        (self, c, eta, coefficients) (claims, pt) = ok (.Ok out, capOut) →
      capOut = (self, c, eta, coefficients) := by
    intro claims pt out capOut hcall
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ecap⟩ :=
      host_oracle_calls digest fn commit self c eta coefficients claims pt out capOut hcall
    exact ecap
  obtain ⟨cpF, crF, erF⟩ := Pin3Redo.prove_sumcheck_folded_of_ok digest _ (self, c, eta, coefficients)
    (Pin3Redo.hostEvalCompose sp c eta coefficients) hcap
    (fun claims pt out capOut cclaims cpt hcall => by
      have cclaims' : ∀ k < 3, ∀ l < 29, Pin3Fold.CanonQM31 (claims.val[k]!).val[l]! := by
        intro k hk l hl
        have hk' : k < claims.val.length := by have := claims.property; have h3 : (3#usize).val = 3 := rfl; omega
        have hl' : l < (claims.val[k]'hk').val.length := by have := (claims.val[k]'hk').property; have h29 : (29#usize).val = 29 := rfl; omega
        have h := cclaims k hk l hl
        simpa only [getElem!_def, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hl'] using h
      have cpt' : ∀ j < 10, Pin3Fold.CanonQM31 pt.val[j]! := by
        intro j hj
        have hj' : j < pt.val.length := by have := pt.property; have h10 : (10#usize).val = 10 := rfl; omega
        have h := cpt j hj
        simpa only [getElem!_def, List.getElem?_eq_getElem hj'] using h
      obtain ⟨ec, co, eo⟩ := Pin3Redo.host_compose_eval_r35 digest fn commit self c eta coefficients claims pt out capOut
        platform mapRow cloneRow sp cpub hsp cclaims' cpt' clambda cchi ctheta cmu czc ceta cd ca cw hcall
      refine ⟨ec, co, eo.trans (congrArg₂ (Pin3Redo.hostEvalCompose sp c eta coefficients) ?_ ?_)⟩
      · funext k l
        have hk' : k.val < claims.val.length := by have := claims.property; have h3 : (3#usize).val = 3 := rfl; omega
        have hl' : l.val < (claims.val[k.val]'hk').val.length := by have := (claims.val[k.val]'hk').property; have h29 : (29#usize).val = 29 := rfl; omega
        simp only [getElem!_def, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hl']
      · funext j
        have hj' : j.val < pt.val.length := by have := pt.property; have h10 : (10#usize).val = 10 := rfl; omega
        simp only [getElem!_def, List.getElem?_eq_getElem hj'])
    columns hpc transcript output s2 pF rF tF oF hok
  refine ⟨cpF, crF, (fun i => absQM31 pF[i]!), ?_, ?_⟩
  · intro i hi
    unfold selectorLine
    by_cases h9 : i = 9
    · subst h9; simp
    · simp [h9]
  · have hdef : aspis_core.field.QM31.ZERO = default := by
      simp [default, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
    have h9 := Pin3Redo.roundOracleTerm9_eval_eq_hostEvalCompose sp columns c eta coefficients pF
    have erF' : absQM31 rF = Pin3Redo.hostEvalCompose sp c eta coefficients
        (fun k l => Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
          (Pin3Fold.stmtPoint (fun i => Pin3Fold.absQM31 pF.val[i]!) k))
        (fun j => Pin3Fold.absQM31 pF.val[j.val]!) := by
      have hinst : Pin3Redo.instInhabitedQM31_pin3RedoFoldOk = (inferInstance : Inhabited aspis_core.field.QM31) := by
        change Inhabited.mk aspis_core.field.QM31.ZERO = Inhabited.mk (default : aspis_core.field.QM31)
        exact congrArg Inhabited.mk hdef
      rw [hinst] at erF
      exact erF
    exact Eq.trans erF' h9.symm

#print axioms prove_sumcheck_corollary34_r35
end I3
