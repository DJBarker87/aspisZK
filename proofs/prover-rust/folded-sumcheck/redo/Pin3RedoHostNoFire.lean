import Pin3RedoFoldNoFire
import I3InitialClaim
import I3CubeSumTotal

set_option maxRecDepth 32768
set_option maxHeartbeats 400000

noncomputable section
open scoped BigOperators
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold Polynomial

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] I3.assembledCompositionPolynomial I3.completeCompositionPolynomial
  I3.completeTerminalPolynomial I3.selectedMaskPolynomial I3.extraPolynomial
  I3.actualMaskPolynomial I3.actualTerminalPolynomial I3.actualExtraPolynomial I3.extraSidePolynomial
  hostEvalCompose

open I3 in
private lemma round0_eq_hostRoundPoly
    (platform : I1.PlatformWord64)
    (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (base : Nat → AspisV8R15.ExactTowerBase.QM31Exact) (x : AspisV8R15.ExactTowerBase.QM31Exact) :
    (roundOracleTerm(sp, columns, c, eta, coefficients, base, 0#u32)).eval x =
      (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval x := by
  have hrem9 : (U32.wrapping_sub 9#u32 0#u32).val = 9 := by
    have h9 : (9#u32).val = 9 := rfl
    have h0 : (0#u32).val = 0 := rfl
    rw [u32_wrapping_sub_val 9#u32 0#u32 (by omega), h9, h0]
  have hshl512 : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 0#u32)).val = 512 := by
    have h1u : (1#usize).val = 1 := rfl
    have h := usize_wrapping_shl_val 1#usize (U32.wrapping_sub 9#u32 0#u32) (by rw [hrem9]; omega) (by rw [h1u, hrem9]; norm_num)
    rw [h1u, hrem9] at h; simpa using h
  rw [I3.sampleSumPolynomial_eval, hshl512]
  have hrp0 := (round_poly_spec sp columns c eta coefficients).eval_eq (fun _ => 0) 0 x (by omega)
  change (∑ a ∈ Finset.range 512, _) = (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval x
  rw [hrp0]
  apply Finset.sum_congr rfl
  intro a ha
  have ha512 : a < 512 := Finset.mem_range.mp ha
  refine (actualOracleSum_eval_eq_hostEvalCompose sp columns c eta coefficients _ _).trans ?_
  let f1 : Nat → Pin3Fold.QM31Exact := fun i =>
    (I3.selectorLine (I3.suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32)
      (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val i).eval x
  let f2 : Nat → Pin3Fold.QM31Exact := samplePoint 10 (fun _ => 0) 0 x a
  have hf : ∀ i, i < 10 → f1 i = f2 i := by
    intro i hi
    have hshape := I3.round_remaining_shape 0#u32 (by decide)
    have hq := I3.suffix_line_boolean_query platform base 0#u32 (U32.wrapping_sub 9#u32 0#u32)
      (I2.usizen9 a) hshape x i
    change (I3.selectorLine _ (0#u32).val i).eval x = samplePoint 10 (fun _ => 0) 0 x a i
    rw [hq, I2.usizen9_val a (by omega)]
    unfold I3.booleanSuffixQuery samplePoint
    have h0v : (0#u32).val = 0 := rfl
    rw [h0v]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hlt : 0 < i ∧ i < 10 := ⟨by omega, hi⟩
      simp only [if_neg hi0, if_pos hlt, show ¬ i < 0 by omega, ↓reduceIte]
  have hcarry : ∀ d ≤ 10, succCarry 10 f1 d = succCarry 10 f2 d := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih => intro hd; unfold succCarry; rw [hf (10 - 1 - d) (by omega), ih (by omega)]
  have hstmt : ∀ (k : Fin 3) (m : Nat), m < 10 → stmtPoint f1 k m = stmtPoint f2 k m := by
    intro k m hm10
    unfold stmtPoint
    fin_cases k
    · exact hf m hm10
    · unfold succPoint; simp only [hm10, ↓reduceIte, hf m hm10, hcarry (10 - 1 - m) (by omega)]
    · unfold absorbedPoint
      by_cases h67 : m = 6 ∨ m = 7 <;> simp only [h67, ↓reduceIte, hf m hm10]
  refine congrArg₂ (hostEvalCompose sp c eta coefficients) ?_ ?_
  · funext k l
    refine (mle_congr _ (hstmt k)).trans ?_
    refine congrArg (fun f => mle 10 f (stmtPoint f2 k)) ?_
    funext row
    congr 1
    simp only [getElem!_def]
    cases (columns.val[l.val]?) with
    | none =>
      cases ((default : alloc.vec.Vec aspis_core.field.QM31).val[row]?) <;>
        simp [default, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
    | some v =>
      cases (v.val[row]?) <;>
        simp [default, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  · funext j
    exact hf j.val j.isLt

private lemma host_initial_claim_eq
    (platform : I1.PlatformWord64)
    (columns : I3.QColumns) (hcols : I3.ColumnShape columns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (sp : I3.DigestPublic)
    (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum columns = ok total)
    (hf0 : host_semantic.side_fold coefficients 0#usize = ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1)
    (ha0 : aspis_core.field.QM31.add total q1 = ok s1)
    (hf1 : host_semantic.side_fold coefficients 1#usize = ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3 = ok s2)
    (hterm : (∑ a ∈ Finset.range 512, (I3.actualTerminalPolynomial sp columns c (I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0) +
      ∑ a ∈ Finset.range 512, (I3.actualTerminalPolynomial sp columns c (I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1 = 0) :
    Pin3Fold.CanonQM31 s2 ∧
      Pin3Fold.absQM31 s2 =
        (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 0 +
        (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 1 := by
  obtain ⟨cs2, es2⟩ := I3.initial_claim_arithmetic platform columns hcols coefficients cd total q0 q1 q2 q3 s1 s2
    htotal hf0 hm0 ha0 hf1 hm1 ha1
  have hsum := I3.round0_cube_sum platform columns hcols c eta coefficients sp
    (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) total htotal
  rw [hterm, mul_zero, add_zero] at hsum
  refine ⟨cs2, ?_⟩
  have h0 := round0_eq_hostRoundPoly platform sp columns c eta coefficients
    (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0
  have h1 := round0_eq_hostRoundPoly platform sp columns c eta coefficients
    (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 1
  have he : PVQM31.absQM31 s2 =
      (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 0 +
      (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 1 := by
    rw [es2, ← hsum, h0, h1]
  exact he

/-- Non-R35 host specialization of `folded_nofire_all`: for every state reachable from the initial
    folded-sumcheck state, `Boundary 0..9` and `Terminal` never fire. -/
theorem host_nofire
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : I3.QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64) (mapRow : I3.StdArrayMapPointwise19) (cloneRow : I3.StdRangeCloneUsize19)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (hcols : I3.ColumnShape columns)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (tables0 : host_sumcheck.Folded) (htab0 : host_sumcheck.Folded.new columns = ok tables0)
    (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum columns = ok total)
    (hf0 : host_semantic.side_fold coefficients 0#usize = ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1)
    (ha0 : aspis_core.field.QM31.add total q1 = ok s1)
    (hf1 : host_semantic.side_fold coefficients 1#usize = ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3 = ok s2)
    (hterm : (∑ a ∈ Finset.range 512, (I3.actualTerminalPolynomial sp columns c (I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0) +
      ∑ a ∈ Finset.range 512, (I3.actualTerminalPolynomial sp columns c (I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1 = 0) :
    ∀ x, Relation.ReflTransGen
      (FoldStep digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit) columns)
      (transcript, output, (self, c, eta, coefficients), tables0, Array.repeat 10#usize aspis_core.field.QM31.ZERO, s2, 0#u32) x →
      FoldNoFire digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit) columns x := by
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
  have hpc := point_claims_spec platform columns hcolsF ccolsF
  have hrp := round_poly_spec sp columns c eta coefficients
  obtain ⟨cs2, es2⟩ := host_initial_claim_eq platform columns hcols c eta coefficients cd sp
    total q0 q1 q2 q3 s1 s2 htotal hf0 hm0 ha0 hf1 hm1 ha1 hterm
  exact folded_nofire_all digest _ (self, c, eta, coefficients)
    (hostEvalCompose sp c eta coefficients) (hostRoundPoly sp columns c eta coefficients)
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
      obtain ⟨ec, co, eo⟩ := host_compose_eval digest fn commit self c eta coefficients claims pt out capOut
        platform mapRow cloneRow sp cpub hsp cclaims' cpt' clambda cchi ctheta cmu czc ceta cd ca cw hcall
      refine ⟨ec, co, eo.trans (congrArg₂ (hostEvalCompose sp c eta coefficients) ?_ ?_)⟩
      · funext k l
        have hk' : k.val < claims.val.length := by have := claims.property; have h3 : (3#usize).val = 3 := rfl; omega
        have hl' : l.val < (claims.val[k.val]'hk').val.length := by have := (claims.val[k.val]'hk').property; have h29 : (29#usize).val = 29 := rfl; omega
        simp only [getElem!_def, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hl']
      · funext j
        have hj' : j.val < pt.val.length := by have := pt.property; have h10 : (10#usize).val = 10 := rfl; omega
        simp only [getElem!_def, List.getElem?_eq_getElem hj'])
    (poly_ops_spec platform) columns hcolsF ccolsF hpc hrp transcript output tables0 htab0 s2 cs2 es2

/-- R35 host specialization of `folded_nofire_all`. -/
theorem host_nofire_r35
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : I3.QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64) (mapRow : I3.MapRows35S7) (cloneRow : I3.StdRangeCloneUsize19)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (hcols : I3.ColumnShape columns)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (tables0 : host_sumcheck.Folded) (htab0 : host_sumcheck.Folded.new columns = ok tables0)
    (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum columns = ok total)
    (hf0 : host_semantic.side_fold coefficients 0#usize = ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1)
    (ha0 : aspis_core.field.QM31.add total q1 = ok s1)
    (hf1 : host_semantic.side_fold coefficients 1#usize = ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3 = ok s2)
    (hterm : (∑ a ∈ Finset.range 512, (I3.actualTerminalPolynomial sp columns c (I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0) +
      ∑ a ∈ Finset.range 512, (I3.actualTerminalPolynomial sp columns c (I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1 = 0) :
    ∀ x, Relation.ReflTransGen
      (FoldStep digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit) columns)
      (transcript, output, (self, c, eta, coefficients), tables0, Array.repeat 10#usize aspis_core.field.QM31.ZERO, s2, 0#u32) x →
      FoldNoFire digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit) columns x := by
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
  have hpc := point_claims_spec platform columns hcolsF ccolsF
  have hrp := round_poly_spec sp columns c eta coefficients
  obtain ⟨cs2, es2⟩ := host_initial_claim_eq platform columns hcols c eta coefficients cd sp
    total q0 q1 q2 q3 s1 s2 htotal hf0 hm0 ha0 hf1 hm1 ha1 hterm
  exact folded_nofire_all digest _ (self, c, eta, coefficients)
    (hostEvalCompose sp c eta coefficients) (hostRoundPoly sp columns c eta coefficients)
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
      obtain ⟨ec, co, eo⟩ := host_compose_eval_r35 digest fn commit self c eta coefficients claims pt out capOut
        platform mapRow cloneRow sp cpub hsp cclaims' cpt' clambda cchi ctheta cmu czc ceta cd ca cw hcall
      refine ⟨ec, co, eo.trans (congrArg₂ (hostEvalCompose sp c eta coefficients) ?_ ?_)⟩
      · funext k l
        have hk' : k.val < claims.val.length := by have := claims.property; have h3 : (3#usize).val = 3 := rfl; omega
        have hl' : l.val < (claims.val[k.val]'hk').val.length := by have := (claims.val[k.val]'hk').property; have h29 : (29#usize).val = 29 := rfl; omega
        simp only [getElem!_def, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hl']
      · funext j
        have hj' : j.val < pt.val.length := by have := pt.property; have h10 : (10#usize).val = 10 := rfl; omega
        simp only [getElem!_def, List.getElem?_eq_getElem hj'])
    (poly_ops_spec platform) columns hcolsF ccolsF hpc hrp transcript output tables0 htab0 s2 cs2 es2

#print axioms host_nofire
#print axioms host_nofire_r35
end Pin3Redo
