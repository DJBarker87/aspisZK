import Pin3FoldSampleSum
import Pin3RedoEvalDef
import I3CompleteOracleReadback
import I3CompleteOracleReadbackR35

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold Polynomial

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] I3.completeTerminalPolynomial I3.selectedMaskPolynomial I3.extraPolynomial

/-- Fixed-capture composition contract for a stateful closure `compose : F` whose `call_mut`
    preserves its captured environment (`f' = compose`). -/
def ComposeSpecAt {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (evalCompose : (Fin 3 → Fin 29 → Pin3Fold.QM31Exact) → (Fin 10 → Pin3Fold.QM31Exact) → Pin3Fold.QM31Exact) :
    Prop :=
  ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (pt : Array aspis_core.field.QM31 10#usize),
    (∀ k < 3, ∀ l < 29, Pin3Fold.CanonQM31 (claims.val[k]!).val[l]!) →
    (∀ c < 10, Pin3Fold.CanonQM31 pt.val[c]!) →
    ∃ val, inst.call_mut compose (claims, pt) = ok (.Ok val, compose) ∧
      Pin3Fold.CanonQM31 val ∧
      Pin3Fold.absQM31 val = evalCompose
        (fun k l => Pin3Fold.absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun c => Pin3Fold.absQM31 pt.val[c.val]!)

private lemma mem_canon_of_idx {n : Usize} (a : Array aspis_core.field.QM31 n)
    (ha : ∀ i < n.val, Pin3Fold.CanonQM31 a.val[i]!) :
    ∀ q ∈ a.val, PVQM31.CanonQM31 q := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have hi' : i < n.val := by rw [← a.property]; exact hi
  have h := ha i hi'
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
  exact h

/-- Direct evaluation theorem for the new `closure_3` (standard `StdArrayMapPointwise19` variant). -/
theorem host_compose_eval
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_core.field.QM31) (captureOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (platform : I1.PlatformWord64) (mapRow : I3.StdArrayMapPointwise19) (cloneRow : I3.StdRangeCloneUsize19)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (cclaims : ∀ k < 3, ∀ l < 29, Pin3Fold.CanonQM31 (claims.val[k]!).val[l]!)
    (cpoint : ∀ j < 10, Pin3Fold.CanonQM31 point.val[j]!)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (success : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (self, c, eta, coefficients) (claims, point) = ok (.Ok out, captureOut)) :
    captureOut = (self, c, eta, coefficients) ∧ Pin3Fold.CanonQM31 out ∧
      Pin3Fold.absQM31 out = hostEvalCompose sp c eta coefficients
        (fun k l => Pin3Fold.absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun i => Pin3Fold.absQM31 point.val[i.val]!) := by
  obtain ⟨terminal, c1, masks, row, g, mask, product, subtotal, a, b, extra,
    hterminal, hc1, hmasks, hrow, hg, hmask, hproduct, hsubtotal, ha, hb, hextra, hout, ecapture⟩ :=
      I3.host_oracle_calls digest fn commit self c eta coefficients claims point out captureOut success
  let lanes : Nat → Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact := fun w l =>
    if hw : w < 3 then if hl : l < 29 then C (Pin3Fold.absQM31 (claims.val[w]!).val[l]!) else 0 else 0
  let coord : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact := fun i =>
    if hi : i < 10 then C (Pin3Fold.absQM31 point.val[i]!) else 0
  have cpoint_mem : ∀ q ∈ point.val, PVQM31.CanonQM31 q := mem_canon_of_idx point cpoint
  have cc : ∀ w : Fin 3, ∀ q ∈ (claims[w.val]!).val, PVQM31.CanonQM31 q := by
    intro w
    have hw : w.val < claims.val.length := by have hl : claims.val.length = 3 := claims.property; omega
    have heq : claims[w.val]! = claims.val[w.val]! := by
      simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
    rw [heq]
    exact mem_canon_of_idx _ (cclaims w.val w.isLt)
  have eclaims : ∀ w l, w < 3 → l < 29 → (lanes w l).eval 0 = PVQM31.absQM31 (claims[w]!)[l]! := by
    intro w l hw hl
    have hwl : w < claims.val.length := by have h : claims.val.length = 3 := claims.property; omega
    have hll : l < (claims.val[w]!).val.length := by have h : (claims.val[w]!).val.length = 29 := (claims.val[w]!).property; omega
    simp only [lanes, dif_pos hw, dif_pos hl, Polynomial.eval_C]
    rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hwl, Option.getD_some,
      List.getElem?_eq_getElem hll]
    rfl
  have ecoord : ∀ j, j < 10 → (coord j).eval 0 = PVQM31.absQM31 point[j]! := by
    intro j hj
    have hjl : j < point.val.length := by have h : point.val.length = 10 := point.property; omega
    simp only [coord, dif_pos hj, Polynomial.eval_C]
    rw [Array.getElem!_Nat_eq]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    rfl
  have cc0 : ∀ q ∈ (claims[0]!).val, PVQM31.CanonQM31 q := by
    simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent, show (0 : Fin 3).val = 0 from rfl] using cc ⟨0, by decide⟩
  have eclaims0 : ∀ j, j < 29 → (lanes 0 j).eval 0 = PVQM31.absQM31 (claims[0]!)[j]! :=
    fun j hj => by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent] using eclaims 0 j (by decide) hj
  obtain ⟨ct, et⟩ := I3.public_terminal_polynomial platform mapRow cloneRow self sp cpub hsp claims point c
    (by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent, show (0 : Fin 3).val = 0 from rfl] using cc) cpoint_mem
    clambda cchi ctheta cmu czc ca cw lanes coord 0
    (by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent] using eclaims) ecoord terminal hterminal
  obtain ⟨cfirst, efirst⟩ := I3.host_mask_array_1_polynomial platform digest fn commit claims cc0 (lanes 0) 0 eclaims0 c1 hc1
  obtain ⟨cmasks, emasks⟩ := I3.host_mask_array_2_polynomial platform digest fn commit claims cc0 (lanes 0) 0 eclaims0 masks hmasks
  have erow := I2.index_read claims 0#usize row hrow
  have crow : ∀ q ∈ row.val, PVQM31.CanonQM31 q := by simpa only [erow, show (0#usize).val = 0 from rfl] using cc0
  have cg := I1.array_index_preserves PVQM31.CanonQM31 row crow 27#usize g hg
  have eg : (lanes 0 27).eval 0 = PVQM31.absQM31 g := by
    rw [I2.index_read row 27#usize g hg, erow]
    exact eclaims0 27 (by decide)
  obtain ⟨cmask, emask⟩ := I3.selected_mask_polynomial platform c1 masks g point cfirst cmasks cg cpoint_mem
    (lanes 0) (fun i => lanes 0 (16 + i)) coord (lanes 0 27) 0
    (by simpa only [zero_add, I3.qm31_get_coherent, I3.qm31_array_get_coherent] using efirst)
    (by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent] using emasks)
    (by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent] using ecoord) eg mask hmask
  obtain ⟨cproduct, eproduct⟩ := I3.qm31_mul_polynomial eta terminal product ceta ct (C (PVQM31.absQM31 eta)) _ 0
    (by simp only [Polynomial.eval_C]) et hproduct
  obtain ⟨csubtotal, esubtotal⟩ := I3.qm31_add_polynomial mask product subtotal cmask cproduct _ _ 0 emask eproduct hsubtotal
  have cpa := I1.array_index_preserves PVQM31.CanonQM31 point cpoint_mem 8#usize a ha
  have cpb := I1.array_index_preserves PVQM31.CanonQM31 point cpoint_mem 9#usize b hb
  have epa : (coord 8).eval 0 = PVQM31.absQM31 a := by rw [I2.index_read point 8#usize a ha]; exact ecoord 8 (by decide)
  have epb : (coord 9).eval 0 = PVQM31.absQM31 b := by rw [I2.index_read point 9#usize b hb]; exact ecoord 9 (by decide)
  obtain ⟨ce, ee⟩ := I3.returned_total (I3.extra_polynomial platform coefficients cd a b cpa cpb (coord 8) (coord 9) 0 epa epb) hextra
  obtain ⟨co, eo⟩ := I3.qm31_add_polynomial subtotal extra out csubtotal ce _ _ 0 esubtotal ee hout
  refine ⟨ecapture, co, ?_⟩
  unfold hostEvalCompose
  exact eo

/-- Direct evaluation theorem for the new `closure_3` (R35 `MapRows35S7` variant). -/
theorem host_compose_eval_r35
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_core.field.QM31) (captureOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (platform : I1.PlatformWord64) (mapRow : I3.MapRows35S7) (cloneRow : I3.StdRangeCloneUsize19)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (cclaims : ∀ k < 3, ∀ l < 29, Pin3Fold.CanonQM31 (claims.val[k]!).val[l]!)
    (cpoint : ∀ j < 10, Pin3Fold.CanonQM31 point.val[j]!)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (success : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (self, c, eta, coefficients) (claims, point) = ok (.Ok out, captureOut)) :
    captureOut = (self, c, eta, coefficients) ∧ Pin3Fold.CanonQM31 out ∧
      Pin3Fold.absQM31 out = hostEvalCompose sp c eta coefficients
        (fun k l => Pin3Fold.absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun i => Pin3Fold.absQM31 point.val[i.val]!) := by
  obtain ⟨terminal, c1, masks, row, g, mask, product, subtotal, a, b, extra,
    hterminal, hc1, hmasks, hrow, hg, hmask, hproduct, hsubtotal, ha, hb, hextra, hout, ecapture⟩ :=
      I3.host_oracle_calls digest fn commit self c eta coefficients claims point out captureOut success
  let lanes : Nat → Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact := fun w l =>
    if hw : w < 3 then if hl : l < 29 then C (Pin3Fold.absQM31 (claims.val[w]!).val[l]!) else 0 else 0
  let coord : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact := fun i =>
    if hi : i < 10 then C (Pin3Fold.absQM31 point.val[i]!) else 0
  have cpoint_mem : ∀ q ∈ point.val, PVQM31.CanonQM31 q := mem_canon_of_idx point cpoint
  have cc : ∀ w : Fin 3, ∀ q ∈ (claims[w.val]!).val, PVQM31.CanonQM31 q := by
    intro w
    have hw : w.val < claims.val.length := by have hl : claims.val.length = 3 := claims.property; omega
    have heq : claims[w.val]! = claims.val[w.val]! := by
      simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
    rw [heq]
    exact mem_canon_of_idx _ (cclaims w.val w.isLt)
  have eclaims : ∀ w l, w < 3 → l < 29 → (lanes w l).eval 0 = PVQM31.absQM31 (claims[w]!)[l]! := by
    intro w l hw hl
    have hwl : w < claims.val.length := by have h : claims.val.length = 3 := claims.property; omega
    have hll : l < (claims.val[w]!).val.length := by have h : (claims.val[w]!).val.length = 29 := (claims.val[w]!).property; omega
    simp only [lanes, dif_pos hw, dif_pos hl, Polynomial.eval_C]
    rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hwl, Option.getD_some,
      List.getElem?_eq_getElem hll]
    rfl
  have ecoord : ∀ j, j < 10 → (coord j).eval 0 = PVQM31.absQM31 point[j]! := by
    intro j hj
    have hjl : j < point.val.length := by have h : point.val.length = 10 := point.property; omega
    simp only [coord, dif_pos hj, Polynomial.eval_C]
    rw [Array.getElem!_Nat_eq]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    rfl
  have cc0 : ∀ q ∈ (claims[0]!).val, PVQM31.CanonQM31 q := by
    simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent, show (0 : Fin 3).val = 0 from rfl] using cc ⟨0, by decide⟩
  have eclaims0 : ∀ j, j < 29 → (lanes 0 j).eval 0 = PVQM31.absQM31 (claims[0]!)[j]! :=
    fun j hj => by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent] using eclaims 0 j (by decide) hj
  obtain ⟨ct, et⟩ := I3.public_terminal_polynomial_r35 platform mapRow cloneRow self sp cpub hsp claims point c
    (by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent, show (0 : Fin 3).val = 0 from rfl] using cc) cpoint_mem
    clambda cchi ctheta cmu czc ca cw lanes coord 0
    (by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent] using eclaims) ecoord terminal hterminal
  obtain ⟨cfirst, efirst⟩ := I3.host_mask_array_1_polynomial platform digest fn commit claims cc0 (lanes 0) 0 eclaims0 c1 hc1
  obtain ⟨cmasks, emasks⟩ := I3.host_mask_array_2_polynomial platform digest fn commit claims cc0 (lanes 0) 0 eclaims0 masks hmasks
  have erow := I2.index_read claims 0#usize row hrow
  have crow : ∀ q ∈ row.val, PVQM31.CanonQM31 q := by simpa only [erow, show (0#usize).val = 0 from rfl] using cc0
  have cg := I1.array_index_preserves PVQM31.CanonQM31 row crow 27#usize g hg
  have eg : (lanes 0 27).eval 0 = PVQM31.absQM31 g := by
    rw [I2.index_read row 27#usize g hg, erow]
    exact eclaims0 27 (by decide)
  obtain ⟨cmask, emask⟩ := I3.selected_mask_polynomial platform c1 masks g point cfirst cmasks cg cpoint_mem
    (lanes 0) (fun i => lanes 0 (16 + i)) coord (lanes 0 27) 0
    (by simpa only [zero_add, I3.qm31_get_coherent, I3.qm31_array_get_coherent] using efirst)
    (by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent] using emasks)
    (by simpa only [I3.qm31_get_coherent, I3.qm31_array_get_coherent] using ecoord) eg mask hmask
  obtain ⟨cproduct, eproduct⟩ := I3.qm31_mul_polynomial eta terminal product ceta ct (C (PVQM31.absQM31 eta)) _ 0
    (by simp only [Polynomial.eval_C]) et hproduct
  obtain ⟨csubtotal, esubtotal⟩ := I3.qm31_add_polynomial mask product subtotal cmask cproduct _ _ 0 emask eproduct hsubtotal
  have cpa := I1.array_index_preserves PVQM31.CanonQM31 point cpoint_mem 8#usize a ha
  have cpb := I1.array_index_preserves PVQM31.CanonQM31 point cpoint_mem 9#usize b hb
  have epa : (coord 8).eval 0 = PVQM31.absQM31 a := by rw [I2.index_read point 8#usize a ha]; exact ecoord 8 (by decide)
  have epb : (coord 9).eval 0 = PVQM31.absQM31 b := by rw [I2.index_read point 9#usize b hb]; exact ecoord 9 (by decide)
  obtain ⟨ce, ee⟩ := I3.returned_total (I3.extra_polynomial platform coefficients cd a b cpa cpb (coord 8) (coord 9) 0 epa epb) hextra
  obtain ⟨co, eo⟩ := I3.qm31_add_polynomial subtotal extra out csubtotal ce _ _ 0 esubtotal ee hout
  refine ⟨ecapture, co, ?_⟩
  unfold hostEvalCompose
  exact eo

/-- Discharge of `ComposeSpecAt` for `closure_3` given per-call termination of `closure_3`. -/
theorem host_compose_spec_at
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64) (mapRow : I3.StdArrayMapPointwise19) (cloneRow : I3.StdRangeCloneUsize19)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (htotal : ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
      (point : Array aspis_core.field.QM31 10#usize),
      (∀ k < 3, ∀ l < 29, Pin3Fold.CanonQM31 (claims.val[k]!).val[l]!) →
      (∀ j < 10, Pin3Fold.CanonQM31 point.val[j]!) →
      ∃ out captureOut,
        host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
          (self, c, eta, coefficients) (claims, point) = ok (.Ok out, captureOut)) :
    ComposeSpecAt
      (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit)
      (self, c, eta, coefficients)
      (hostEvalCompose sp c eta coefficients) := by
  intro claims pt cclaims cpt
  obtain ⟨out, captureOut, hcall⟩ := htotal claims pt cclaims cpt
  obtain ⟨ecap, cout, eout⟩ := host_compose_eval digest fn commit self c eta coefficients claims pt out captureOut
    platform mapRow cloneRow sp cpub hsp cclaims cpt clambda cchi ctheta cmu czc ceta cd ca cw hcall
  subst ecap
  exact ⟨out, hcall, cout, eout⟩

#print axioms host_compose_eval
#print axioms host_compose_eval_r35
#print axioms host_compose_spec_at
end Pin3Redo
