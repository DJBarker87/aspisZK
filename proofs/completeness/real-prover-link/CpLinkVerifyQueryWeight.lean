import PlatformWord
import CpLinkVerifyFinalParts
import AspisFinalQuery

/-! # Cluster 5 Semantic Bridge (`query_weight_mle` → `query_weight_mle_pairs`)

Proves that on canonical `(p.rho, g.line_z, r)` with `g.start = 0` and
`22 ≤ g.line_z.val.length`:
- `ProverAspis.verifier.candidate.one_tx.query_weight_mle p g r = ok (.Ok q)` with `CanonQM31 q`, and
- `AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.query_weight_mle_pairs (trPrepared p) (trQueryGeometry g) (mapArray trQM31 r) = ok (.Ok (trQM31 q))`.

Discharges the `query_weight_mle` (direct 6-factor inner loop) vs
`query_weight_mle_pairs` (3-pair precomputed expansion) feature-flag difference
by transferring both to `AspisRefine.finalQueryProduct` via
`AspisRefine.final_query_weight_refines` and `AspisRefine.final_kby_*`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8
open scoped BigOperators

private theorem absQM31_inj_qw (x y : AspisX1.aspis_core.field.QM31)
    (hx : AspisRefine.CanonQM31 x) (hy : AspisRefine.CanonQM31 y)
    (heq : AspisRefine.absQM31 x = AspisRefine.absQM31 y) : x = y := by
  have h1 : AspisRefine.absCM31 x.c0 = AspisRefine.absCM31 y.c0 ∧
            AspisRefine.absCM31 x.c1 = AspisRefine.absCM31 y.c1 := by
    have h := congrArg (fun q => (q.re, q.im)) heq
    simpa [AspisRefine.absQM31] using h
  have h00 : AspisRefine.absM31 x.c0.a = AspisRefine.absM31 y.c0.a ∧
             AspisRefine.absM31 x.c0.b = AspisRefine.absM31 y.c0.b := by
    have h := congrArg (fun c => (c.re, c.im)) h1.1
    simpa [AspisRefine.absCM31] using h
  have h10 : AspisRefine.absM31 x.c1.a = AspisRefine.absM31 y.c1.a ∧
             AspisRefine.absM31 x.c1.b = AspisRefine.absM31 y.c1.b := by
    have h := congrArg (fun c => (c.re, c.im)) h1.2
    simpa [AspisRefine.absCM31] using h
  have e00 := AspisRefine.absM31_injective_on x.c0.a y.c0.a hx.1.1 hy.1.1 h00.1
  have e01 := AspisRefine.absM31_injective_on x.c0.b y.c0.b hx.1.2 hy.1.2 h00.2
  have e10 := AspisRefine.absM31_injective_on x.c1.a y.c1.a hx.2.1 hy.2.1 h10.1
  have e11 := AspisRefine.absM31_injective_on x.c1.b y.c1.b hx.2.2 hy.2.2 h10.2
  cases x with
  | mk xc0 xc1 =>
    cases y with
    | mk yc0 yc1 =>
      cases xc0; cases yc0; cases xc1; cases yc1
      simp only at e00 e01 e10 e11
      subst e00; subst e01; subst e10; subst e11
      rfl

private theorem pa_query_weight_inner_refines
    (r : Array ProverAspis.aspis_core.field.QM31 6#usize)
    (hr : HasCanon.canon r)
    (node0 : U32) (hn0 : PVQM31.CanonM31 node0) :
    ∃ prod : ProverAspis.aspis_core.field.QM31,
      ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0
        { start := 0#usize, «end» := 6#usize } r node0 ProverAspis.aspis_core.field.QM31.ONE = ok prod ∧
      PVQM31.CanonQM31 prod ∧
      AspisRefine.absQM31 (trQM31 prod) =
        AspisRefine.finalQueryProduct (mapArray trQM31 r) (AspisRefine.absM31 node0) := by
  have hget : ∀ (k : Nat) (hk : k < 6),
      Array.index_usize r (Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) =
        ok (r.val.getD k ProverAspis.aspis_core.field.QM31.ZERO) ∧
      PVQM31.CanonQM31 (r.val.getD k ProverAspis.aspis_core.field.QM31.ZERO) ∧
      trQM31 (r.val.getD k ProverAspis.aspis_core.field.QM31.ZERO) =
        AspisRefine.finalChallengeAt (mapArray trQM31 r) k := by
    intro k hk
    have hlen : r.val.length = 6 := r.property
    have hlt : k < r.val.length := by omega
    have hidx : (Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))).val = k :=
      PlatformWord.usize_ofNatCore_val k _
    have hsome : r.val[k]? = some r.val[k] := List.getElem?_eq_getElem hlt
    have hgetD : r.val.getD k ProverAspis.aspis_core.field.QM31.ZERO = r.val[k] := by
      simp [List.getD, hsome]
    refine ⟨?_, ?_, ?_⟩
    · unfold Array.index_usize
      have h1 : r[Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))]? = some r.val[k] := by
        change r.val[(Usize.ofNatCore k _).val]? = some r.val[k]; rw [hidx, hsome]
      rw [h1, hgetD]
    · rw [hgetD]; exact hr _ (List.getElem_mem hlt)
    · rw [hgetD]
      unfold AspisRefine.finalChallengeAt
      rw [mapArray_val, List.getD_eq_getElem?_getD, List.getElem?_map, hsome]
      rfl
  have hstep : ∀ (b : Nat) (hb : b < 6) (node : U32) (hnode : PVQM31.CanonM31 node)
      (prod : ProverAspis.aspis_core.field.QM31) (hprod : PVQM31.CanonQM31 prod),
      ∃ (node' : U32) (prod' : ProverAspis.aspis_core.field.QM31),
        ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0.body r
          { start := Usize.ofNatCore b (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)), «end» := 6#usize }
          node prod =
          ok (ControlFlow.cont (
            { start := Usize.ofNatCore (b + 1) (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)), «end» := 6#usize },
            node', prod')) ∧
        PVQM31.CanonM31 node' ∧
        AspisRefine.absM31 node' = 2 * (AspisRefine.absM31 node) ^ 2 - 1 ∧
        PVQM31.CanonQM31 prod' ∧
        AspisRefine.absQM31 (trQM31 prod') =
          (if b = 0 then (1 : AspisV8R15.ExactTowerBase.QM31Exact) else AspisRefine.absQM31 (trQM31 prod)) *
            (1 + AspisRefine.absQM31 (AspisRefine.finalChallengeAt (mapArray trQM31 r) b) *
              (algebraMap AspisV8R15.ExactTowerBase.M31Exact AspisV8R15.ExactTowerBase.QM31Exact (AspisRefine.absM31 node) - 1)) := by
    intro b hb node hnode prod hprod
    have hlt_b : (Usize.ofNatCore b (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))).val < (6#usize : Usize).val := by
      rw [PlatformWord.usize_ofNatCore_val]; exact hb
    obtain ⟨t, ht_val, hnext⟩ := PVQM31.usize_range_next_lt
      (Usize.ofNatCore b (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) 6#usize hlt_b
    have ht_eq : t = Usize.ofNatCore (b + 1) (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) := by
      apply UScalar.eq_of_val_eq
      rw [ht_val, PlatformWord.usize_ofNatCore_val, PlatformWord.usize_ofNatCore_val]
    rw [ht_eq] at hnext
    obtain ⟨hidx, hqc, hqtr⟩ := hget b hb
    set qb := r.val.getD b ProverAspis.aspis_core.field.QM31.ZERO
    obtain ⟨m, hm, hcm, hem⟩ := PVQM31.m31_sub_refines node ProverAspis.aspis_core.field.M31.ONE hnode PVQM31.m31_one_canon
    obtain ⟨q1, hq1, hcq1, heq1⟩ := PVQM31.qm31_mul_m31_refines qb m hqc hcm
    obtain ⟨fac, hfac, hcfac, hefac⟩ := PVQM31.qm31_add_refines ProverAspis.aspis_core.field.QM31.ONE q1 PVQM31.qm31_one_canon hcq1
    obtain ⟨m1, hm1, hcm1, hem1⟩ := PVQM31.m31_mul_refines node node hnode hnode
    obtain ⟨m2, hm2, hcm2, hem2⟩ := PVQM31.m31_double_refines m1 hcm1
    obtain ⟨node', hnode', hcnode', henode'⟩ := PVQM31.m31_sub_refines m2 ProverAspis.aspis_core.field.M31.ONE hcm2 PVQM31.m31_one_canon
    have hnode'_abs : AspisRefine.absM31 node' = 2 * (AspisRefine.absM31 node) ^ 2 - 1 := by
      change PVQM31.absM31 node' = 2 * (PVQM31.absM31 node) ^ 2 - 1
      rw [henode', hem2, hem1, PVQM31.absM31_one]; ring
    have hfac_abs : AspisRefine.absQM31 (trQM31 fac) =
        1 + AspisRefine.absQM31 (AspisRefine.finalChallengeAt (mapArray trQM31 r) b) *
          (algebraMap AspisV8R15.ExactTowerBase.M31Exact AspisV8R15.ExactTowerBase.QM31Exact (AspisRefine.absM31 node) - 1) := by
      rw [absQM31_tr, hefac, PVQM31.absQM31_one, heq1, hem, PVQM31.absM31_one, ← hqtr, absQM31_tr]
      simp only [map_sub, map_one]
      rfl
    have hbz : (Usize.ofNatCore b (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 0#usize) ↔ b = 0 := by
      constructor
      · intro h; have := congrArg UScalar.val h; rw [PlatformWord.usize_ofNatCore_val] at this; exact this
      · intro h; subst h; apply UScalar.eq_of_val_eq; rw [PlatformWord.usize_ofNatCore_val]; rfl
    by_cases hb0 : b = 0
    · refine ⟨node', fac, ?_, hcnode', hnode'_abs, hcfac, ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0.body
        have hif : Usize.ofNatCore b (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 0#usize :=
          hbz.mpr hb0
        rw [hnext, bind_ok]
        simp only [uncurry_apply_pair, hidx, hm, hq1, hfac, bind_ok]
        simp only [hif, ↓reduceIte, hm1, hm2, hnode', bind_ok]
      · simp only [hb0, ↓reduceIte, one_mul, hfac_abs]
    · obtain ⟨prod', hprod', hcprod', heprod'⟩ := PVQM31.qm31_mul_refines prod fac hprod hcfac
      refine ⟨node', prod', ?_, hcnode', hnode'_abs, hcprod', ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0.body
        have hif : ¬ (Usize.ofNatCore b (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 0#usize) :=
          fun hc => hb0 (hbz.mp hc)
        rw [hnext, bind_ok]
        simp only [uncurry_apply_pair, hidx, hm, hq1, hfac, hif, ↓reduceIte, hprod', hm1, hm2, hnode', bind_ok]
      · simp only [hb0, ↓reduceIte, absQM31_tr, heprod', ← absQM31_tr fac, hfac_abs]
  have hloop_step : ∀ (it : core.ops.range.Range Usize) (nd : U32) (pr : ProverAspis.aspis_core.field.QM31),
      ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0 it r nd pr =
      Aeneas.Std.bind (ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0.body r it nd pr)
        (fun cf => match cf with
          | .cont s' => ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0 s'.1 r s'.2.1 s'.2.2
          | .done out => ok out) := by
    intro it nd pr
    unfold ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0
    rw [loop]
    congr 1; funext cf
    cases cf <;> rfl
  obtain ⟨n1, p1, hs0, cn1, en1, cp1, ep1⟩ := hstep 0 (by omega) node0 hn0 ProverAspis.aspis_core.field.QM31.ONE PVQM31.qm31_one_canon
  obtain ⟨n2, p2, hs1, cn2, en2, cp2, ep2⟩ := hstep 1 (by omega) n1 cn1 p1 cp1
  obtain ⟨n3, p3, hs2, cn3, en3, cp3, ep3⟩ := hstep 2 (by omega) n2 cn2 p2 cp2
  obtain ⟨n4, p4, hs3, cn4, en4, cp4, ep4⟩ := hstep 3 (by omega) n3 cn3 p3 cp3
  obtain ⟨n5, p5, hs4, cn5, en5, cp5, ep5⟩ := hstep 4 (by omega) n4 cn4 p4 cp4
  obtain ⟨n6, p6, hs5, cn6, en6, cp6, ep6⟩ := hstep 5 (by omega) n5 cn5 p5 cp5
  have hdone : ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0.body r
      { start := Usize.ofNatCore 6 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)), «end» := 6#usize }
      n6 p6 = ok (ControlFlow.done p6) := by
    unfold ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0_loop0.body
    have hge := PVQM31.usize_range_next_ge
      (Usize.ofNatCore 6 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) 6#usize
      (by rw [PlatformWord.usize_ofNatCore_val]; exact Nat.le_refl 6)
    rw [hge, bind_ok]
    rfl
  have hu0 : Usize.ofNatCore 0 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 0#usize := by
    apply UScalar.eq_of_val_eq; rw [PlatformWord.usize_ofNatCore_val]; rfl
  refine ⟨p6, ?_, cp6, ?_⟩
  · rw [← hu0]
    rw [hloop_step, hs0, bind_ok]; dsimp only
    rw [hloop_step, hs1, bind_ok]; dsimp only
    rw [hloop_step, hs2, bind_ok]; dsimp only
    rw [hloop_step, hs3, bind_ok]; dsimp only
    rw [hloop_step, hs4, bind_ok]; dsimp only
    rw [hloop_step, hs5, bind_ok]; dsimp only
    rw [hloop_step, hdone, bind_ok]
  · unfold AspisRefine.finalQueryProduct
    rw [AspisRefine.final_challenge_values]
    simp only [AspisRefine.finalQueryFactors, List.map, List.zipWith, List.prod_cons,
      List.prod_nil, mul_one]
    simp only [↓reduceIte, one_mul] at ep1
    simp only [if_neg (by decide : (5 : Nat) ≠ 0), if_neg (by decide : (4 : Nat) ≠ 0),
      if_neg (by decide : (3 : Nat) ≠ 0), if_neg (by decide : (2 : Nat) ≠ 0),
      if_neg (by decide : (1 : Nat) ≠ 0)] at ep2 ep3 ep4 ep5 ep6
    rw [ep6, ep5, ep4, ep3, ep2, ep1]
    have hd0 : AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) 0 = AspisRefine.absM31 node0 := rfl
    have hd1 : AspisRefine.absM31 n1 = AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) 1 := en1
    have hd2 : AspisRefine.absM31 n2 = AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) 2 := by
      rw [en2, hd1]; rfl
    have hd3 : AspisRefine.absM31 n3 = AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) 3 := by
      rw [en3, hd2]; rfl
    have hd4 : AspisRefine.absM31 n4 = AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) 4 := by
      rw [en4, hd3]; rfl
    have hd5 : AspisRefine.absM31 n5 = AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) 5 := by
      rw [en5, hd4]; rfl
    rw [hd1, hd2, hd3, hd4, hd5]
    simp only [hd0, mul_assoc]

/-- **Cluster 5 Semantic Bridge**: on canonical `(p.rho, g.line_z, r)` with
`g.start = 0` and `22 ≤ g.line_z.val.length`, `ProverAspis...query_weight_mle`
returns `ok (.Ok q)` with `CanonQM31 q` AND `AspisX1...query_weight_mle_pairs`
returns `ok (.Ok (trQM31 q))`. -/
theorem pa_query_weight_mle_eq_x1
    (p : ProverAspis.verifier.Prepared)
    (g : ProverAspis.verifier.QueryGeometry)
    (r : Array ProverAspis.aspis_core.field.QM31 6#usize)
    (gs : g.start = 0#usize) (gl : 22 ≤ g.line_z.val.length)
    (cg : ∀ j : Fin 22, PVQM31.CanonM31 (g.line_z.val.getD j.val ProverAspis.aspis_core.field.M31.ZERO))
    (hr : HasCanon.canon r) (hrho : PVQM31.CanonQM31 p.rho) :
    ∃ q : ProverAspis.aspis_core.field.QM31,
      ProverAspis.verifier.candidate.one_tx.query_weight_mle p g r = ok (.Ok q) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.query_weight_mle_pairs
        (trPrepared p) (trQueryGeometry g) (HasTr.tr r) = ok (.Ok (trQM31 q)) ∧
      PVQM31.CanonQM31 q := by
  have hM0 : ProverAspis.aspis_core.field.M31.ZERO = AspisX1.aspis_core.field.M31.ZERO := by
    unfold ProverAspis.aspis_core.field.M31.ZERO AspisX1.aspis_core.field.M31.ZERO; rfl
  have hQ_pa : ProverAspis.compact.QUERIES = 22#usize := by
    unfold ProverAspis.compact.QUERIES; rfl
  have hcr_x1 : ∀ k : Fin 6, AspisRefine.CanonQM31 (AspisRefine.finalChallengeAt (mapArray trQM31 r) k.val) := by
    intro k
    have hlt : k.val < r.val.length := by rw [r.property]; exact k.isLt
    unfold AspisRefine.finalChallengeAt
    rw [mapArray_val, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
    exact canonQM31_tr _ (hr _ (List.getElem_mem hlt))
  obtain ⟨z_x1, hz_x1, cz_x1, ez_x1⟩ :=
    AspisRefine.final_query_weight_refines (trPrepared p) (trQueryGeometry g) (mapArray trQM31 r)
      gs gl (fun j => by rw [← hM0]; exact cg j) hcr_x1 (canonQM31_tr p.rho hrho)
  have hloop_step : ∀ (it : core.ops.range.Range Usize) (d : ProverAspis.fast_pairing.KbyKDot)
      (pw : ProverAspis.aspis_core.field.QM31),
      ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0 it p g r d pw =
      Aeneas.Std.bind (ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0.body p g r it d pw)
        (fun cf => match cf with
          | .cont (it', d', pw') => ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0 it' p g r d' pw'
          | .done out => ok out) := by
    intro it d pw
    unfold ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0
    rw [loop]
    congr 1; funext cf
    cases cf <;> rfl
  have hinv : ∀ (k : Nat) (hk : k ≤ 22),
      ∀ (d : ProverAspis.fast_pairing.KbyKDot) (pw : ProverAspis.aspis_core.field.QM31),
        AspisRefine.finalKDotBound (trKbyKDot d) →
        d.count.val = k →
        AspisRefine.finalAbsDot (trKbyKDot d).dot =
          ∑ j ∈ Finset.range k, AspisRefine.absQM31 (trQM31 p.rho) ^ j *
            AspisRefine.finalQueryProduct (mapArray trQM31 r)
              (2 * (AspisRefine.absM31 (g.line_z.val.getD j ProverAspis.aspis_core.field.M31.ZERO)) ^ 2 - 1) →
        PVQM31.CanonQM31 pw →
        AspisRefine.absQM31 (trQM31 pw) = AspisRefine.absQM31 (trQM31 p.rho) ^ k →
        ∃ q : ProverAspis.aspis_core.field.QM31,
          ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0
            { start := Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)),
              «end» := ProverAspis.compact.QUERIES } p g r d pw = ok (.Ok q) ∧
          PVQM31.CanonQM31 q ∧
          AspisRefine.absQM31 (trQM31 q) =
            ∑ j ∈ Finset.range 22, AspisRefine.absQM31 (trQM31 p.rho) ^ j *
              AspisRefine.finalQueryProduct (mapArray trQM31 r)
                (2 * (AspisRefine.absM31 (g.line_z.val.getD j ProverAspis.aspis_core.field.M31.ZERO)) ^ 2 - 1) := by
    intro k hk
    induction hrem : 22 - k generalizing k with
    | zero =>
      have hkeq : k = 22 := by omega
      subst hkeq
      intro d pw hbd hcnt hsum _ _
      obtain ⟨qx, hqx, cqx, eqx⟩ := AspisRefine.final_kby_finish_refines (trKbyKDot d) hbd
      have hfin_pa : ∃ q : ProverAspis.aspis_core.field.QM31,
          ProverAspis.fast_pairing.KbyKDot.finish d = ok q ∧ trQM31 q = qx := by
        unfold AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.finish at hqx
        obtain ⟨qarr, hqarr_x1, hqm_x1⟩ := ok_of_bind_ok_l hqx
        have hqarr_pa : ProverAspis.fast_pairing.canonical.Dot.finish d.dot = ok qarr := by
          rw [← pa_fast_dot_finish_eq_x1]; exact hqarr_x1
        unfold AspisX1.aspis_r1_cost_probe.fast_pairing.qm31_of
          AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.limbs at hqm_x1
        obtain ⟨a, ha, hqm_x1⟩ := ok_of_bind_ok_l hqm_x1
        obtain ⟨a1, ha1, hqm_x1⟩ := ok_of_bind_ok_l hqm_x1
        obtain ⟨b, hb, hqm_x1⟩ := ok_of_bind_ok_l hqm_x1
        obtain ⟨c, hc, hqm_x1⟩ := ok_of_bind_ok_l hqm_x1
        obtain ⟨d0, hd0, hqm_x1⟩ := ok_of_bind_ok_l hqm_x1
        have hqxeq := ok_inj_l hqm_x1
        refine ⟨⟨⟨a1, b⟩, ⟨c, d0⟩⟩, ?_, hqxeq⟩
        unfold ProverAspis.fast_pairing.KbyKDot.finish
          ProverAspis.fast_pairing.qm31_of ProverAspis.fast_pairing.canonical.Q.limbs
        rw [hqarr_pa, bind_ok, ha, bind_ok, ha1, bind_ok, hb, bind_ok, hc, bind_ok, hd0, bind_ok]
      obtain ⟨q, hq_fin, hq_tr⟩ := hfin_pa
      refine ⟨q, ?_, ?_, ?_⟩
      · rw [hloop_step]
        unfold ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0.body
        rw [hQ_pa]
        have hge := PVQM31.usize_range_next_ge
          (Usize.ofNatCore 22 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) 22#usize
          (by rw [PlatformWord.usize_ofNatCore_val]; exact Nat.le_refl 22)
        rw [hge, bind_ok]
        change Aeneas.Std.bind (Aeneas.Std.bind (ProverAspis.fast_pairing.KbyKDot.finish d)
          (fun q => ok (ControlFlow.done (core.result.Result.Ok q)))) _ = ok (core.result.Result.Ok q)
        rw [hq_fin, bind_ok, bind_ok]
      · rw [← hq_tr] at cqx
        exact ⟨⟨cqx.1.1, cqx.1.2⟩, ⟨cqx.2.1, cqx.2.2⟩⟩
      · rw [hq_tr, eqx, hsum]
    | succ rem' ih =>
      have hk_lt : k < 22 := by omega
      intro d pw hbd hcnt hsum hcpw hepw
      have hlt_k : (Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))).val < (22#usize : Usize).val := by
        rw [PlatformWord.usize_ofNatCore_val]; exact hk_lt
      obtain ⟨tk, htk_val, hnext⟩ := PVQM31.usize_range_next_lt
        (Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) 22#usize hlt_k
      have htk_eq : tk = Usize.ofNatCore (k + 1) (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) := by
        apply UScalar.eq_of_val_eq
        rw [htk_val, PlatformWord.usize_ofNatCore_val, PlatformWord.usize_ofNatCore_val]
      rw [htk_eq] at hnext
      have hsub : Std.Usize.wrapping_sub
          (Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) g.start =
          Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) := by
        rw [gs]
        apply UScalar.eq_of_val_eq
        change ((Usize.ofNatCore k _).bv - 0#_).toNat = _
        rw [BitVec.sub_zero]; rfl
      have hz_lt : k < g.line_z.val.length := by omega
      set zk := g.line_z.val.getD k ProverAspis.aspis_core.field.M31.ZERO
      have hzk_c : PVQM31.CanonM31 zk := cg ⟨k, hk_lt⟩
      have hvec_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ProverAspis.aspis_core.field.M31)
          g.line_z (Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) = ok zk := by
        unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
        dsimp only
        unfold core.slice.index.Usize.index Slice.index_usize
        have h1 : (g.line_z.slice)[Usize.ofNatCore k (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))]? =
            some g.line_z.val[k] := by
          change g.line_z.val[(Usize.ofNatCore k _).val]? = some g.line_z.val[k]
          rw [PlatformWord.usize_ofNatCore_val, List.getElem?_eq_getElem hz_lt]
        have h2 : zk = g.line_z.val[k] := by
          simp [zk, List.getD, List.getElem?_eq_getElem hz_lt]
        simp only [Aeneas.Std.lift, bind_ok, h1, h2]
      obtain ⟨m, hm, hcm, hem⟩ := PVQM31.m31_mul_refines zk zk hzk_c hzk_c
      obtain ⟨m1, hm1, hcm1, hem1⟩ := PVQM31.m31_double_refines m hcm
      obtain ⟨node, hnode, hcnode, henode⟩ := PVQM31.m31_sub_refines m1 ProverAspis.aspis_core.field.M31.ONE hcm1 PVQM31.m31_one_canon
      have hnode_abs : AspisRefine.absM31 node = 2 * (AspisRefine.absM31 zk) ^ 2 - 1 := by
        change PVQM31.absM31 node = 2 * (PVQM31.absM31 zk) ^ 2 - 1
        rw [henode, hem1, hem, PVQM31.absM31_one]; ring
      obtain ⟨prod, hprod, hcprod, heprod⟩ := pa_query_weight_inner_refines r hr node hcnode
      obtain ⟨d1x, hd1x, hcnt1, hbd1, hsum1⟩ :=
        AspisRefine.final_kby_push_refines (trKbyKDot d) (trQM31 pw) (trQM31 prod) hbd
          (by change d.count.val < 4096; omega) (canonQM31_tr pw hcpw) (canonQM31_tr prod hcprod)
      -- Push on PA and equate via `pa_kby_push_lift`.
      have hpush_pa : ∃ d1 : ProverAspis.fast_pairing.KbyKDot,
          ProverAspis.fast_pairing.KbyKDot.push d pw prod = ok (.Ok (), d1) ∧
          trKbyKDot d1 = d1x := by
        have hge_f : ¬ (d.count ≥ ProverAspis.fast_pairing.MAX_TERMS) := by
          unfold ProverAspis.fast_pairing.MAX_TERMS; change ¬ (4096 ≤ d.count.val); omega
        have hch1 : ProverAspis.fast_pairing.checked_q pw =
            ok (.Ok (Array.make 4#usize [pw.c0.a, pw.c0.b, pw.c1.a, pw.c1.b])) := by
          rw [pa_fast_pairing_checked_q_eq_x1]
          exact AspisRefine.final_dot_checked (trQM31 pw) (canonQM31_tr pw hcpw)
        have hch2 : ProverAspis.fast_pairing.checked_q prod =
            ok (.Ok (Array.make 4#usize [prod.c0.a, prod.c0.b, prod.c1.a, prod.c1.b])) := by
          rw [pa_fast_pairing_checked_q_eq_x1]
          exact AspisRefine.final_dot_checked (trQM31 prod) (canonQM31_tr prod hcprod)
        -- Extract `dot1` from `PA.Dot.push` by running the 4-step loop from `hd1x`.
        have hdot_push : ∃ dot1 : ProverAspis.fast_pairing.canonical.Dot,
            ProverAspis.fast_pairing.canonical.Dot.push d.dot
              (Array.make 4#usize [pw.c0.a, pw.c0.b, pw.c1.a, pw.c1.b])
              (Array.make 4#usize [prod.c0.a, prod.c0.b, prod.c1.a, prod.c1.b]) = ok dot1 := by
          unfold AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.push at hd1x
          have hge_fx : ¬ ((trKbyKDot d).count ≥ AspisX1.aspis_r1_cost_probe.fast_pairing.MAX_TERMS) := by
            rw [← pa_fast_pairing_MAX_TERMS_eq_x1]; exact hge_f
          rw [← pa_fast_pairing_checked_q_eq_x1, hch1, ← pa_fast_pairing_checked_q_eq_x1, hch2] at hd1x
          simp only [hge_fx, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at hd1x
          obtain ⟨dot1x, hdot1x, _⟩ := ok_of_bind_ok_l hd1x
          unfold AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push at hdot1x
          rw [← pa_fast_pairing_raw_eq_x1] at hdot1x
          obtain ⟨raw, hraw, hpl⟩ := ok_of_bind_ok_l hdot1x
          have hrev : ∀ (st : core.ops.range.Range Usize × AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot)
              (res : AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot),
              AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop st.1 st.2 raw = ok res →
              ProverAspis.fast_pairing.canonical.Dot.push_loop st.1 ⟨st.2.sums⟩ raw = ok ⟨res.sums⟩ := by
            let Q : (core.ops.range.Range Usize × AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot) →
                AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot → Prop :=
              fun st res => ProverAspis.fast_pairing.canonical.Dot.push_loop st.1 ⟨st.2.sums⟩ raw = ok ⟨res.sums⟩
            have hfix : ∀ st res,
                Aeneas.Std.loop (fun (it1, s1) =>
                  AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop.body raw it1 s1) st = ok res →
                Q st res := by
              apply Aeneas.Std.loop.fixpoint_induct (motive := fun f => ∀ st res, f st = ok res → Q st res)
              · exact itree_admissible_ok Q
              · intro f ih ⟨it1, s1⟩ res hstep
                obtain ⟨cf, hcf, hrest⟩ := ok_of_bind_ok_l hstep
                unfold AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop.body at hcf
                obtain ⟨⟨o, it2⟩, hnext', hcf⟩ := ok_of_bind_ok_l hcf
                have hstep_pa : ProverAspis.fast_pairing.canonical.Dot.push_loop it1 ⟨s1.sums⟩ raw =
                    Aeneas.Std.bind (ProverAspis.fast_pairing.canonical.Dot.push_loop.body raw it1 ⟨s1.sums⟩)
                      (fun cf' => match cf' with
                        | .cont (it', d') => ProverAspis.fast_pairing.canonical.Dot.push_loop it' d' raw
                        | .done r' => ok r') := by
                  unfold ProverAspis.fast_pairing.canonical.Dot.push_loop
                  rw [loop]
                  congr 1; funext cf'
                  cases cf' <;> rfl
                change ProverAspis.fast_pairing.canonical.Dot.push_loop it1 ⟨s1.sums⟩ raw = ok ⟨res.sums⟩
                rw [hstep_pa]
                unfold ProverAspis.fast_pairing.canonical.Dot.push_loop.body
                rw [hnext', bind_ok]
                cases o with
                | none =>
                  have hcf_eq : ControlFlow.done s1 = cf := ok_inj_l hcf
                  subst hcf_eq
                  have hreq : s1 = res := ok_inj_l hrest
                  subst hreq
                  change Aeneas.Std.bind (ok (ControlFlow.done (⟨s1.sums⟩ : ProverAspis.fast_pairing.canonical.Dot))) _ =
                    ok (⟨s1.sums⟩ : ProverAspis.fast_pairing.canonical.Dot)
                  rw [bind_ok]
                | some j =>
                  obtain ⟨i, hi, hcf⟩ := ok_of_bind_ok_l hcf
                  obtain ⟨i1, hi1, hcf⟩ := ok_of_bind_ok_l hcf
                  simp only [Aeneas.Std.lift, bind_ok, ← pa_fast_pairing_P_eq_x1] at hcf
                  obtain ⟨a, ha, hcf⟩ := ok_of_bind_ok_l hcf
                  have hcf_eq : ControlFlow.cont (it2, ⟨a⟩) = cf := ok_inj_l hcf
                  subst hcf_eq
                  change Aeneas.Std.bind (do
                    let i_ ← Array.index_usize s1.sums j
                    let i1_ ← Array.index_usize raw j
                    let i2_ ← lift (core.convert.num.FromU64U32.from ProverAspis.fast_pairing.canonical.P)
                    let i3_ ← lift (i1_ &&& i2_)
                    let i4_ ← lift (Std.U64.wrapping_shr i1_ 31#u32)
                    let i5_ ← lift (core.num.U64.wrapping_add i3_ i4_)
                    let i6_ ← lift (core.num.U64.wrapping_add i_ i5_)
                    let a_ ← Array.update s1.sums j i6_
                    ok (ControlFlow.cont (it2, (⟨a_⟩ : ProverAspis.fast_pairing.canonical.Dot)))) _ =
                    ok (⟨res.sums⟩ : ProverAspis.fast_pairing.canonical.Dot)
                  simp only [hi, hi1, Aeneas.Std.lift, ha, bind_ok]
                  exact ih (it2, ⟨a⟩) res hrest
            intro st res h
            exact hfix st res h
          refine ⟨⟨dot1x.sums⟩, ?_⟩
          unfold ProverAspis.fast_pairing.canonical.Dot.push
          rw [hraw, bind_ok]
          exact hrev ({ start := 0#usize, «end» := 4#usize }, trFastDot d.dot) dot1x hpl
        obtain ⟨dot1, hdot1⟩ := hdot_push
        let d1 : ProverAspis.fast_pairing.KbyKDot := ⟨dot1, Std.Usize.wrapping_add d.count 1#usize⟩
        have hpa : ProverAspis.fast_pairing.KbyKDot.push d pw prod = ok (.Ok (), d1) := by
          unfold ProverAspis.fast_pairing.KbyKDot.push
          simp only [hge_f, ↓reduceIte, hch1, hch2, core.result.Result.Insts.CoreOpsTry.branch,
            hdot1, Aeneas.Std.lift, bind_ok]
          rfl
        have htr : trKbyKDot d1 = d1x := by
          have ⟨h1, _⟩ := pa_kby_push_lift d pw prod (.Ok (), d1) hpa
          have hpair := ok_inj_l (h1.symm.trans hd1x)
          exact congrArg Prod.snd hpair
        exact ⟨d1, hpa, htr⟩
      obtain ⟨d1, hd1_pa, hd1_tr⟩ := hpush_pa
      obtain ⟨pw1, hpw1, hcpw1, hepw1⟩ := PVQM31.qm31_mul_refines pw p.rho hcpw hrho
      have hepw1' : AspisRefine.absQM31 (trQM31 pw1) = AspisRefine.absQM31 (trQM31 p.rho) ^ (k + 1) := by
        rw [absQM31_tr, hepw1, ← absQM31_tr pw, ← absQM31_tr p.rho, hepw, pow_succ]
      have hcnt1' : d1.count.val = k + 1 := by
        have h1 : (trKbyKDot d1).count.val = d.count.val + 1 := by rw [hd1_tr]; exact hcnt1
        change d1.count.val = d.count.val + 1 at h1
        omega
      have hsum1' : AspisRefine.finalAbsDot (trKbyKDot d1).dot =
          ∑ j ∈ Finset.range (k + 1), AspisRefine.absQM31 (trQM31 p.rho) ^ j *
            AspisRefine.finalQueryProduct (mapArray trQM31 r)
              (2 * (AspisRefine.absM31 (g.line_z.val.getD j ProverAspis.aspis_core.field.M31.ZERO)) ^ 2 - 1) := by
        rw [hd1_tr, hsum1, Finset.sum_range_succ, hsum, hepw, heprod, hnode_abs]
      have hbd1' : AspisRefine.finalKDotBound (trKbyKDot d1) := by rw [hd1_tr]; exact hbd1
      obtain ⟨q, hq_loop, hcq, heq⟩ := ih (k + 1) (by omega) (by omega) d1 pw1 hbd1' hcnt1' hsum1' hcpw1 hepw1'
      refine ⟨q, ?_, hcq, heq⟩
      rw [hloop_step]
      unfold ProverAspis.verifier.candidate.one_tx.query_weight_mle_loop0.body
      rw [hQ_pa, hnext, bind_ok]
      simp only [uncurry_apply_pair, Aeneas.Std.lift, hsub, hvec_idx, hm, hm1, hnode, hprod, hd1_pa,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hpw1, bind_ok]
      rw [← hQ_pa]
      exact hq_loop
  obtain ⟨d0x, hd0x, hbd0x, hcnt0x, hsum0x⟩ := AspisRefine.final_kby_new
  let d0 : ProverAspis.fast_pairing.KbyKDot := ⟨⟨Array.repeat 4#usize 0#u64⟩, 0#usize⟩
  have hd0 : ProverAspis.fast_pairing.KbyKDot.new = ok d0 := by
    unfold ProverAspis.fast_pairing.KbyKDot.new ProverAspis.fast_pairing.canonical.Dot.new
    simp only [bind_ok]; rfl
  have hd0_tr : trKbyKDot d0 = d0x := by
    have ⟨h1, _⟩ := pa_kby_new_lift d0 hd0
    exact ok_inj_l (h1.symm.trans hd0x)
  have hcnt0 : d0.count.val = 0 := rfl
  have hsum0 : AspisRefine.finalAbsDot (trKbyKDot d0).dot =
      ∑ j ∈ Finset.range 0, AspisRefine.absQM31 (trQM31 p.rho) ^ j *
        AspisRefine.finalQueryProduct (mapArray trQM31 r)
          (2 * (AspisRefine.absM31 (g.line_z.val.getD j ProverAspis.aspis_core.field.M31.ZERO)) ^ 2 - 1) := by
    rw [hd0_tr, hsum0x, Finset.sum_range_zero]
  obtain ⟨q, hq_loop, hcq, heq⟩ := hinv 0 (by omega) d0 ProverAspis.aspis_core.field.QM31.ONE
    (by rw [hd0_tr]; exact hbd0x) hcnt0 hsum0 PVQM31.qm31_one_canon
    (by rw [trQM31_one, AspisRefine.absQM31_one, pow_zero])
  have hu0 : Usize.ofNatCore 0 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 0#usize := by
    apply UScalar.eq_of_val_eq; rw [PlatformWord.usize_ofNatCore_val]; rfl
  rw [hu0] at hq_loop
  have hq_pa : ProverAspis.verifier.candidate.one_tx.query_weight_mle p g r = ok (.Ok q) := by
    unfold ProverAspis.verifier.candidate.one_tx.query_weight_mle
    rw [hd0, bind_ok, hq_loop]
  have hq_eq_z : trQM31 q = z_x1 := by
    apply absQM31_inj_qw (trQM31 q) z_x1 (canonQM31_tr q hcq) cz_x1
    rw [heq, ez_x1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM0]
    rfl
  rw [← hq_eq_z] at hz_x1
  exact ⟨q, hq_pa, hz_x1, hcq⟩

#print axioms pa_query_weight_mle_eq_x1

end CpLink.VerifyBridge
