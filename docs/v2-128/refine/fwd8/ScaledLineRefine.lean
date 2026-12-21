import fwd8.OrderedScaled
import fwd8.DecoderBridge
import TopForward

/-!
# Scaled Scan-Ordered Line, Query-Weight, and Final-Product Refinement (`fwd8.ScaledLineRefine`)

Replaces the unscaled / `QueryOrderAligned`-dependent endpoints of `LineSumsRefine.lean`,
`LineEndpoint.lean`, `QueryWeightRefine.lean`, and `TopForward.lean` with concrete proofs at
`v2Geometry` and `v2ScaledLayout` in exact verifier scan order `ord := r.lines`:

1. `scaled_ordered_line_endpoint`: proves BOTH
   `(orderedResidual r.lines (left v2Geometry m (scaledFill v2ScaledLayout T₀ leaves) w)).eval (rho v2Geometry m w) = 0`
   and
   `readG r.claims 1 = orderedQueryClaim v2Geometry m (scaledFill v2ScaledLayout T₀ leaves) w r.lines`
   without `GeometryLineMatch`, `LayoutOpeningMatch` or `QueryOrderAligned` hypotheses.
2. `scaled_ordered_query_weight`: proves `CanonF v.q` and exact equality between
   `Cube.evaluate 6 (orderedQuery v2Geometry (Payment.completeAir pay.toStatement v2Geometry) m w r.lines) (lastPoint v2Geometry m w)`
   and `algebraMap F G (absF v.q)` using `v2Geometry_queryBasisMatch` (no `QueryOrderAligned` hypothesis).
3. `orderedLastWeight_eval_split`: splits `orderedLastWeight` evaluation into `folded` plus
   `D.e (w .finalBatch) * orderedQuery`.
4. `scaled_ordered_product_endpoint`: proves the final sumcheck equation for `orderedLastWeight`
   at `(v2Geometry, v2ScaledLayout)` in exact scan order `r.lines`, using `ExactReservations`
   (`64#usize` and `60#usize` only) and `StdBoundary`.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

local notation "m" => Record.excluded

theorem orderedResidual_eval_eq (ord : Fin 21 → Line₁) (v : Line₁ → G) (x : G) :
    (orderedResidual ord v).eval x = ∑ i : Fin 21, v (ord i) * x ^ i.val := by
  rw [orderedResidual, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.eval_monomial]

theorem rho_powers_of_coin {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : Source H pub o b s ks r) {w : Coins v2Geometry m}
    (hres : w .residual = absF r.p.rho) :
    ∀ j < 21, ∃ wj, r.w.val[j]? = some wj ∧ CanonF wj ∧
      absF wj = (absF r.p.rho) ^ j ∧
      algebraMap F G (absF wj) = (rho v2Geometry m w) ^ j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ew, _⟩ := src.rel
  obtain ⟨out, eout, hspec⟩ := powers_f_refines (N := 21#usize) (by decide) r.p.rho src.coins.2.1
  rw [ew, Result.ok.injEq] at eout
  subst out
  intro j hj
  obtain ⟨wj, hwj, cwj, vwj⟩ := hspec j hj
  refine ⟨wj, hwj, cwj, vwj, ?_⟩
  rw [vwj, map_pow]
  change (algebraMap F G (absF r.p.rho)) ^ j = (v2Geometry.e (w .residual)) ^ j
  rw [v2Geometry_e_eq, hres]

/-- Scaled scan-ordered line-endpoint theorem at `(v2Geometry, v2ScaledLayout)`:
eliminates `GeometryLineMatch`, `LayoutOpeningMatch`, and `QueryOrderAligned`. -/
theorem scaled_ordered_line_endpoint {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : Source H pub o b s ks r)
    (T₀ : Messages M F G) (leaves : Leaves Bytes) (w : Coins v2Geometry m)
    (hleaves : LeavesAt (bytes b.val) r.lines leaves)
    (haff : ∀ j : Fin 29, ∃ z, r.g.val[j.val + 1]? = some z ∧ CanonG z ∧
      (w .affineBatch : Coeff G) j = absG z)
    (hfold₀ : (w .fold₀ : G) = absG r.u)
    (hfold₁ : (w .fold₁ : G) = absG r.v)
    (hres : w .residual = absF r.p.rho) :
    let T := scaledFill v2ScaledLayout T₀ leaves
    (orderedResidual r.lines (left v2Geometry m T w)).eval (rho v2Geometry m w) = 0 ∧
    readG r.claims 1 = orderedQueryClaim v2Geometry m T w r.lines := by
  intro T
  obtain ⟨_, openings, proj, joint, lhs, _, _, _, _, _, _, _, _, _, _, op, pr, jo, run, _⟩ := src.rel
  obtain ⟨_, _, x, y, lo, hi, ex, ey, el, eh, cx, eq, cy⟩ := line_cubic src.coins.2.2.1 run
  have eu : x = r.u := by simp [Array.index_usize, src.pair] at ex; exact ex.symm
  have ev : y = r.v := by simp [Array.index_usize, src.pair] at ey; exact ey.symm
  rw [eu] at cx
  rw [ev] at cy
  have cu := src.coins.2.2.1 r.u (by simp [src.pair])
  -- Extract opening-section slice bytes and word canonicality
  have hlenB : b.val.length = 65372 := by have h := src.wire.1.1; rwa [bytes_length] at h
  obtain ⟨op', eop', hop_bytes0⟩ := leaf_slice b 12952#usize 32440#usize (by decide) (by simp [hlenB])
  unfold sectionAt at op
  rw [op, Result.ok.injEq] at eop'
  subst op'
  have hop_bytes : bytes openings.val = slice (bytes b.val) 12952 19488 := by
    simpa only [UScalar.ofNatCore_val_eq] using hop_bytes0
  have hop_len : openings.val.length = 19488 := by
    have h := congrArg List.length hop_bytes
    simp only [bytes_length, slice, List.length_take, List.length_drop, hlenB] at h
    omega
  have hok_c12 : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val) 672) 672 := by
    intro i
    have h := (src.wire.1.2.2 i.val i.isLt).1
    rwa [hop_bytes, slice, slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 672 ≤ 19488 - 928 * i.val by omega)]
  have hok_fold : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val + 736) 160) 160 := by
    intro i
    have h := (src.wire.1.2.2 i.val i.isLt).2
    rwa [hop_bytes, slice, slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 160 ≤ 19488 - (928 * i.val + 736) by omega), ← Nat.add_assoc]
  have hgv : GeoValues (bytes b.val) r.lines r.geo := (source_geometry src).1
  have hpow := rho_powers_of_coin src hres
  have hw_c : ∀ i < 21, ∃ wi, r.w.val[i]? = some wi ∧ CanonF wi := fun i hi => by
    obtain ⟨wi, hwi, cwi, _, _⟩ := hpow i hi; exact ⟨wi, hwi, cwi⟩
  -- Unify projected_f5, joint_base_g, and line_sums_half_g
  obtain ⟨proj', eproj', hcirc, hline⟩ := projected_f5_refines (bytes b.val) r.lines r.w hw_c r.geo hgv
  rw [pr, Result.ok.injEq, core.result.Result.Ok.injEq] at eproj'
  subst proj'
  have hcircle_c : ∀ k < 4, ∃ ck, proj.circle.val[k]? = some ck ∧
      ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q := by
    intro k hk
    obtain ⟨_, _, _, _, _, r0, r1, r2, r3, _, hr0, _, hr1, _, hr2, _, hr3, _⟩ := hcirc 0 (by decide)
    match k with
    | 0 =>
      refine ⟨r0, hr0, fun i hi => ?_⟩
      obtain ⟨_, c0, _, _, _, r0', _, _, _, _, hr0', hc0, _, _, _, _, _, _, cc0, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr0.symm.trans hr0'); subst e; exact ⟨c0, hc0, cc0⟩
    | 1 =>
      refine ⟨r1, hr1, fun i hi => ?_⟩
      obtain ⟨_, _, c1, _, _, _, r1', _, _, _, _, _, hr1', hc1, _, _, _, _, _, cc1, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr1.symm.trans hr1'); subst e; exact ⟨c1, hc1, cc1⟩
    | 2 =>
      refine ⟨r2, hr2, fun i hi => ?_⟩
      obtain ⟨_, _, _, c2, _, _, _, r2', _, _, _, _, _, _, hr2', hc2, _, _, _, _, cc2, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr2.symm.trans hr2'); subst e; exact ⟨c2, hc2, cc2⟩
    | 3 =>
      refine ⟨r3, hr3, fun i hi => ?_⟩
      obtain ⟨_, _, _, _, c3, _, _, _, r3', _, _, _, _, _, _, _, hr3', hc3, _, _, _, cc3, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr3.symm.trans hr3'); subst e; exact ⟨c3, hc3, cc3⟩
  have hg_c : ∀ j < 30, ∃ gj, r.g.val[j]? = some gj ∧ CanonG gj := by
    intro j hj
    have hlt : j < r.g.val.length := by rw [r.g.property]; exact hj
    exact ⟨r.g.val[j], List.getElem?_eq_getElem hlt, src.coins.2.2.2 _ (List.getElem_mem hlt)⟩
  obtain ⟨c0, c1, c2, c3, ejoint', cc0, cc1, cc2, cc3, hjoint_val⟩ :=
    joint_base_g_refines openings r.g proj.circle hop_len hok_c12 hg_c hcircle_c
  rw [jo, Result.ok.injEq, core.result.Result.Ok.injEq] at ejoint'
  obtain ⟨lo', elo', hlo_val⟩ := line_sums_half_g_refines openings r.p.queries r.geo r.w
    proj.line 0#usize (bytes b.val) r.lines hop_len hok_fold src.sample.1 hgv hw_c hline (by decide)
  rw [el, Result.ok.injEq] at elo'; subst lo'
  obtain ⟨hi', ehi', hhi_val⟩ := line_sums_half_g_refines openings r.p.queries r.geo r.w
    proj.line 1#usize (bytes b.val) r.lines hop_len hok_fold src.sample.1 hgv hw_c hline (by decide)
  rw [eh, Result.ok.injEq] at ehi'; subst hi'
  have hw_eq : ∀ i : Fin 21, algebraMap F G (absF (r.w.val[i.val]?.getD Quintic.ZERO)) =
      (rho v2Geometry m w) ^ i.val := by
    intro i
    obtain ⟨wi, hwi, _, _, vwi⟩ := hpow i.val i.isLt
    rw [hwi, Option.getD_some, vwi]
  -- Match unscaled affine batching `rawBword leaves w` with verifier `openingWord` dot product
  have hBword : ∀ (i : Fin 21) (l : Lane),
      algebraMap F G (openingWord (bytes openings.val) i l 0) +
      ∑ j : Fin 29, absG (r.g.val[j.val + 1]?.getD Decic.ZERO) *
        algebraMap F G (openingWord (bytes openings.val) i l j.succ) =
      rawBword leaves w (r.lines i, l) := by
    intro i l
    simp only [rawBword, IOP.batch, smul_eq_mul]
    rw [hop_bytes, ← rawWord_eq_openingWord (by rw [bytes_length]; exact hlenB) hleaves i l 0]
    apply congrArg (eHom (rawWord leaves (r.lines i, l) 0) + ·)
    apply Finset.sum_congr rfl; intro j _
    obtain ⟨z, hz, _, hvz⟩ := haff j
    rw [hz, Option.getD_some, ← hvz,
      ← rawWord_eq_openingWord (by rw [bytes_length]; exact hlenB) hleaves i l j.succ]
  -- Match `joinHalf lo hi k` with `lineInvMap` / `T.V`
  have hjoin_val : ∀ k : Fin 5,
      absG (joinHalf lo hi k.val) = ∑ i : Fin 21,
        (rho v2Geometry m w) ^ i.val *
        match k.val with
        | 0 => lineInvMap (r.lines i).1 (fun l => T.V ((r.lines i).1, l)) 0
        | 1 => lineInvMap (r.lines i).1 (fun l => T.V ((r.lines i).1, l)) 1
        | 2 => lineInvMap (r.lines i).1 (fun l => T.V ((r.lines i).1, l)) 2
        | 3 => lineInvMap (r.lines i).1 (fun l => T.V ((r.lines i).1, l)) 3
        | _ => T.V (r.lines i) := by
    intro k
    obtain ⟨ql, hql, _, vql⟩ := hlo_val k
    obtain ⟨qh, hqh, _, vqh⟩ := hhi_val k
    rw [joinHalf_absG lo hi k hql hqh, vql, vqh]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hV : ∀ l : Lane,
        T.V ((r.lines i).1, l) =
          algebraMap F G (foldedHalfF (bytes openings.val) i l 0) +
          AdjoinRoot.root (quadratic F) * algebraMap F G (foldedHalfF (bytes openings.val) i l 1) := by
      intro l
      rw [hop_bytes]
      exact v2ScaledLayout_fold_eq_foldedHalfF (by rw [bytes_length]; exact hlenB) hleaves i l
    have hwi := hw_eq i
    have hklt := k.isLt
    match hk : k.val with
    | 0 =>
      simp only [lineInvMap, Fin.val_zero, map_mul, map_add, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]; ring
    | 1 =>
      simp only [lineInvMap, Fin.val_one, map_mul, map_add, map_sub, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      have hd2 : divisor ((r.lines i).1, 0) 2 = divisor (r.lines i) 2 := rfl
      have hd3 : divisor ((r.lines i).1, 0) 3 = divisor (r.lines i) 3 := rfl
      rw [hd2, hd3]; ring
    | 2 =>
      simp only [lineInvMap, Fin.val_two, map_mul, map_add, map_sub, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
      rw [hd4]; ring
    | 3 =>
      simp only [lineInvMap, show (3 : Lane).val = 3 by rfl, map_mul, map_sub, hwi,
        hV 0, hV 1, hV 2, hV 3, UScalar.ofNatCore_val_eq]
      have hd2 : divisor ((r.lines i).1, 0) 2 = divisor (r.lines i) 2 := rfl
      have hd3 : divisor ((r.lines i).1, 0) 3 = divisor (r.lines i) 3 := rfl
      have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
      rw [hd2, hd3, hd4]; ring
    | 4 =>
      simp only [UScalar.ofNatCore_val_eq]
      have hVi : T.V (r.lines i) = T.V ((r.lines i).1, (r.lines i).2) := rfl
      rw [hVi, hV (r.lines i).2]
      simp only [map_mul, hwi]; ring
    | _ + 5 => omega
  -- Match `c0..c3` with `circleInvMap` on `rawBword` (= `IOP.U` on `scaledFill v2ScaledLayout`!)
  have hc_val : ∀ k : Fin 4,
      absG (([c0, c1, c2, c3] : List Decic)[k.val]?.getD Decic.ZERO) =
        ∑ i : Fin 21, (rho v2Geometry m w) ^ i.val *
          IOP.U v2Geometry m T w k (r.lines i) := by
    intro k
    obtain ⟨ck, hck, hvk⟩ := hjoint_val k
    rw [hvk]
    apply Finset.sum_congr rfl; intro i _
    rw [v2ScaledLayout_U_eq_circleInvMap T₀ leaves w k (r.lines i)]
    obtain ⟨wi, p0, p1, p2, p3, r0, r1, r2, r3, hwi,
      hr0, hp0, hr1, hp1, hr2, hp2, hr3, hp3, _, _, _, _, vp0, vp1, vp2, vp3⟩ := hcirc i i.isLt
    have hwi' : algebraMap F G (absF wi) = (rho v2Geometry m w) ^ i.val := by
      have := hw_eq i; rwa [hwi, Option.getD_some] at this
    rw [hBword i 0, hBword i 1, hBword i 2, hBword i 3]
    have hklt := k.isLt
    match hk : k.val with
    | 0 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr0); subst er
      simp only [hp0, vp0, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 1 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr1); subst er
      simp only [hp1, vp1, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 2 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr2); subst er
      simp only [hp2, vp2, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 3 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr3); subst er
      simp only [hp3, vp3, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | _ + 4 => omega
  have hL : (orderedResidual r.lines (left v2Geometry m T w)).eval (rho v2Geometry m w) =
      absG c0 + absG c1 * absG r.u + absG c2 * absG r.u ^ 2 + absG c3 * absG r.u ^ 3 -
        absG (joinHalf lo hi 4) := by
    rw [orderedResidual_eval_eq]
    have h0 := hc_val 0; have h1 := hc_val 1; have h2 := hc_val 2; have h3 := hc_val 3
    have h4 := hjoin_val 4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1 h2 h3
    simp only [show (4 : Fin 5).val = 4 by rfl] at h4
    rw [h0, h1, h2, h3, h4]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [left, mix, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      show Fin.succ (0 : Fin 3) = (1 : Lane) from rfl,
      show Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Lane) from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Lane) from rfl]
    rw [hfold₀]; ring
  have hR : orderedQueryClaim v2Geometry m T w r.lines =
      cubicAt (absG r.v) (fun i => absG (joinHalf lo hi i)) := by
    simp only [orderedQueryClaim, orderedResidual_eval_eq, cubicAt]
    have h0 := hjoin_val 0; have h1 := hjoin_val 1; have h2 := hjoin_val 2; have h3 := hjoin_val 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [rightValue, mix, Vchan, channels, v2Geometry_inv1_eq,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      show Fin.succ (0 : Fin 3) = (1 : Lane) from rfl,
      show Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Lane) from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Lane) from rfl]
    rw [hfold₁]; ring
  obtain ⟨u', eval, _, val⟩ := cubic r.u c0 c1 c2 c3 cu cc0 cc1 cc2 cc3
  rw [ejoint'] at cx
  rw [cx, Result.ok.injEq] at eval
  rw [hL, ← val, ← eval, eq, sub_self, src.claims₁, hR]
  exact ⟨rfl, cy⟩

/-- Scaled scan-ordered query-weight evaluation at `v2Geometry` with `ord := r.lines`:
requires NO `QueryOrderAligned` and NO `QueryBasisMatch` hypothesis (proved via
`v2Geometry_queryBasisMatch`). -/
theorem scaled_ordered_query_weight {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {mid : List Bytes} {v : LastValues}
    (hres : Reservation 64#usize) (hMap : ArrayMapWiden)
    (pay : Payment.Public) (src : Source H pub o b s ks r)
    (w : Coins v2Geometry m)
    (hres_coin : w .residual = absF r.p.rho)
    (hrounds : ∀ k : Fin 6, (w .finalRounds : Fin 6 → F) k = atCoin v.qs k)
    (lrun : LastRun H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    CanonF v.q ∧
    Cube.evaluate 6 (orderedQuery v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m w r.lines)
      (lastPoint v2Geometry m w) = algebraMap F G (absF v.q) := by
  have hprod : ProductCheck r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q := by
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := lrun; exact hp
  obtain ⟨buf, digits, _, _, _, _, _, _, heq_tab, _, _, _, _, _, _, hq_call, _, _, _⟩ := hprod
  obtain ⟨_, _, hdig⟩ := equality_tables_refines hres v.qs cqs heq_tab
  have hgv : GeoValues (bytes b.val) r.lines r.geo := (source_geometry src).1
  have hpow := rho_powers_of_coin src hres_coin
  have hw_c : ∀ i < 21, ∃ wi, r.w.val[i]? = some wi ∧ CanonF wi := fun i hi => by
    obtain ⟨wi, hwi, cwi, _, _⟩ := hpow i hi; exact ⟨wi, hwi, cwi⟩
  obtain ⟨q', eq', cq', vq'⟩ := query_weight_mle_pairs_refines hMap r.geo v.qs digits r.w
    (bytes b.val) r.lines hgv cqs hdig hw_c
  rw [hq_call, Result.ok.injEq] at eq'
  subst q'
  refine ⟨cq', ?_⟩
  have hpts : lastPoint v2Geometry m w = fun k => algebraMap F G (atCoin v.qs k) := by
    funext k
    change v2Geometry.e ((w .finalRounds : Fin 6 → F) k) = _
    rw [v2Geometry_e_eq, hrounds k]
  have hq_vec : orderedQuery v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m w r.lines =
      ∑ i : Fin 21, ((rho v2Geometry m w) ^ i.val) •
        Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z (r.lines i).1) := by
    funext tail
    simp only [orderedQuery, orderedResidual_eval_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Payment.Pin3.completeAir, Payment.Pin3.air, Payment.completeAir]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm]
  rw [hq_vec, cube_evaluate_sum, vq', map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [cube_evaluate_smul]
  have hbw : Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z (r.lines i).1) =
      bitProdTable 6 (fun k => algebraMap F G (algebraMap M F (iterDouble (k.val + 1) (divisor (r.lines i) 4)))) := by
    funext tail
    have := v2Geometry_queryBasisMatch (r.lines i).1 tail
    have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
    rwa [hd4] at this
  rw [hbw, cube_evaluate_bitProd, hpts]
  obtain ⟨wi, hwi, _, _, vwi⟩ := hpow i.val i.isLt
  have hwi' : algebraMap F G (absF (r.w.val[i.val]?.getD Quintic.ZERO)) = (rho v2Geometry m w) ^ i.val := by
    rw [hwi, Option.getD_some, vwi]
  simp only [map_mul, map_prod, map_add, map_sub, map_one, hwi']
  ring

theorem orderedLastWeight_eval_split (D : Geometry M F G) (pay : Payment.Public) (w : Coins D m)
    (ord : Fin 21 → Line₁) :
    (Payment.Pin3.completeAir pay.toStatement D).finalEval
        (orderedLastWeight D (Payment.Pin3.completeAir pay.toStatement D) m w ord) (lastPoint D m w) =
      Cube.evaluate 6 (folded D (Payment.Pin3.completeAir pay.toStatement D) m w) (lastPoint D m w) +
      D.e (w .finalBatch) *
        Cube.evaluate 6 (orderedQuery D (Payment.Pin3.completeAir pay.toStatement D) m w ord) (lastPoint D m w) := by
  change Cube.evaluate 6
      (folded D (Payment.Pin3.completeAir pay.toStatement D) m w +
        D.e (w .finalBatch) • orderedQuery D (Payment.Pin3.completeAir pay.toStatement D) m w ord)
      (lastPoint D m w) = _
  rw [cube_evaluate_add 6, cube_evaluate_smul 6]

/-- Final sumcheck endpoint for `orderedLastWeight ... r.lines` at `(v2Geometry, v2ScaledLayout)`. -/
theorem scaled_ordered_product_endpoint
    {pay : Payment.Public} {H : Bytes → Block} {pub : PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices} {b : Slice U8} {s : SolanaDigest}
    {ks : List Bytes} {r : Values} {stops : Stops} {data : Bytes} {z : Digest} {mid : List Bytes}
    {t : Exchange.Trace} {Q : ℕ} {att : Attempt v2Geometry Q}
    (src : Source H pub o b s ks r)
    (ok : parseProof t att.script (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (finalC : FinalEvidenceCanon H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (evals : ∀ v, LastRun H r s mid v → (∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) →
      let a := packet v2Geometry t att
      (CanonG v.f ∧ CanonG v.a ∧ CanonF v.q) ∧
      a.w .finalBatch = absF v.coin ∧
      (lastPoint v2Geometry m a.w = fun k => algebraMap F G (atCoin v.qs k)) ∧
      (Payment.Pin3.completeAir pay.toStatement v2Geometry).finalEval
        (scaledMessages v2Geometry v2ScaledLayout a).final (lastPoint v2Geometry m a.w) = absG v.f ∧
      (Payment.Pin3.completeAir pay.toStatement v2Geometry).finalEval
        (orderedLastWeight v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w r.lines)
        (lastPoint v2Geometry m a.w) = absG v.a + algebraMap F G (absF v.q * absF v.coin)) :
    let a := packet v2Geometry t att
    IOP.Sequential.running (fun j : Fin 6 => quad (a.body .finalRounds j.val))
      (lastPoint v2Geometry m a.w) (startLast v2Geometry a) 6 =
      (Payment.Pin3.completeAir pay.toStatement v2Geometry).finalEval
        (scaledMessages v2Geometry v2ScaledLayout a).final (lastPoint v2Geometry m a.w) *
      (Payment.Pin3.completeAir pay.toStatement v2Geometry).finalEval
        (orderedLastWeight v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w r.lines)
        (lastPoint v2Geometry m a.w) := by
  intro a
  obtain ⟨buf, coin, current, qs, f, u, q, enc, draw, cc, log, _, _, arr, cqs, test, eq, _⟩ := finalC
  obtain ⟨hcan, hbatch, hrounds, hmsg, hwt⟩ :=
    evals ⟨qs, coin, current, f, u, q⟩ ⟨buf, enc, draw, cc, log, arr, test, eq⟩ cqs
  have prod := last_comparison test hcan.1 hcan.2.1 hcan.2.2 cc
  have len := src.wire.1.1
  rw [bytes_length] at len
  have ce : bytes r.cert.val = slice (bytes b.val) 64472 480 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _⟩ := src.rel
    obtain ⟨d, ed, vd⟩ := leaf_slice b 64472#usize 64952#usize (by decide) (by simp [len])
    unfold sectionAt at ec
    rw [ec, Result.ok.injEq] at ed
    subst d
    exact vd
  have polys : (fun j : Fin 6 => quad (a.body .finalRounds j.val)) = finalPolys (bytes r.cert.val) := by
    funext i
    rw [finalPolys, ce]
    have hcert : certPart (Pin3Wire.swapMagic (bytes b.val)) i.val = certPart (bytes b.val) i.val := by
      unfold certPart
      rw [Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide)]
    exact congrArg quad ((final_body ok i).trans hcert)
  have start : startLast v2Geometry a = absG r.claim + absG r.rhs * algebraMap F G (absF coin) := by
    have same : a.body .finalBatch 0 = r.claims := claimBytes _ _ _ _ _ _ _ ok
    rw [startLast, same, src.claims₀, src.claims₁, hbatch, v2Geometry_e_eq, mul_comm (absG r.rhs)]
  rw [hmsg, hwt, polys, start, hrounds]
  exact eq.symm.trans prod

#print axioms scaled_ordered_line_endpoint
#print axioms scaled_ordered_query_weight
#print axioms orderedLastWeight_eval_split
#print axioms scaled_ordered_product_endpoint

end V2.Refine.Fwd8
