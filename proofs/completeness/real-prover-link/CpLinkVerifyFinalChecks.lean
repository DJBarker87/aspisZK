import PlatformWord
import CpLinkVerifyQueryWeight
import CpLinkVerifyWeightsMle

/-! # Stage 9 Cross-Emission Bridge (`final_sumcheck_checks`) & `QueryGeometry` Canonicality

Completely discharges `hFinalSumcheck` in `verify_unobserved_pa_to_x1` (Cluster 5 + all
Stage 9 sub-stages: `Transcript`, `claims_bytes`, `final_rounds`, `equality_tables`,
`final_message_at`, `Weights.new`, `Weights.mle_at`, `query_weight_mle` ↔
`query_weight_mle_pairs`, and the final `WideExact` check), and proves that
`QueryGeometry.for_range queries 0#usize QUERIES` unconditionally produces a canonical
`QueryGeometry`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8

/-! ## 1. Canonicality Predicates for `Prepared` and `QueryGeometry` -/

/-- Canonicality of all field elements stored in a `Prepared` verifier state. -/
def CanonPrepared (p : ProverAspis.verifier.Prepared) : Prop :=
  CanonWide p.gamma ∧
  CanonWide p.kappa ∧
  HasCanon.canon p.alpha ∧
  PVQM31.CanonQM31 p.rho ∧
  HasCanon.canon p.semantic_alpha ∧
  HasCanon.canon p.z ∧
  CanonWide p.claim

/-- Canonicality and size invariant of `QueryGeometry` for the 22 queries `[0, 22)`. -/
def CanonQueryGeometry (g : ProverAspis.verifier.QueryGeometry) : Prop :=
  g.start = 0#usize ∧
  22 ≤ g.line_z.val.length ∧
  ∀ x ∈ g.line_z.val, PVQM31.CanonM31 x

/-! ## 2. Unconditional `reduce_u64` & `QueryGeometry.for_range` Canonicality -/

private theorem reduce_u64_canon (x : U64) (m : U32)
    (h : ProverAspis.aspis_core.field.reduce_u64 x = ok m) :
    PVQM31.CanonM31 m := by
  unfold ProverAspis.aspis_core.field.reduce_u64 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  set p64 : U64 := UScalar.cast UScalarTy.U64 ProverAspis.aspis_core.field.P
  have hp64_val : p64.val = 2147483647 := by
    change (UScalar.cast UScalarTy.U64 ProverAspis.aspis_core.field.P).val = 2147483647
    unfold ProverAspis.aspis_core.field.P; decide
  have hp32_val : ProverAspis.aspis_core.field.P.val = 2147483647 := by
    unfold ProverAspis.aspis_core.field.P; decide
  have hand_le : ∀ a : U64, (a &&& p64).val ≤ 2147483647 := by
    intro a
    change (a.bv &&& p64.bv).toNat ≤ 2147483647
    rw [BitVec.toNat_and]
    have hp : p64.bv.toNat = 2 ^ 31 - 1 := hp64_val
    rw [hp, Nat.and_two_pow_sub_one_eq_mod]
    have hlt := Nat.mod_lt a.bv.toNat (by decide : 0 < 2 ^ 31)
    omega
  have hshr : ∀ a : U64, (Std.U64.wrapping_shr a 31#u32).val = a.val / 2 ^ 31 := by
    intro a
    change (BitVec.ushiftRight a.bv (31 % 64)).toNat = a.bv.toNat / 2 ^ 31
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hadd_val : ∀ a b : U64, a.val + b.val < 2 ^ 64 →
      (Std.U64.wrapping_add a b).val = a.val + b.val := by
    intro a b hlt
    change (a.bv + b.bv).toNat = a.bv.toNat + b.bv.toNat
    change a.bv.toNat + b.bv.toNat < 2 ^ 64 at hlt
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  have hx_lt : x.val < 2 ^ 64 := x.bv.isLt
  set x1 := Std.U64.wrapping_add (x &&& p64) (Std.U64.wrapping_shr x 31#u32)
  have hx1_lt : x1.val ≤ 2147483647 + 2 ^ 33 := by
    have ha := hand_le x
    have hb := hshr x
    have hsum : (x &&& p64).val + (Std.U64.wrapping_shr x 31#u32).val < 2 ^ 64 := by omega
    rw [hadd_val _ _ hsum]; omega
  set x2 := Std.U64.wrapping_add (x1 &&& p64) (Std.U64.wrapping_shr x1 31#u32)
  have hx2_lt : x2.val < 2 * 2147483647 := by
    have ha := hand_le x1
    have hb := hshr x1
    have hsum : (x1 &&& p64).val + (Std.U64.wrapping_shr x1 31#u32).val < 2 ^ 64 := by omega
    rw [hadd_val _ _ hsum]; omega
  set x3 : U32 := UScalar.cast UScalarTy.U32 x2
  have hx3_val : x3.val = x2.val := by
    change (x2.bv.setWidth 32).toNat = x2.bv.toNat
    rw [BitVec.toNat_setWidth]
    have hlt32 : x2.val < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt hlt32
  split at h
  · rename_i hge
    have hm_eq := ok_inj_l h
    subst hm_eq
    have hsub_val : (Std.U32.wrapping_sub x3 ProverAspis.aspis_core.field.P).val =
        x3.val - ProverAspis.aspis_core.field.P.val := by
      change (x3.bv - ProverAspis.aspis_core.field.P.bv).toNat =
        x3.bv.toNat - ProverAspis.aspis_core.field.P.bv.toNat
      have hle : ProverAspis.aspis_core.field.P.bv.toNat ≤ x3.bv.toNat := hge
      rw [BitVec.toNat_sub_of_le hle]
    change (Std.U32.wrapping_sub x3 ProverAspis.aspis_core.field.P).val < 2147483647
    omega
  · rename_i hlt
    have hm_eq := ok_inj_l h
    subst hm_eq
    change x3.val < 2147483647
    have hlt' : x3.val < ProverAspis.aspis_core.field.P.val := by
      have : ¬ (ProverAspis.aspis_core.field.P.val ≤ x3.val) := hlt
      omega
    omega

private theorem m31_mul_canon_any (a b m : U32)
    (h : ProverAspis.aspis_core.field.M31.mul a b = ok m) :
    PVQM31.CanonM31 m := by
  unfold ProverAspis.aspis_core.field.M31.mul at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨r, hr, hok⟩ := res_bind_eq_ok h
  cases ok_inj_l hok
  exact reduce_u64_canon _ m hr

theorem pa_query_geometry_for_range_canon
    (queries : Array U32 22#usize)
    (g : ProverAspis.verifier.QueryGeometry)
    (h : ProverAspis.verifier.QueryGeometry.for_range queries 0#usize ProverAspis.compact.QUERIES =
      ok (core.result.Result.Ok g)) :
    CanonQueryGeometry g := by
  unfold ProverAspis.verifier.QueryGeometry.for_range at h
  have hQ : ProverAspis.compact.QUERIES = 22#usize := by
    unfold ProverAspis.compact.QUERIES; rfl
  rw [hQ] at h
  have h0lt22 : ¬ ((0#usize : Usize) > 22#usize) := by decide
  simp only [h0lt22, ↓reduceIte, Aeneas.Std.lift, bind_ok] at h
  have hlen : Slice.len (Array.to_slice queries) = 22#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.to_slice]
  rw [hlen] at h
  have h22gt22 : ¬ ((22#usize : Usize) > 22#usize) := by decide
  simp only [h22gt22, ↓reduceIte] at h
  obtain ⟨s1, hs1, h⟩ := res_bind_eq_ok h
  have hs1_len : s1.val.length = 22 := by
    unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
      core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index at hs1
    dsimp only at hs1
    split at hs1
    · cases ok_inj_l hs1
      have hq_len : queries.val.length = 22 := queries.property
      simp [Array.to_slice, List.slice, hq_len]
    · simp at hs1
  obtain ⟨iter0, hiter0, hloop⟩ := res_bind_eq_ok h
  have hiter0_spec : iter0.i = 0 ∧ iter0.slice.val.length = 22 := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter0
    cases ok_inj_l hiter0
    exact ⟨rfl, hs1_len⟩
  -- Loop invariant on `QueryGeometry.for_range_loop`:
  -- `iter.i = lz.val.length ∧ iter.slice.val.length = 22 ∧ ∀ x ∈ lz.val, CanonM31 x`
  let Q : (core.slice.iter.Iter U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32) →
      core.result.Result ProverAspis.verifier.QueryGeometry ProverAspis.verifier.Error → Prop :=
    fun st r =>
      (st.1.i = st.2.1.val.length ∧
       st.1.slice.val.length = 22 ∧
       (∀ x ∈ st.2.1.val, PVQM31.CanonM31 x)) →
      ∀ res, r = core.result.Result.Ok res → CanonQueryGeometry res
  have hinv :
      ∀ (st : core.slice.iter.Iter U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32) r,
        loop
          (fun (iter1, line_z_values1, flat1) =>
            ProverAspis.verifier.QueryGeometry.for_range_loop.body 0#usize iter1 line_z_values1 flat1)
          st = ok r →
        Q st r := by
    apply Aeneas.Std.loop.fixpoint_induct
      (motive := fun f => ∀ st r, f st = ok r → Q st r)
    · exact itree_admissible_ok Q
    · intro k ih ⟨iter, lz, fl⟩ r hstep hpre res hres
      rcases hpre with ⟨hi_eq, hslen, hcanon⟩
      dsimp only at hi_eq hslen hcanon
      obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hstep
      unfold ProverAspis.verifier.QueryGeometry.for_range_loop.body at hbody
      obtain ⟨⟨o, iter1⟩, hnext, hbody⟩ := res_bind_eq_ok hbody
      unfold core.slice.iter.IteratorSliceIter.next at hnext
      split at hnext
      · rename_i hlt
        have hpair := ok_inj_l hnext
        cases hpair
        simp only [uncurry_apply_pair, Aeneas.Std.lift, bind_ok] at hbody
        obtain ⟨r0, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨r1, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨cf0, _, hbody⟩ := res_bind_eq_ok hbody
        cases cf0 with
        | Break residual =>
          obtain ⟨r2, hr2, hdone⟩ := res_bind_eq_ok hbody
          cases ok_inj_l hdone
          cases ok_inj_l hcont
          cases residual with
          | Ok x => cases x
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hr2
            obtain ⟨_, _, hr2'⟩ := res_bind_eq_ok hr2
            cases ok_inj_l hr2'
            cases hres
        | Continue val =>
          obtain ⟨p, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨i, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨r2, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨r3, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨cf1, _, hbody⟩ := res_bind_eq_ok hbody
          cases cf1 with
          | Break residual =>
            obtain ⟨r4, hr4, hdone⟩ := res_bind_eq_ok hbody
            cases ok_inj_l hdone
            cases ok_inj_l hcont
            cases residual with
            | Ok x => cases x
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at hr4
              obtain ⟨_, _, hr4'⟩ := res_bind_eq_ok hr4
              cases ok_inj_l hr4'
              cases hres
          | Continue val1 =>
            obtain ⟨line_x, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨r4, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨r5, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨cf2, _, hbody⟩ := res_bind_eq_ok hbody
            cases cf2 with
            | Break residual =>
              obtain ⟨r6, hr6, hdone⟩ := res_bind_eq_ok hbody
              cases ok_inj_l hdone
              cases ok_inj_l hcont
              cases residual with
              | Ok x => cases x
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hr6
                obtain ⟨_, _, hr6'⟩ := res_bind_eq_ok hr6
                cases ok_inj_l hr6'
                cases hres
            | Continue val2 =>
              obtain ⟨line_y, _, hbody⟩ := res_bind_eq_ok hbody
              obtain ⟨m, hm, hbody⟩ := res_bind_eq_ok hbody
              obtain ⟨m1, hm1, hbody⟩ := res_bind_eq_ok hbody
              obtain ⟨line_z, hlz, hbody⟩ := res_bind_eq_ok hbody
              have hcm : PVQM31.CanonM31 m := m31_mul_canon_any line_x line_x m hm
              have hcm1 : PVQM31.CanonM31 m1 := by
                obtain ⟨m1', hm1', hcm1', _⟩ := PVQM31.m31_double_refines m hcm
                cases ok_inj_l (hm1.symm.trans hm1'); exact hcm1'
              have hclz : PVQM31.CanonM31 line_z := by
                obtain ⟨z', hz', hcz', _⟩ := PVQM31.m31_sub_refines m1 ProverAspis.aspis_core.field.M31.ONE hcm1 PVQM31.m31_one_canon
                cases ok_inj_l (hlz.symm.trans hz'); exact hcz'
              obtain ⟨b0, _, hbody⟩ := res_bind_eq_ok hbody
              cases b0 with
              | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
              | false =>
                obtain ⟨b1, _, hbody⟩ := res_bind_eq_ok hbody
                cases b1 with
                | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                | false =>
                  obtain ⟨b2, _, hbody⟩ := res_bind_eq_ok hbody
                  cases b2 with
                  | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                  | false =>
                    obtain ⟨b3, _, hbody⟩ := res_bind_eq_ok hbody
                    cases b3 with
                    | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                    | false =>
                      obtain ⟨b4, _, hbody⟩ := res_bind_eq_ok hbody
                      cases b4 with
                      | true => cases ok_inj_l hbody; cases ok_inj_l hcont; cases hres
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hbody
                        obtain ⟨fl1, _, hbody⟩ := res_bind_eq_ok hbody
                        obtain ⟨lz1, hlz1, hdone⟩ := res_bind_eq_ok hbody
                        cases ok_inj_l hdone
                        have hlz1_val : lz1.val = lz.val ++ [line_z] := by
                          unfold alloc.vec.Vec.push at hlz1
                          dsimp only at hlz1
                          split at hlz1
                          · cases ok_inj_l hlz1
                            simp [List.concat_eq_append]
                          · simp at hlz1
                        apply ih ({ iter with i := iter.i + 1 }, lz1, fl1) r hcont _ res hres
                        refine ⟨?_, hslen, ?_⟩
                        · simp [hlz1_val]; omega
                        · intro x hx
                          rw [hlz1_val, List.mem_append, List.mem_singleton] at hx
                          rcases hx with hx | rfl
                          · exact hcanon x hx
                          · exact hclz
      · rename_i hnlt
        have hpair := ok_inj_l hnext
        cases hpair
        simp only [uncurry_apply_pair] at hbody
        have hge22 : 22 ≤ lz.val.length := by
          have hlen_eq : iter.slice.len.val = 22 := by
            change iter.slice.val.length = 22
            exact hslen
          have hnot : ¬ (iter.i < iter.slice.len.val) := hnlt
          omega
        obtain ⟨b, _, hbody⟩ := res_bind_eq_ok hbody
        cases b with
        | true =>
          cases ok_inj_l hbody
          cases ok_inj_l hcont
          cases hres
          exact ⟨rfl, hge22, hcanon⟩
        | false =>
          obtain ⟨⟨_, _⟩, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hdone⟩ := res_bind_eq_ok hbody
          cases ok_inj_l hdone
          cases ok_inj_l hcont
          cases hres
          exact ⟨rfl, hge22, hcanon⟩
  unfold ProverAspis.verifier.QueryGeometry.for_range_loop at hloop
  apply hinv (iter0, alloc.vec.Vec.with_capacity ProverAspis.aspis_core.field.M31 _, _) _ hloop _ g rfl
  refine ⟨?_, hiter0_spec.2, ?_⟩
  · simp [hiter0_spec.1, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  · intro x hx
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hx

/-! ## 3. Helper `LiftOk` Lemmas for `final_sumcheck_checks` -/

private theorem pa_alpha_slice2_lift
    (arr : Array ProverAspis.aspis_core.field.wide_exact.WideExact 2#usize)
    (harr : HasCanon.canon arr) :
    LiftOk
      (core.array.Array.index
        (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice ProverAspis.aspis_core.field.wide_exact.WideExact))
        arr { «end» := 2#usize })
      (core.array.Array.index
        (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice AspisX1.aspis_core.field.wide_exact.WideExact))
        (HasTr.tr arr) { «end» := 2#usize }) := by
  intro s1 hs1
  unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
    core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index at hs1 ⊢
  dsimp only at hs1 ⊢
  have hlen1 : arr.val.length = 2 := arr.property
  have hlen2 : (HasTr.tr arr).val.length = 2 := (HasTr.tr arr).property
  split at hs1
  · rename_i hcond1
    cases ok_inj_l hs1
    split
    · refine ⟨?_, ?_⟩
      · congr 1
        apply Slice.ext
        simp [HasTr.tr, mapSlice, Slice.from_val, Array.to_slice, mapArray_val, List.slice, List.map_take]
      · intro x hx
        have hx' : x ∈ arr.val.take 2 := by simpa [Array.to_slice, List.slice] using hx
        exact harr x (List.mem_of_mem_take hx')
    · rename_i hcond2
      exfalso; apply hcond2
      simp [Array.to_slice, hlen2]
  · simp at hs1

/-! ## 4. Main Stage 9 Bridge (`final_sumcheck_checks`) -/

theorem pa_final_sumcheck_checks_ok_implies_x1
    {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (p : ProverAspis.verifier.Prepared) (hp : CanonPrepared p)
    (final_message : Slice U8)
    (claim : ProverAspis.aspis_core.field.wide_exact.WideExact) (hclaim : CanonWide claim)
    (rhs2 : ProverAspis.aspis_core.field.wide_exact.WideExact) (hrhs2 : CanonWide rhs2)
    (geometry : ProverAspis.verifier.QueryGeometry) (hgeom : CanonQueryGeometry geometry)
    (certificate : Slice U8)
    (hpa : ProverAspis.verifier.candidate.one_tx.final_sumcheck_checks
      d1 p final_message claim rhs2 geometry certificate h1 () =
      ok (core.result.Result.Ok ())) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
      d2 (trPrepared p) final_message (trWideExact claim) (trWideExact rhs2)
      (trQueryGeometry geometry) certificate h2 () =
      ok (core.result.Result.Ok ()) := by
  have hlift :
      LiftOk
        (ProverAspis.verifier.candidate.one_tx.final_sumcheck_checks
          d1 p final_message claim rhs2 geometry certificate h1 ())
        (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
          d2 (trPrepared p) final_message (trWideExact claim) (trWideExact rhs2)
          (trQueryGeometry geometry) certificate h2 ()) := by
    unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_checks
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
    have hrow : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_CLAIMS =
        ProverAspis.verifier.candidate.one_tx.ROW_CLAIMS := by
      unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_CLAIMS
        ProverAspis.verifier.candidate.one_tx.ROW_CLAIMS
      rfl
    rw [hrow]
    apply LiftOkWith.bind (transcript_resume_lift d1 d2 h1 h2 p.state); intro t ht
    apply LiftOkWith.bind (claims_bytes_lift claim rhs2); intro a _
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind (transcript_scalar_k_lift d1 d2 h1 h2 hd t ht
      ProverAspis.verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice a)); intro ⟨lambda, t1⟩ ⟨hlam, ht1⟩
    simp only [uncurry_apply_pair]
    apply LiftOkWith.bind (wide_mul_qm31_lift rhs2 lambda hrhs2 hlam); intro we hwe
    apply LiftOkWith.bind (wide_add_lift claim we hclaim hwe); intro we1 hwe1
    apply LiftOkWith.bind (pa_final_rounds_lift d1 d2 h1 h2 hd t1 ht1 certificate we1 hwe1); intro ⟨r, t2⟩ ⟨hr, _⟩
    simp only [uncurry_apply_pair]
    apply LiftOkWith.bind (LiftOk.try_branch r hr); intro cf hcf
    cases cf with
    | Break residual =>
      exact LiftOk.from_residual residual
    | Continue val =>
      rcases val with ⟨current, r1⟩
      rcases hcf with ⟨hcur, hr1⟩
      simp only [ProverAspis.verifier.candidate.one_tx.Hook.note,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok]
      apply LiftOkWith.bind (pa_equality_tables_lift r1 hr1); intro ⟨eq, digits⟩ ⟨heq, hdig⟩
      simp only [uncurry_apply_pair, ProverAspis.verifier.candidate.one_tx.Hook.note,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok]
      apply LiftOkWith.bind (pa_final_message_at_lift final_message eq heq); intro r2 hr2
      apply LiftOkWith.bind (LiftOk.try_branch r2 hr2); intro cf1 hcf1
      cases cf1 with
      | Break residual =>
        exact LiftOk.from_residual residual
      | Continue val1 =>
        simp only [ProverAspis.verifier.candidate.one_tx.Hook.note,
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok]
        apply LiftOkWith.bind (pa_weights_new_lift p.variant p.semantic_alpha hp.2.2.2.2.1 p.z hp.2.2.2.2.2.1)
        intro r3 hr3
        apply LiftOkWith.bind (LiftOk.try_branch r3 hr3); intro cf2 hcf2
        cases cf2 with
        | Break residual =>
          exact LiftOk.from_residual residual
        | Continue val2 =>
          apply LiftOkWith.bind (pa_alpha_slice2_lift p.alpha hp.2.2.1); intro s1 hs1
          apply LiftOkWith.bind (pa_weights_mle_at_lift val2 hcf2 s1 hs1 p.kappa hp.2.1 eq heq digits hdig)
          intro r4 hr4
          apply LiftOkWith.bind (LiftOk.try_branch r4 hr4); intro cf3 hcf3
          cases cf3 with
          | Break residual =>
            exact LiftOk.from_residual residual
          | Continue val3 =>
            simp only [ProverAspis.verifier.candidate.one_tx.Hook.note,
              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok]
            -- Cluster 5 semantic bridge: `query_weight_mle` ↔ `query_weight_mle_pairs`
            have hqw : LiftOk
                (ProverAspis.verifier.candidate.one_tx.query_weight_mle p geometry r1)
                (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.query_weight_mle_pairs
                  (trPrepared p) (trQueryGeometry geometry) (HasTr.tr r1)) := by
              intro r5 hr5
              obtain ⟨q, hq_pa, hq_x1, hcq⟩ := pa_query_weight_mle_eq_x1 p geometry r1
                hgeom.1 hgeom.2.1
                (fun j => hgeom.2.2 _ (by
                  have hlt : j.val < geometry.line_z.val.length := lt_of_lt_of_le j.isLt hgeom.2.1
                  have hgetD : geometry.line_z.val.getD j.val ProverAspis.aspis_core.field.M31.ZERO =
                      geometry.line_z.val[j.val]'hlt := by
                    simp [List.getD, List.getElem?_eq_getElem hlt]
                  rw [hgetD]; exact List.getElem_mem hlt))
                hr1 hp.2.2.2.1
              cases ok_inj_l (hr5.symm.trans hq_pa)
              exact ⟨hq_x1, hcq⟩
            apply LiftOkWith.bind hqw; intro r5 hr5
            apply LiftOkWith.bind (LiftOk.try_branch r5 hr5); intro cf4 hcf4
            cases cf4 with
            | Break residual =>
              exact LiftOk.from_residual residual
            | Continue val4 =>
              simp only [ProverAspis.verifier.candidate.one_tx.Hook.note,
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note]
              apply LiftOkWith.bind (qm31_mul_lift val4 lambda hcf4 hlam); intro q hq
              apply LiftOkWith.bind (wide_from_qm31_lift q hq); intro we2 hwe2
              apply LiftOkWith.bind (wide_add_lift val3 we2 hcf3 hwe2); intro combined hcomb
              apply LiftOkWith.bind (wide_mul_lift val1 combined hcf1 hcomb); intro we3 hwe3
              have hne :
                  core.cmp.PartialEq.ne.trait_default
                    AspisX1.aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
                    (HasTr.tr we3) (HasTr.tr current) =
                  core.cmp.PartialEq.ne.trait_default
                    ProverAspis.aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
                    we3 current := (eq_WideExact_ne we3 current).symm
              rw [hne]
              intro res hres
              obtain ⟨b, hb, hres⟩ := res_bind_eq_ok hres
              rw [hb, bind_ok]
              cases b with
              | true =>
                cases ok_inj_l hres
                exact ⟨rfl, trivial⟩
              | false =>
                cases ok_inj_l hres
                exact ⟨rfl, trivial⟩
  exact (hlift (core.result.Result.Ok ()) hpa).1

#print axioms pa_query_geometry_for_range_canon
#print axioms pa_final_sumcheck_checks_ok_implies_x1

end CpLink.VerifyBridge
