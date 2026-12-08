import R2LGlueDomainLoops
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.Satisfier PTOP.Satisfier.Native

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited (aspis_core.r0.domain.Point aspis_core.field.M31) :=
  ⟨{ x := aspis_core.field.M31.ZERO, y := aspis_core.field.M31.ZERO }⟩

/-- **Main Domain Theorem**: `host_commitment.EncodingDomain.new = ok (.Ok dom)` produces
a `DomainValuesOk dom` aligned with `PTOP.Satisfier.Native.queryPoint`. -/
theorem domain_new_values_ok (platform : I1.PlatformWord64)
    (hrev : StdU32ReverseBitsRow) (contents : PTOP.R2L.StdTryReserveExactContents)
    (dom : host_commitment.EncodingDomain)
    (hnew : host_commitment.EncodingDomain.new = ok (.Ok dom)) :
    DomainValuesOk dom := by
  unfold host_commitment.EncodingDomain.new at hnew
  obtain ⟨rdp, hdp, hnew⟩ := I1.bind_returns _ _ _ hnew
  cases rdp with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hnew
  | Ok xyVec =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hnew
    have hxy : xyVec.val.length = 2 ^ 18 ∧
        ∀ u, u < 2 ^ 18 → CanonM31 xyVec.val[u]!.x ∧ CanonM31 xyVec.val[u]!.y ∧
          (FieldInstanceVb.embed (PVQM31.absM31 xyVec.val[u]!.x),
           FieldInstanceVb.embed (PVQM31.absM31 xyVec.val[u]!.y)) = Native.queryPoint u := by
      unfold host_commitment.domain_points at hdp
      rw [fibre_count_eq platform] at hdp; simp only [bind_ok] at hdp
      obtain ⟨rf, hfill, hdp⟩ := I1.bind_returns _ _ _ hdp
      cases rf with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hdp
      | Ok initv =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at hdp
        have hinit_len : initv.val.length = 2 ^ 18 := by
          have h1 := heap_filled_ok_len _ _ _ (by simp [aspis_core.r0.domain.Point.Insts.CoreMarkerCopy,
            aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone,
            aspis_core.field.M31.Insts.CoreMarkerCopy,
            aspis_core.field.M31.Insts.CoreCloneClone.clone, bind_ok]) _ hfill
          have h262 : (262144#usize).val = 2 ^ 18 := rfl
          rw [h1, h262]
        obtain ⟨out, hloop, hout_len, hout_val⟩ := fill_domain_points_loop_ok platform hrev
          (2 ^ 18) (alloc.vec.Vec.deref_mut initv).1 0#usize
          hinit_len (by simp) (fun i hi => by simp at hi)
        change (do
          let (r, s) ← host_commitment.fill_domain_points_loop (alloc.vec.Vec.deref_mut initv).1 0#usize
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok ((alloc.vec.Vec.deref_mut initv).2 s))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (alloc.vec.Vec (aspis_core.r0.domain.Point aspis_core.field.M31))
              (core.convert.FromSame aspis_core.r0.Error) residual) = _ at hdp
        rw [hloop] at hdp
        have hdp' : (ok (core.result.Result.Ok ((alloc.vec.Vec.deref_mut initv).2 out)) :
            Result (core.result.Result _ aspis_core.r0.Error)) =
            ok (core.result.Result.Ok xyVec) := by
          simpa [Bind.bind, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] using hdp
        have hxy_eq : (alloc.vec.Vec.deref_mut initv).2 out = xyVec := by
          have h1 : core.result.Result.Ok ((alloc.vec.Vec.deref_mut initv).2 out) =
              core.result.Result.Ok xyVec := Result.ok_injective hdp'
          cases h1; rfl
        rw [← hxy_eq]
        exact ⟨hout_len, hout_val⟩
    obtain ⟨⟨r1, levels0⟩, htr, hnew⟩ := I1.bind_returns _ _ _ hnew
    obtain ⟨r2, hmap, hnew⟩ := I1.bind_returns _ _ _ hnew
    cases r2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hnew
    | Ok _ =>
      have hl0_empty : levels0.val = [] := by
        cases r1 with
        | Ok _ =>
          have hc := contents _ _ _ _ _ htr
          simpa [alloc.vec.Vec.new] using hc
        | Err _ =>
          simp [core.result.Result.map_err,
            host_commitment.EncodingDomain.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once] at hmap
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hnew
      obtain ⟨rfl1, hfl, hnew⟩ := I1.bind_returns _ _ _ hnew
      cases rfl1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hnew
      | Ok lvl0 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hnew
        have hlvl0 : lvl0.val.length = 2 ^ 18 ∧
            ∀ u, u < 2 ^ 18 → CanonM31 lvl0.val[u]! ∧
              PVQM31.absM31 lvl0.val[u]! = (circleGen ^ (2 * (1024 + 4096 * Native.rev18 u))).re := by
          unfold host_commitment.domain_first_level at hfl
          rw [fibre_count_eq platform] at hfl; simp only [bind_ok] at hfl
          obtain ⟨rf, hfill, hfl⟩ := I1.bind_returns _ _ _ hfl
          cases rf with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hfl
          | Ok initv =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hfl
            have h262 : (262144#usize).val = 2 ^ 18 := rfl
            have hinit_len : initv.val.length = 2 ^ 18 := by
              have h1 := heap_filled_ok_len _ _ _ (by simp [aspis_core.field.M31.Insts.CoreMarkerCopy,
                aspis_core.field.M31.Insts.CoreCloneClone.clone]) _ hfill
              rw [h1, h262]
            have hxy_re : ∀ u, u < 2 ^ 18 → CanonM31 (alloc.vec.Vec.deref xyVec).val[u]!.x ∧
                PVQM31.absM31 (alloc.vec.Vec.deref xyVec).val[u]!.x =
                  (circleGen ^ (1024 + 4096 * Native.rev18 u)).re := by
              intro u hu
              have h1 := hxy.2 u hu
              refine ⟨by simpa [alloc.vec.Vec.deref] using h1.1, ?_⟩
              have h2 : FieldInstanceVb.embed (PVQM31.absM31 xyVec.val[u]!.x) =
                  FieldInstanceVb.embed (circleGen ^ (1024 + 4096 * Native.rev18 u)).re := by
                have hq := congrArg Prod.fst h1.2.2
                exact hq
              simpa [alloc.vec.Vec.deref] using FieldInstanceVb.embed_injective h2
            have hlen_eq : 262144#usize = Slice.len (alloc.vec.Vec.deref xyVec) := by
              apply UScalar.eq_of_val_eq
              rw [h262]; simpa [Slice.len, alloc.vec.Vec.deref] using hxy.1.symm
            rw [hlen_eq] at hfl
            obtain ⟨out0, hloop, hout0_len, hout0_val⟩ := domain_first_level_loop_ok platform
              (alloc.vec.Vec.deref xyVec) (by simpa [alloc.vec.Vec.deref] using hxy.1) hxy_re
              (2 ^ 18) initv 0#usize hinit_len
              (by simp) (fun i hi => by simp at hi)
            rw [hloop] at hfl; simp only [bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at hfl
            subst hfl
            exact ⟨hout0_len, hout0_val⟩
        obtain ⟨levels1, hpush, hpush_val⟩ := I2.spec_to_ok29
          (alloc.vec.Vec.push_spec levels0 lvl0 (by
            have hm := PlatformWord.usize_max_ge
            rw [hl0_empty]; simp; omega))
        rw [hpush] at hnew; simp only [bind_ok] at hnew
        obtain ⟨rapp, happ, hnew⟩ := I1.bind_returns _ _ _ hnew
        cases rapp with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hnew
        | Ok levelsAll =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Result.ok.injEq,
            core.result.Result.Ok.injEq] at hnew
          subst hnew
          have hall := domain_append_levels_ok platform 8 levels1 0#usize levelsAll
            (by simp) (by rw [hpush_val, hl0_empty]; simp)
            (fun d hd => by
              have hd0 : d = 0 := by simp at hd; exact hd
              subst hd0
              have hget : levels1.val[0]! = lvl0 := by rw [hpush_val, hl0_empty]; rfl
              rw [hget]
              simpa using hlvl0)
            happ
          refine
            { xy_len := hxy.1
              xy_val := hxy.2
              levels_len := hall.1
              level_len := fun d hd => (hall.2 d hd).1
              level_canon := fun d hd u hu => ((hall.2 d hd).2 u hu).1
              level0_val := fun u hu => ?_
              level_step := fun d hd u hu => ?_ }
          · have h0 := ((hall.2 0 (by omega)).2 u hu).2
            simp only [Nat.zero_add, pow_one, pow_zero, one_mul] at h0
            rw [h0, circleGen_pow_double_re]
            unfold Native.queryPoint Native.circlePower
            simp only [map_sub, map_mul, map_ofNat, map_one]
            rfl
          · have hd_val := ((hall.2 d (by omega)).2 u hu).2
            have hd1_val := ((hall.2 (d + 1) (by omega)).2 (u / 2) (by
              have : 2 ^ (18 - d) = 2 * 2 ^ (18 - (d + 1)) := by
                rw [show 18 - d = (18 - (d + 1)) + 1 by omega, Nat.pow_succ]; ring
              omega)).2
            rw [hd_val, hd1_val]
            have h_even_odd : (circleGen ^ (2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * (u / 2))))).re =
                2 * (circleGen ^ (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * u)))).re *
                    (circleGen ^ (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * u)))).re - 1 := by
              rw [← circleGen_pow_double_re]
              by_cases heven : u % 2 = 0
              · have hu_eq : 2 ^ (d + 1) * (u / 2) = 2 ^ d * u := by
                  rw [Nat.pow_succ, Nat.mul_assoc]; congr 1; omega
                have hpow_eq : 2 * (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * u))) =
                    2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * (u / 2))) := by
                  rw [hu_eq, ← Nat.mul_assoc, show 2 * 2 ^ (d + 1) = 2 ^ (d + 2) by rw [Nat.pow_succ]; ring]
                rw [hpow_eq]
              · have hu_eq : u = 2 * (u / 2) + 1 := by omega
                have hrev_step : Native.rev18 (2 ^ d * u) =
                    Native.rev18 (2 ^ d * (2 * (u / 2))) + 2 ^ (17 - d) := by
                  conv_lhs => rw [hu_eq]
                  exact rev18_add_pow2 d (u / 2) hd (by omega)
                have harg : 2 ^ d * (2 * (u / 2)) = 2 ^ (d + 1) * (u / 2) := by
                  rw [Nat.pow_succ]; ring
                have hexp_eq : 2 * (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * u))) =
                    2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * (u / 2))) + 2 * 2 ^ 30 := by
                  rw [hrev_step, harg]
                  have h1 : 2 * 2 ^ (d + 1) = 2 ^ (d + 2) := by rw [Nat.pow_succ]; ring
                  have h2 : 2 ^ (d + 2) * (4096 * 2 ^ (17 - d)) = 2 * 2 ^ 30 := by
                    have : 4096 = 2 ^ 12 := by decide
                    rw [this, ← Nat.pow_add, ← Nat.pow_add]
                    have : d + 2 + (12 + (17 - d)) = 31 := by omega
                    rw [this]; decide
                  calc 2 * (2 ^ (d + 1) * (1024 + 4096 * (Native.rev18 (2 ^ (d + 1) * (u / 2)) + 2 ^ (17 - d))))
                      = 2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * (u / 2))) +
                        2 ^ (d + 2) * (4096 * 2 ^ (17 - d)) := by rw [← Nat.mul_assoc, h1]; ring
                    _ = 2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * (u / 2))) + 2 * 2 ^ 30 := by
                        rw [h2]
                rw [hexp_eq, pow_add circleGen,
                  show circleGen ^ (2 * 2 ^ 30) = (circleGen ^ 2 ^ 30) ^ 2 by rw [← pow_mul, Nat.mul_comm],
                  circleGen_pow_2_30]
                simp
            rw [h_even_odd]
            simp only [map_sub, map_mul, map_ofNat, map_one]

end PTOP.R2L.Glue
