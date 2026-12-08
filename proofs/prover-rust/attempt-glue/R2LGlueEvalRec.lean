import R2LGlueCodeField

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

/-- **Main Polynomial Evaluation Theorem**: `host_commitment.EncodingDomain.evaluate`
computes `ProtocolRecords.lineEval` at `dom.levels[depth][u]` for every `u < 2^(18 - depth)`. -/
theorem evaluate_val {T : Type} [Inhabited T]
    {inst : aspis_core.r0.scalar.CodeField T} {canon : T → Prop} {abs : T → FieldInstance54.QM31}
    (hrel : CodeFieldRel inst canon abs)
    (platform : I1.PlatformWord64)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (dom : host_commitment.EncodingDomain) (hdom : DomainValuesOk dom) :
    ∀ (k : Nat) (depth : Usize) (coeffs : Slice T) (out : alloc.vec.Vec T),
      depth.val + k = 8 →
      coeffs.val.length = 2 ^ k →
      (∀ i, i < 2 ^ k → canon coeffs.val[i]!) →
      host_commitment.EncodingDomain.evaluate inst dom coeffs depth = ok (.Ok out) →
      out.val.length = 2 ^ (18 - depth.val) ∧
      ∀ u, u < 2 ^ (18 - depth.val) → canon out.val[u]! ∧
        abs out.val[u]! = lineEval (fun i : Fin (2 ^ k) => abs coeffs.val[i.val]!)
          (FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[depth.val]!).val[u]!)) := by
  intro k
  induction k with
  | zero =>
    intro depth coeffs out hdk hclen hcc hev
    unfold host_commitment.EncodingDomain.evaluate at hev
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec aspis_core.field.M31))
        dom.levels depth = ok dom.levels.val[depth.val]! := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, alloc.vec.Vec.deref]
      obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec dom.levels.slice depth
        (by change depth.val < dom.levels.val.length; rw [hdom.levels_len]; omega))
      rw [hx, hxv, getElem!_pos dom.levels.val depth.val (by rw [hdom.levels_len]; omega)]; rfl
    rw [hidx] at hev; simp only [bind_ok] at hev
    have hlen1 : Slice.len coeffs = 1#usize := by
      apply UScalar.eq_of_val_eq
      have h1 : (1#usize).val = 1 := rfl
      rw [h1]; simpa [Slice.len] using hclen
    rw [ite_eq_left hlen1] at hev
    have hidx0 : Slice.index_usize coeffs 0#usize = ok coeffs.val[0]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, show (0#usize).val = 0 by rfl,
          List.getElem?_eq_getElem (by omega), getElem!_pos coeffs.val 0 (by omega)]
    rw [hidx0] at hev; simp only [bind_ok] at hev
    obtain ⟨hout_len, hout_val⟩ := heap_filled_ok_val contents inst.coremarkerCopyInst
      (alloc.vec.Vec.len dom.levels.val[depth.val]!) coeffs.val[0]!
      (hrel.clone_id coeffs.val[0]!) out hev
    have hvlen : (alloc.vec.Vec.len dom.levels.val[depth.val]!).val = 2 ^ (18 - depth.val) := by
      rw [alloc.vec.Vec.len_val]; exact hdom.level_len depth.val (by omega)
    rw [hvlen] at hout_len hout_val
    refine ⟨hout_len, fun u hu => ?_⟩
    rw [hout_val u hu, lineEval_one]
    exact ⟨hcc 0 (by omega), rfl⟩
  | succ k' ih =>
    intro depth coeffs out hdk hclen hcc hev
    unfold host_commitment.EncodingDomain.evaluate at hev
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec aspis_core.field.M31))
        dom.levels depth = ok dom.levels.val[depth.val]! := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, alloc.vec.Vec.deref]
      obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec dom.levels.slice depth
        (by change depth.val < dom.levels.val.length; rw [hdom.levels_len]; omega))
      rw [hx, hxv, getElem!_pos dom.levels.val depth.val (by rw [hdom.levels_len]; omega)]; rfl
    rw [hidx] at hev; simp only [bind_ok] at hev
    have hne1 : Slice.len coeffs ≠ 1#usize := by
      intro h
      have hv := congrArg UScalar.val h
      have h1 : (1#usize).val = 1 := rfl
      have h2 : (Slice.len coeffs).val = 2 ^ (k' + 1) := by simpa [Slice.len] using hclen
      have hpow : 2 ^ (k' + 1) ≥ 2 := by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k'); omega
      omega
    rw [ite_eq_right hne1] at hev
    have h2v : (2#usize).val = 2 := rfl
    obtain ⟨half, hhalf_eq, hhalf_val⟩ := I2.spec_to_ok29
      (Usize.div_spec (by omega : (2#usize).val ≠ 0) (x := Slice.len coeffs))
    have hhalfv : half.val = 2 ^ k' := by
      rw [hhalf_val, h2v]
      have h2 : (Slice.len coeffs).val = 2 ^ (k' + 1) := by simpa [Slice.len] using hclen
      rw [h2, Nat.pow_succ]; omega
    rw [hhalf_eq] at hev; simp only [bind_ok] at hev
    obtain ⟨z, hz_eq, _, _⟩ := hrel.zero
    rw [hz_eq] at hev; simp only [bind_ok] at hev
    obtain ⟨r0, hfill0, hev⟩ := I1.bind_returns _ _ _ hev
    cases r0 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hev
    | Ok val0 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hev
      have hval0_len : val0.val.length = 2 ^ k' := by
        rw [heap_filled_ok_len _ _ _ (hrel.clone_id z) _ hfill0, hhalfv]
      obtain ⟨r1, hfill1, hev⟩ := I1.bind_returns _ _ _ hev
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hev
      | Ok val1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at hev
        have hval1_len : val1.val.length = 2 ^ k' := by
          rw [heap_filled_ok_len _ _ _ (hrel.clone_id z) _ hfill1, alloc.vec.Vec.len_val]
          exact hval0_len
        have hpow_le : 2 * 2 ^ k' < 2 ^ 63 := by
          have : 2 ^ k' ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        obtain ⟨e', o', hsplit, he'l, ho'l, hsp_val⟩ := split_coefficients_loop_ok platform (2 ^ k') hpow_le
          coeffs (by rw [hclen, Nat.pow_succ]; ring) (2 ^ k') val0.slice val1.slice 0#usize
          hval0_len hval1_len (by simp) (fun i hi => by simp at hi)
        unfold host_commitment.split_coefficients at hev
        simp only [alloc.vec.Vec.deref_mut] at hev
        obtain ⟨⟨e_tmp, o_tmp⟩, hsp, hev⟩ := I1.bind_returns _ _ _ hev
        have hsp_eq : (e_tmp, o_tmp) = (e', o') := Result.ok_injective (hsp.symm.trans hsplit)
        cases hsp_eq
        simp only [lift, bind_ok] at hev
        have hd1 : (Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
          usize_add1_eval platform depth (by omega)
        obtain ⟨r2, hev_e, hev⟩ := I1.bind_returns _ _ _ hev
        cases r2 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hev
        | Ok eval_e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at hev
          obtain ⟨r3, hev_o, hev⟩ := I1.bind_returns _ _ _ hev
          cases r3 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hev
          | Ok eval_o =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hev
            obtain ⟨r4, hfill4, hev⟩ := I1.bind_returns _ _ _ hev
            cases r4 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at hev
            | Ok val6 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at hev
              have hv6_len : val6.val.length = 2 ^ (18 - depth.val) := by
                rw [heap_filled_ok_len _ _ _ (hrel.clone_id z) _ hfill4, alloc.vec.Vec.len_val]
                exact hdom.level_len depth.val (by omega)
              have hderef_back : ∀ (v : alloc.vec.Vec T) (s : Slice T),
                  (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut v).2 s)).val = s.val := by
                intro v s; simp only [alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut, Slice.from_val]; rfl
              have hderef_vec : ∀ (v : alloc.vec.Vec T),
                  (alloc.vec.Vec.deref v).val = v.val := by
                intro v; simp only [alloc.vec.Vec.deref, Slice.from_val]
              obtain ⟨he_len, he_val⟩ := ih (Usize.wrapping_add depth 1#usize)
                (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut val0).2 e')) eval_e
                (by rw [hd1]; omega)
                (by rw [hderef_back]; exact he'l)
                (fun i hi => by
                  rw [hderef_back, (hsp_val i hi).1]; exact hcc (2 * i) (by rw [Nat.pow_succ]; omega))
                hev_e
              obtain ⟨ho_len, ho_val⟩ := ih (Usize.wrapping_add depth 1#usize)
                (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut val1).2 o')) eval_o
                (by rw [hd1]; omega)
                (by rw [hderef_back]; exact ho'l)
                (fun i hi => by
                  rw [hderef_back, (hsp_val i hi).2]; exact hcc (2 * i + 1) (by rw [Nat.pow_succ]; omega))
                hev_o
              rw [hd1] at he_len he_val ho_len ho_val
              have h2m : 2 * 2 ^ (18 - (depth.val + 1)) = 2 ^ (18 - depth.val) := by
                rw [show 18 - depth.val = (18 - (depth.val + 1)) + 1 by omega, Nat.pow_succ]; ring
              have h2m_lt : 2 * 2 ^ (18 - (depth.val + 1)) < 2 ^ 63 := by
                rw [h2m]; have : 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega); omega
              obtain ⟨s10, hmerge, hs10_len, hs10_val⟩ := merge_evaluations_loop_ok hrel platform
                (2 ^ (18 - (depth.val + 1))) h2m_lt
                (alloc.vec.Vec.deref dom.levels.val[depth.val]!)
                (alloc.vec.Vec.deref eval_e) (alloc.vec.Vec.deref eval_o)
                (by rw [h2m]; simpa [alloc.vec.Vec.deref] using hdom.level_len depth.val (by omega))
                (by simpa [alloc.vec.Vec.deref] using he_len)
                (by simpa [alloc.vec.Vec.deref] using ho_len)
                (fun j hj => by
                  rw [h2m] at hj
                  simpa [alloc.vec.Vec.deref] using hdom.level_canon depth.val (by omega) j hj)
                (fun i hi => by simpa [alloc.vec.Vec.deref] using (he_val i hi).1)
                (fun i hi => by simpa [alloc.vec.Vec.deref] using (ho_val i hi).1)
                (2 * 2 ^ (18 - (depth.val + 1))) val6.slice 0#usize
                (by rw [h2m]; exact hv6_len) (by simp) (fun i hi => by simp at hi)
              unfold host_commitment.merge_evaluations at hev
              obtain ⟨s10', hmg, hev⟩ := I1.bind_returns _ _ _ hev
              have hmg_eq : s10' = s10 := Result.ok_injective (hmg.symm.trans hmerge)
              subst hmg_eq
              have hout_eq : (alloc.vec.Vec.deref_mut val6).2 s10' = out := by
                have h1 : core.result.Result.Ok ((alloc.vec.Vec.deref_mut val6).2 s10') =
                    core.result.Result.Ok out := Result.ok_injective hev
                cases h1; rfl
              have hout_val_eq : ((alloc.vec.Vec.deref_mut val6).2 s10').val = s10'.val := by
                simp only [alloc.vec.Vec.deref_mut]; rfl
              rw [← hout_eq, hout_val_eq]
              refine ⟨by rw [← h2m]; exact hs10_len, fun u hu => ?_⟩
              have hu' : u < 2 * 2 ^ (18 - (depth.val + 1)) := by omega
              obtain ⟨hc_u, hv_u⟩ := hs10_val u hu'
              refine ⟨hc_u, ?_⟩
              have hu2 : u / 2 < 2 ^ (18 - (depth.val + 1)) := by omega
              have hstep := hdom.level_step depth.val (by omega) u hu
              rw [hv_u]
              have hderef_m31 : (alloc.vec.Vec.deref dom.levels.val[depth.val]!).val =
                  (dom.levels.val[depth.val]!).val := by
                simp only [alloc.vec.Vec.deref, Slice.from_val]
              rw [hderef_m31, hderef_vec eval_e, hderef_vec eval_o]
              have hea : abs eval_e.val[u / 2]! =
                  lineEval (fun i : Fin (2 ^ k') => abs coeffs.val[2 * i.val]!)
                    (2 * FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[depth.val]!).val[u]!) *
                         FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[depth.val]!).val[u]!) - 1) := by
                have h1 := (he_val (u / 2) hu2).2
                rw [hstep] at h1
                have harg : (fun i : Fin (2 ^ k') =>
                    abs (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut val0).2 e')).val[i.val]!) =
                    (fun i : Fin (2 ^ k') => abs coeffs.val[2 * i.val]!) := by
                  funext i; rw [hderef_back, (hsp_val i.val i.isLt).1]
                rw [harg] at h1; exact h1
              have hob : abs eval_o.val[u / 2]! =
                  lineEval (fun i : Fin (2 ^ k') => abs coeffs.val[2 * i.val + 1]!)
                    (2 * FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[depth.val]!).val[u]!) *
                         FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[depth.val]!).val[u]!) - 1) := by
                have h1 := (ho_val (u / 2) hu2).2
                rw [hstep] at h1
                have harg : (fun i : Fin (2 ^ k') =>
                    abs (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut val1).2 o')).val[i.val]!) =
                    (fun i : Fin (2 ^ k') => abs coeffs.val[2 * i.val + 1]!) := by
                  funext i; rw [hderef_back, (hsp_val i.val i.isLt).2]
                rw [harg] at h1; exact h1
              rw [hea, hob]
              have hsplit_le := lineEval_split (2 ^ k')
                (fun i : Fin (2 * 2 ^ k') => abs coeffs.val[i.val]!)
                (FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[depth.val]!).val[u]!))
              have hpow_eq : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; ring
              rw [← hsplit_le]
              -- Reindex `Fin (2 * 2^k')` to `Fin (2^(k'+1))`
              unfold lineEval
              refine Finset.sum_bij (fun (i : Fin (2 * 2 ^ k')) _ => ⟨i.val, by omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun _ _ => rfl)

end PTOP.R2L.Glue
