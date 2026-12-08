import PlatformWord
import R2LGlueDomainBuild
import R2LGlueStage14Values

/-!
# FixClosureDomainNew — Proof of `EncodingDomain.new` Success & `DomainLevelsOk` (Audit 28 HIGH-4)

Discharges `Stage4AllocSuccess.domain_new` (`R2LGlueStage14Values.lean:35-36`):
proves `∃ domain : host_commitment.EncodingDomain, host_commitment.EncodingDomain.new = ok (.Ok domain) ∧ PTOP.R2L.X8.DomainLevelsOk domain`
from `Vec.try_reserve_exact` allocation hypotheses only (plus `PlatformWord64`,
`StdU32ReverseBitsRow`, and `StdTryReserveExactContents`, which are already
present in `privacy_many_payments_emitted_rust`).

Restates `Stage4AllocSuccess` as `PTOP.R2L.FixClosure.Stage4AllocSuccess`, whose
fields are exclusively `alloc.vec.Vec.try_reserve_exact` host-RAM allocations.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.FixClosure

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.X8 PTOP.Satisfier PTOP.Satisfier.Native

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited (aspis_core.r0.domain.Point aspis_core.field.M31) :=
  ⟨{ x := aspis_core.field.M31.ZERO, y := aspis_core.field.M31.ZERO }⟩

/-- Pure host-RAM allocation hypotheses for Stage 4 (`Vec.try_reserve_exact` only;
no assumed specification of `host_commitment.EncodingDomain.new`). -/
structure Stage4AllocSuccess : Prop where
  salts_reserve : ∃ v : alloc.vec.Vec (Array U8 32#usize),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize = ok (.Ok (), v)
  domain_points_reserve : ∃ v : alloc.vec.Vec (aspis_core.r0.domain.Point aspis_core.field.M31),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (aspis_core.r0.domain.Point aspis_core.field.M31)) 262144#usize =
      ok (.Ok (), v)
  domain_levels_reserve : ∃ v : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.M31)) 9#usize = ok (.Ok (), v)
  domain_level_m31_reserve : ∀ d : Nat, d < 9 → ∀ n : Usize, n.val = 2 ^ (18 - d) →
    ∃ v : alloc.vec.Vec aspis_core.field.M31,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.M31) n = ok (.Ok (), v)

/-- Totality of `aspis_core.r0.heap.filled` from `Vec.try_reserve_exact` succeeding on an empty `Vec`. -/
theorem heap_filled_total_ok {T : Type} (inst : core.marker.Copy T) (n : Usize) (v : T)
    (hclone : inst.cloneInst.clone v = ok v)
    (hres : ∃ vec : alloc.vec.Vec T,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new T) n = ok (.Ok (), vec)) :
    ∃ out : alloc.vec.Vec T,
      aspis_core.r0.heap.filled inst n v = ok (.Ok out) ∧ out.val.length = n.val := by
  obtain ⟨vec, htr⟩ := hres
  obtain ⟨out, hrz, hval⟩ := I2.spec_to_ok29 (alloc.vec.Vec.resize_spec inst.cloneInst vec n v hclone)
  refine ⟨out, ?_, ?_⟩
  · unfold aspis_core.r0.heap.filled
    rw [htr]
    simp [bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hrz]
  · rw [hval]; simp [List.resize]; omega

/-- Totality and value alignment of `host_commitment.domain_points`. -/
theorem domain_points_total_ok (platform : I1.PlatformWord64)
    (hrev : StdU32ReverseBitsRow)
    (hres : ∃ v : alloc.vec.Vec (aspis_core.r0.domain.Point aspis_core.field.M31),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (aspis_core.r0.domain.Point aspis_core.field.M31)) 262144#usize =
        ok (.Ok (), v)) :
    ∃ xyVec : alloc.vec.Vec (aspis_core.r0.domain.Point aspis_core.field.M31),
      host_commitment.domain_points = ok (.Ok xyVec) ∧
      xyVec.val.length = 2 ^ 18 ∧
      ∀ u, u < 2 ^ 18 →
        CanonM31 xyVec.val[u]!.x ∧ CanonM31 xyVec.val[u]!.y ∧
        (FieldInstanceVb.embed (PVQM31.absM31 xyVec.val[u]!.x),
         FieldInstanceVb.embed (PVQM31.absM31 xyVec.val[u]!.y)) = Native.queryPoint u := by
  have h262 : (262144#usize).val = 2 ^ 18 := rfl
  obtain ⟨initv, hfill, hinit_len⟩ := heap_filled_total_ok
    (aspis_core.r0.domain.Point.Insts.CoreMarkerCopy aspis_core.field.M31.Insts.CoreMarkerCopy)
    262144#usize
    { x := aspis_core.field.M31.ZERO, y := aspis_core.field.M31.ZERO }
    (by simp [aspis_core.r0.domain.Point.Insts.CoreMarkerCopy,
      aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone,
      aspis_core.field.M31.Insts.CoreMarkerCopy,
      aspis_core.field.M31.Insts.CoreCloneClone.clone, bind_ok])
    hres
  rw [h262] at hinit_len
  obtain ⟨out, hloop, hout_len, hout_val⟩ := fill_domain_points_loop_ok platform hrev
    (2 ^ 18) (alloc.vec.Vec.deref_mut initv).1 0#usize
    hinit_len (by simp) (fun i hi => by simp at hi)
  refine ⟨(alloc.vec.Vec.deref_mut initv).2 out, ?_, hout_len, hout_val⟩
  unfold host_commitment.domain_points
  rw [fibre_count_eq platform]; simp only [bind_ok]
  rw [hfill]; simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
  change (do
    let (r, s) ← host_commitment.fill_domain_points_loop (alloc.vec.Vec.deref_mut initv).1 0#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok ((alloc.vec.Vec.deref_mut initv).2 s))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec (aspis_core.r0.domain.Point aspis_core.field.M31))
        (core.convert.FromSame aspis_core.r0.Error) residual) = _
  rw [hloop]
  simp [Bind.bind, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

/-- Totality and value alignment of `host_commitment.domain_first_level`. -/
theorem domain_first_level_total_ok (platform : I1.PlatformWord64)
    (xy : Slice (aspis_core.r0.domain.Point aspis_core.field.M31))
    (hxy_len : xy.val.length = 2 ^ 18)
    (hxy_re : ∀ u, u < 2 ^ 18 → CanonM31 xy.val[u]!.x ∧
      PVQM31.absM31 xy.val[u]!.x = (circleGen ^ (1024 + 4096 * Native.rev18 u)).re)
    (hres : ∃ v : alloc.vec.Vec aspis_core.field.M31,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.M31) 262144#usize = ok (.Ok (), v)) :
    ∃ lvl0 : alloc.vec.Vec aspis_core.field.M31,
      host_commitment.domain_first_level xy = ok (.Ok lvl0) ∧
      lvl0.val.length = 2 ^ 18 ∧
      ∀ u, u < 2 ^ 18 → CanonM31 lvl0.val[u]! ∧
        PVQM31.absM31 lvl0.val[u]! = (circleGen ^ (2 * (1024 + 4096 * Native.rev18 u))).re := by
  have h262 : (262144#usize).val = 2 ^ 18 := rfl
  obtain ⟨initv, hfill, hinit_len⟩ := heap_filled_total_ok
    aspis_core.field.M31.Insts.CoreMarkerCopy 262144#usize aspis_core.field.M31.ZERO
    (by simp [aspis_core.field.M31.Insts.CoreMarkerCopy,
      aspis_core.field.M31.Insts.CoreCloneClone.clone])
    hres
  rw [h262] at hinit_len
  have hlen_eq : 262144#usize = Slice.len xy := by
    apply UScalar.eq_of_val_eq
    rw [h262]; simpa [Slice.len] using hxy_len.symm
  obtain ⟨out0, hloop, hout0_len, hout0_val⟩ := domain_first_level_loop_ok platform
    xy hxy_len hxy_re (2 ^ 18) initv 0#usize hinit_len
    (by simp) (fun i hi => by simp at hi)
  refine ⟨out0, ?_, hout0_len, hout0_val⟩
  unfold host_commitment.domain_first_level
  rw [fibre_count_eq platform]; simp only [bind_ok]
  rw [hfill]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [hlen_eq, hloop]; simp only [bind_ok]

/-- Totality and length/value invariant of `host_commitment.domain_append_levels`. -/
theorem domain_append_levels_total_ok (platform : I1.PlatformWord64)
    (hres : ∀ d : Nat, d < 9 → ∀ n : Usize, n.val = 2 ^ (18 - d) →
      ∃ v : alloc.vec.Vec aspis_core.field.M31,
        alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
          (alloc.vec.Vec.new aspis_core.field.M31) n = ok (.Ok (), v)) :
    ∀ (k : Nat) (levels : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31)) (depth : Usize),
      depth.val + k = 8 →
      levels.val.length = depth.val + 1 →
      (∀ d, d ≤ depth.val → (levels.val[d]!).val.length = 2 ^ (18 - d) ∧
        ∀ u, u < 2 ^ (18 - d) → CanonM31 (levels.val[d]!).val[u]! ∧
          PVQM31.absM31 (levels.val[d]!).val[u]! =
            (circleGen ^ (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * u)))).re) →
      ∃ out : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31),
        host_commitment.domain_append_levels levels depth = ok (.Ok out) ∧
        out.val.length = 9 ∧
        ∀ d, d < 9 → (out.val[d]!).val.length = 2 ^ (18 - d) := by
  intro k
  induction k with
  | zero =>
    intro levels depth hdk hlen hpre
    have hd8 : depth = 8#usize := by
      apply UScalar.eq_of_val_eq
      have h8 : (8#usize).val = 8 := rfl
      rw [h8]; omega
    refine ⟨levels, ?_, by omega, fun d hd => (hpre d (by omega)).1⟩
    unfold host_commitment.domain_append_levels
    rw [hd8]; simp
  | succ m ih =>
    intro levels depth hdk hlen hpre
    have hdne8 : depth ≠ 8#usize := by
      intro h
      have h8 : (8#usize).val = 8 := rfl
      have := congrArg UScalar.val h; rw [h8] at this; omega
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec aspis_core.field.M31))
        levels depth = ok levels.val[depth.val]! := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, alloc.vec.Vec.deref]
      obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec levels.slice depth
        (by change depth.val < levels.val.length; omega))
      rw [hx, hxv, getElem!_pos levels.val depth.val (by omega)]
      rfl
    have hprev := hpre depth.val (le_refl _)
    have h2v : (2#usize).val = 2 := rfl
    obtain ⟨q, hq, hqv⟩ := I2.spec_to_ok29 (Usize.div_spec (by omega : (2#usize).val ≠ 0)
      (x := Slice.len (alloc.vec.Vec.deref levels.val[depth.val]!)))
    have hqv' : q.val = 2 ^ (18 - (depth.val + 1)) := by
      rw [hqv, h2v]
      have hlen_s : (Slice.len (alloc.vec.Vec.deref levels.val[depth.val]!)).val =
          (levels.val[depth.val]!).val.length := by
        simp [Slice.len, alloc.vec.Vec.deref]
      rw [hlen_s, hprev.1, show 18 - depth.val = (18 - (depth.val + 1)) + 1 by omega, Nat.pow_succ]
      omega
    obtain ⟨initv, hfill, hinit_len⟩ := heap_filled_total_ok
      aspis_core.field.M31.Insts.CoreMarkerCopy q aspis_core.field.M31.ZERO
      rfl (hres (depth.val + 1) (by omega) q hqv')
    rw [hqv'] at hinit_len
    obtain ⟨vnext, hloop, hvnext_len, hvnext_val⟩ := domain_next_level_loop_ok platform depth.val (by omega)
      (alloc.vec.Vec.deref levels.val[depth.val]!)
      (by simpa [alloc.vec.Vec.deref] using hprev.1)
      (by simpa [alloc.vec.Vec.deref] using hprev.2)
      (2 ^ (18 - (depth.val + 1))) initv 0#usize hinit_len (by simp) (fun i hi => by simp at hi)
    have hnext : host_commitment.domain_next_level (alloc.vec.Vec.deref levels.val[depth.val]!) =
        ok (.Ok vnext) := by
      unfold host_commitment.domain_next_level
      dsimp only
      rw [hq]; simp only [bind_ok]
      rw [hfill]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [hloop]; simp only [bind_ok]
    obtain ⟨levels1, hpush, hpush_val⟩ := I2.spec_to_ok29
      (alloc.vec.Vec.push_spec levels vnext (by
        have hmax := PlatformWord.usize_max_ge
        omega))
    have hd1 : (Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
      usize_add1_val platform depth (by omega)
    obtain ⟨out, hout_eq, hout_len, hout_lvl⟩ := ih levels1 (Usize.wrapping_add depth 1#usize)
      (by rw [hd1]; omega)
      (by rw [hpush_val, List.length_append, hlen, hd1]; simp)
      (fun d hd => by
        rw [hd1] at hd
        by_cases hdeq : d = depth.val + 1
        · subst hdeq
          have hget : levels1.val[depth.val + 1]! = vnext := by
            rw [hpush_val, getElem!_pos _ _ (by rw [List.length_append, hlen]; simp),
                List.getElem_append_right (by omega)]
            simp [hlen]
          rw [hget]; exact ⟨hvnext_len, hvnext_val⟩
        · have hget : levels1.val[d]! = levels.val[d]! := by
            rw [hpush_val, getElem!_pos _ _ (by rw [List.length_append, hlen]; simp; omega),
                List.getElem_append_left (by omega),
                ← getElem!_pos levels.val d (by omega)]
          rw [hget]; exact hpre d (by omega))
    refine ⟨out, ?_, hout_len, hout_lvl⟩
    unfold host_commitment.domain_append_levels
    rw [ite_eq_right hdne8, hidx]; simp only [bind_ok]
    rw [hnext]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hpush]; simp only [lift, bind_ok]
    exact hout_eq

/-- **Audit 28 HIGH-4 Discharge**: `host_commitment.EncodingDomain.new` succeeds and
satisfies `DomainLevelsOk` from pure `Vec.try_reserve_exact` allocation hypotheses. -/
theorem encodingDomain_new_ok (platform : I1.PlatformWord64)
    (hrev : StdU32ReverseBitsRow)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (halloc : Stage4AllocSuccess) :
    ∃ domain : host_commitment.EncodingDomain,
      host_commitment.EncodingDomain.new = ok (.Ok domain) ∧
      PTOP.R2L.X8.DomainLevelsOk domain := by
  obtain ⟨xyVec, hdp, hxy_len, hxy_val⟩ :=
    domain_points_total_ok platform hrev halloc.domain_points_reserve
  obtain ⟨levels0, htr_lvls⟩ := halloc.domain_levels_reserve
  have hl0_empty : levels0.val = [] := by
    have hc := contents _ _ _ _ _ htr_lvls
    simpa [alloc.vec.Vec.new] using hc
  have hxy_re : ∀ u, u < 2 ^ 18 → CanonM31 (alloc.vec.Vec.deref xyVec).val[u]!.x ∧
      PVQM31.absM31 (alloc.vec.Vec.deref xyVec).val[u]!.x =
        (circleGen ^ (1024 + 4096 * Native.rev18 u)).re := by
    intro u hu
    have h1 := hxy_val u hu
    refine ⟨by simpa [alloc.vec.Vec.deref] using h1.1, ?_⟩
    have h2 : FieldInstanceVb.embed (PVQM31.absM31 xyVec.val[u]!.x) =
        FieldInstanceVb.embed (circleGen ^ (1024 + 4096 * Native.rev18 u)).re :=
      congrArg Prod.fst h1.2.2
    simpa [alloc.vec.Vec.deref] using FieldInstanceVb.embed_injective h2
  have h262 : (262144#usize).val = 2 ^ 18 := rfl
  obtain ⟨lvl0, hfl, hlvl0_len, hlvl0_val⟩ := domain_first_level_total_ok platform
    (alloc.vec.Vec.deref xyVec)
    (by simpa [alloc.vec.Vec.deref] using hxy_len)
    hxy_re
    (halloc.domain_level_m31_reserve 0 (by omega) 262144#usize h262)
  obtain ⟨levels1, hpush, hpush_val⟩ := I2.spec_to_ok29
    (alloc.vec.Vec.push_spec levels0 lvl0 (by
      have hmax := PlatformWord.usize_max_ge
      rw [hl0_empty]; simp; omega))
  obtain ⟨levelsAll, happ, hall_len, hall_lvl⟩ := domain_append_levels_total_ok platform
    halloc.domain_level_m31_reserve 8 levels1 0#usize
    (by simp) (by rw [hpush_val, hl0_empty]; simp)
    (fun d hd => by
      have hd0 : d = 0 := by simp at hd; exact hd
      subst hd0
      have hget : levels1.val[0]! = lvl0 := by rw [hpush_val, hl0_empty]; rfl
      rw [hget]
      simpa using And.intro hlvl0_len hlvl0_val)
  refine ⟨{ xy := xyVec, levels := levelsAll }, ?_, ?_⟩
  · unfold host_commitment.EncodingDomain.new
    rw [hdp]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [htr_lvls]; simp only [bind_ok]
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hfl, hpush, happ]
  · refine ⟨by show levelsAll.val.length ≥ 9; omega, fun depth hd => ?_⟩
    have h1 := hall_lvl depth hd
    simpa [getElem!_pos levelsAll.val depth (by omega)] using h1

/-- Bridge from pure-allocation `FixClosure.Stage4AllocSuccess` to legacy
`PTOP.R2L.Glue.Stage4AllocSuccess`, discharging `domain_new` via `encodingDomain_new_ok`. -/
theorem Stage4AllocSuccess.toGlue (platform : I1.PlatformWord64)
    (hrev : StdU32ReverseBitsRow)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (halloc : Stage4AllocSuccess) :
    PTOP.R2L.Glue.Stage4AllocSuccess where
  salts_reserve := by
    obtain ⟨v, htr⟩ := halloc.salts_reserve
    exact ⟨v, htr, by simpa [alloc.vec.Vec.new] using contents _ _ _ _ _ htr⟩
  domain_new := encodingDomain_new_ok platform hrev contents halloc

#print axioms encodingDomain_new_ok
#print axioms Stage4AllocSuccess.toGlue

end PTOP.R2L.FixClosure
end
