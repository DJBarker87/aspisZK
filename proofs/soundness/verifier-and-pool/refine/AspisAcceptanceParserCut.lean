import AspisAcceptanceStages
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
noncomputable section

/-- Acceptance reaches prepare with successful header and scan, and retains
its actual output array and actual post-prepare continuation. -/
theorem verify_success_prepare {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (h : verifier.candidate.one_tx.verify_hooked inst «public» proof hash hook =
      .ok (.Ok ())) :
    PackedCallerAdmitted proof ∧ ∃ prepared gout,
      verifier.candidate.one_tx.prepare_packed inst «public» proof hash hook
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) =
          .ok (.Ok prepared,gout) ∧
      joinGeometry inst «public» proof hash hook gout prepared = .ok (.Ok ()) := by
  rw [verify_hooked_stages] at h
  unfold verifyHookedStages at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨r,hh,h⟩ := h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    unfold joinScan at h
    rw [bind_eq_ok_iff] at h
    obtain ⟨r,hs,h⟩ := h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      unfold joinPrepare at h
      simp only [verifier.candidate.one_tx.Hook.note,bind_ok] at h
      rw [bind_eq_ok_iff] at h
      obtain ⟨⟨r,gout⟩,hp,h⟩ := h
      simp only [uncurry] at h
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok prepared =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        exact ⟨⟨hh,hs⟩,prepared,gout,hp,h⟩

/-- The caller's acceptance discharges parser admission rather than assuming
it. Allocation, the model parse, actual scratch-buffer trace and retained
cryptographic continuation follow from round 10's exact equivalence. -/
theorem verify_success_parser_cut {H : Type}
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (h : verifier.candidate.one_tx.verify_hooked inst «public» proof hash hook =
      .ok (.Ok ())) :
    PackedCallerAdmitted proof ∧ ∃ prepared gout scratch p source,
      aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 = .ok (.Ok scratch) ∧
      AspisOneTx.parseSummed (modelBytes proof) = some p ∧
      packedAllocatedParsePath proof scratch source ∧ abstractPackedParsed proof source = p ∧
      PackedContinuationAccepts inst «public» hash hook
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)
        source prepared gout ∧
      joinGeometry inst «public» proof hash hook gout prepared = .ok (.Ok ()) := by
  obtain ⟨ha,prepared,gout,hp,hnext⟩ := verify_success_prepare inst «public» proof hash hook h
  obtain ⟨scratch,p,source,halloc,hparse,hpath,habs,hcont⟩ :=
    (prepare_packed_ok_iff Contract_sliceArrayNe inst «public» proof hash hook
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)
      gout prepared ha).mp hp
  exact ⟨ha,prepared,gout,scratch,p,source,halloc,hparse,hpath,habs,hcont,hnext⟩

#print axioms verify_success_prepare
#print axioms verify_success_parser_cut
end
end AspisRefine.Parser
