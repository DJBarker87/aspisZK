import Boundary10
import Geometry9

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover alloc.vec V2.Prover9
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.trace_v4
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

abbrev pinnedSort : SortOp := @core.slice.Slice.sort_unstable
abbrev pinnedDedup : DedupOp := @Vec.dedup

def Returned (a : Fill.Flags) : Prop :=
  ∃ rows ys zs, Endpoints rows ∧ sort16 pinnedSort (Vec.deref_mut rows).1 = Result.ok ys ∧
    dedup16 pinnedDedup ((Vec.deref_mut rows).2 ys) = Result.ok zs ∧
    active_rows (Vec.deref zs) = Result.ok a

theorem active_iff (a : Fill.Flags) :
    pool_v1_pair_forest_copy_active_rows = Result.ok (.Ok a) ↔ Returned a := by
  unfold pool_v1_pair_forest_copy_active_rows
  constructor
  · intro h
    obtain ⟨r,hr,h⟩ := bind_result h
    cases r with
    | Err e =>
      simp only [core.result.Result.map,bind_ok,core.result.Result.map_err] at h
      obtain ⟨_,_,eq⟩ := bind_result h
      cases Result.ok_injective eq
    | Ok zs =>
      rw [← pinned_enum] at hr
      obtain ⟨rows,ys,he,hs,hd⟩ := (enum_iff _ _ _).mp hr
      refine ⟨rows,ys,zs,he,hs,hd,?_⟩
      simp only [core.result.Result.map] at h
      obtain ⟨_,hmap,h⟩ := bind_result h
      obtain ⟨b,hb,eq⟩ := bind_result hmap
      rw [← Result.ok_injective eq] at h
      have e : b = a := core.result.Result.Ok.inj (Result.ok_injective h)
      exact e ▸ hb
  · rintro ⟨rows,ys,zs,he,hs,hd,hz⟩
    have hr := (enum_iff pinnedSort pinnedDedup zs).mpr ⟨rows,ys,he,hs,hd⟩
    rw [← pinned_enum,hr,bind_ok]
    simp only [core.result.Result.map,core.result.Result.map_err,
      pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024.call_once,
      hz]
    have b {α β : Type} (x : α) (f : α → Result β) : (Result.ok x >>= f) = f x := bind_ok x f
    simp only [b,bind_ok]

theorem counts_iff : Fill.Counts ↔
    (∃ c : Vec TraceCell, pool_v1_pair_forest_relation_free_mask_cells_v1 = Result.ok (.Ok c) ∧
      c.val.length = 3773) ∧
    ∃ a, Returned a ∧ Fill.inactiveCount a 1024 0#usize = 810 := by
  simp only [Fill.Counts,active_iff]

theorem mask_needs_rows {H : Type} (alg : aspis_core.digest.Digest32 H) (hash : H)
    (binding digest nonce entropy : Block) (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (run : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      hash binding (attemptContext digest nonce) entropy
      { statement_digest := digest, mask_nonce := nonce, consumed := false } =
      Result.ok (.Ok mat,pr)) : ∃ a, Returned a := by
  unfold build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref at run
  rw [ite_eq_right (by simp [attemptContext]),ite_eq_right (by simp [attemptContext])] at run
  obtain ⟨r,_,run⟩ := bind_result run
  obtain ⟨r',_,run⟩ := bind_result run
  cases r' with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨r,hr,run⟩ := bind_result run
    cases r with
    | Ok a => exact ⟨a,(active_iff a).mp hr⟩
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

#print axioms active_iff
#print axioms counts_iff
#print axioms mask_needs_rows
end
end V2.Prover10
