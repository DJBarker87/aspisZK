import Mark11
import Ids11
import Dedup11
import Columns11
import Total11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open V2.Prover10 V2.Prover9 aspis_prover.state_only_hiding
attribute [local irreducible] numbers ids forestSchedule sorted unique

theorem schedule (lib : TryReserveExactSpec) :
    ∃ links, build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok links) ∧
      links.val.length = 136 ∧ links.val.flatMap pairEnds = numbers := by
  have h := schedule_eq
  unfold readSchedule at h
  cases e : forestSchedule with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    cases r with
    | Err => cases h
    | Ok links =>
      have eq : some (links.val.length,links.val.flatMap pairEnds) = some (136,numbers) := h
      exact ⟨links,forestSchedule_ok lib _ e,Prod.mk.inj (Option.some.inj eq)⟩

theorem raw (lib : TryReserveExactSpec) : ∃ v, Endpoints v ∧ v.val = numbers := by
  obtain ⟨links,hl,len,num⟩ := schedule lib
  obtain ⟨v,hv,eq⟩ := enumerate_pairs links len 0#usize (Vec.new U16) links.val
    (by simp) (by simp) (by decide)
  exact ⟨v,⟨links,hl,hv⟩,by simpa [num] using eq⟩

theorem enumeration {O} (lib : PinnedAt11 O) :
    ∃ z, pool_v1_pair_forest_copy_active_rows_v1 = ok (.Ok z) ∧ z.val = ids := by
  obtain ⟨v,hv,eq⟩ := raw (old lib).reserve_eq
  obtain ⟨s,d,n,m⟩ := sort_dedup lib.toSliceSortUnstableU16Spec lib.toVecDedupSpec v
  let z := unique (Vec.mk (sorted v.slice))
  have p : z.val.Perm ids := by
    apply (List.perm_ext_iff_of_nodup n
      (isSorted.imp (S := fun a b => a ≠ b) (by intro a b h e; subst a; exact Nat.lt_irrefl _ h))).mpr
    intro x
    rw [m,eq,same]
  have ord : z.val.Pairwise (fun a b => a.val < b.val) := by
    unfold z unique
    rw [Vec.from_val]
    exact strict _ (sorted_ok v.slice).2
  refine ⟨z,?_,List.Perm.eq_of_pairwise
    (fun _ _ _ _ l r => False.elim (lt_asymm l r)) ord isSorted p⟩
  rw [← pinned_enum]
  exact (enum_iff _ _ _).mpr ⟨v,_,hv,s,d⟩

theorem counts {O} (lib : PinnedAt11 O) : Fill.Counts := by
  obtain ⟨links,hl,_⟩ := schedule (old lib).reserve_eq
  obtain ⟨cells,hc,l⟩ := count_all lib.toIteratorAnySpec 16 0 (Vec.new _) rfl
    (by simp) free_total
  obtain ⟨z,hz,ez⟩ := enumeration lib
  have sn : ids.Nodup := isSorted.imp (by intro a b h e; subst a; exact Nat.lt_irrefl _ h)
  have ed : (Vec.deref z).val = ids := (vec_deref_val z).trans ez
  obtain ⟨a,ha,ia⟩ := flag_count (Vec.deref z) (ed ▸ id_count)
    (by rw [ed]; exact size_bound) (by rw [ed]; exact sn)
  refine ⟨⟨cells,?_,l⟩,a,?_,ia⟩
  · unfold pool_v1_pair_forest_relation_free_mask_cells_v1
    rw [hl,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    unfold POOL_V1_PAIR_TRACE_COLUMNS
    exact (congrArg (fun r => Aeneas.Std.bind r (fun c => ok (core.result.Result.Ok c))) hc).trans
      (bind_ok _ _)
  · rw [← pinned_enum] at hz
    obtain ⟨v,y,hv,s,d⟩ := (enum_iff _ _ _).mp hz
    exact (active_iff a).mpr ⟨v,y,z,hv,s,d,ha⟩

#print axioms schedule
#print axioms raw
#print axioms enumeration
#print axioms counts
end
end V2.Prover11
