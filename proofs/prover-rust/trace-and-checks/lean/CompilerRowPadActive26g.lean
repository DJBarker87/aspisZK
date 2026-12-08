import CompilerRowPadActive26f
import CompilerRowCopyRegistry26
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
local instance : Inhabited PoolV1PairCopyRowLinkV1 := ⟨⟨.OwnerOutput,0#u16,0#u16⟩⟩

theorem active_rows_v1_cover26 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (rows2 : alloc.vec.Vec U16)
    (h : pool_v1_pair_forest_copy_active_rows_v1 = ok (core.result.Result.Ok rows2)) :
    ∀ x ∈ forestModelRows10, x.producer_row ∈ rows2.val ∧ x.consumer_row ∈ rows2.val := by
  unfold pool_v1_pair_forest_copy_active_rows_v1 at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  case Err e => simp at h
  case Ok val =>
    have hv := forest_schedule_on_success26 platform contents val hr
    obtain ⟨rows,hrows,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨⟨s,back⟩,hdm,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨s1,hs1,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨rows3,hd,h⟩ := I1.bind_returns _ _ _ h
    have e3 : rows3 = rows2 := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e3
    have e := Result.ok_injective (by simpa only [lift,bind_ok] using hdm)
    simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at e
    obtain ⟨hs,hb⟩ := e
    obtain ⟨hperm,_⟩ := sortRow s s1 hs1
    have hdd := dedupRow _ _ hd
    have hbv : (back s1).val = s1.val := by
      rw [← hb]; rfl
    have memchain : ∀ y, y ∈ rows.val → y ∈ rows3.val := by
      intro y hy
      rw [hdd,hbv,mem_dedupConsec26,hperm.mem_iff,← hs]
      exact hy
    have cover := active_rows_loop_cover26 platform val _ rows hrows
    intro x hx
    obtain ⟨k,hk,hkx⟩ := List.getElem_of_mem hx
    have hvl : val.val = forestModelRows10 := by
      rw [hv]; unfold forestVec10; exact Slice.from_val _ _
    have hk' : k < val.val.length := by rw [hvl]; exact hk
    have := cover k hk'
    have hk2 : val.val[k]! = x := by
      rw [getElem!_pos val.val k hk']; exact (List.getElem_of_eq hvl hk').trans hkx
    rw [hk2] at this
    exact ⟨memchain _ this.1,memchain _ this.2⟩
end I3
