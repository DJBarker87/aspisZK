import I2Closures9
import StdReserveRow
import ReserveAttachment8
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairCopyRowLinkV1 := ⟨⟨.OwnerOutput,0#u16,0#u16⟩⟩

def NoPath9 (v : alloc.vec.Vec PoolV1PairCopyRowLinkV1) : Prop :=
  ∀ x ∈ v.val, familyOf x.kind ≠ .path

theorem push_noPath9 v x out (hv : NoPath9 v) (hx : familyOf x.kind ≠ .path)
    (h : alloc.vec.Vec.push v x = ok out) : NoPath9 out := by
  intro y hy
  rw [vec_push_eq v out x h] at hy
  rcases List.mem_append.mp hy with ho | hn
  · exact hv y ho
  · simpa only [List.mem_singleton.mp hn] using hx

theorem stripped_noPath9 scheduled v i out (hv : NoPath9 v)
    (h : links_without_private_paths_loop scheduled v i = ok out) : NoPath9 out := by
  apply I1.loop_return_invariant
    (fun s => links_without_private_paths_loop.body scheduled s.1 s.2)
    (fun s => NoPath9 s.1) (fun s => NoPath9 s) ?_ (v,i) hv out h
  rintro ⟨buf,i⟩ hi res hh
  unfold links_without_private_paths_loop.body at hh
  dsimp only at hi hh
  split at hh
  · obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    cases hk : x.kind <;> simp only [hk,bind_ok,Bool.false_eq_true,Bool.true_eq,↓reduceIte, Aeneas.Std.uncurry] at hh
    all_goals
      first
      | (obtain ⟨next,hpush,hh⟩ := I1.bind_returns _ _ _ hh
         simp only [lift,bind_ok] at hh
         cases Result.ok_injective hh
         apply push_noPath9 _ _ _ hi (by simp [familyOf]) hpush)
      | (simp only [lift,bind_ok] at hh
         cases Result.ok_injective hh
         exact hi)
  · cases Result.ok_injective hh
    exact hi

/-- Updating addresses leaves kind-based invariants intact. -/
theorem mut_noPath9 v i x back (hv : NoPath9 v)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyRowLinkV1) v i = ok (x,back))
    y (hy : y.kind = x.kind) : NoPath9 (back y) := by
  simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,Slice.index_mut_usize] at h
  obtain ⟨⟨z,b⟩,hz,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z',hz',hz⟩ := I1.bind_returns _ _ _ hz
  cases Result.ok_injective hz
  cases Result.ok_injective h
  have vr : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyRowLinkV1) v i = ok z := hz'
  obtain ⟨bound,eq⟩ := vec_index_read v i z vr
  have zm : z ∈ v.val := by
    rw [eq, List.getElem!_of_getElem? (List.getElem?_eq_getElem bound)]
    exact List.getElem_mem bound
  have yn : familyOf y.kind ≠ .path := by rw [hy]; exact hv z zm
  intro a ha
  simp only [alloc.vec.Vec.val, Slice.set, Slice.setAtNat, Slice.from_val] at ha
  rcases List.mem_or_eq_of_mem_set ha with hold | eq
  · exact hv a hold
  · simpa only [eq] using yn

#print axioms stripped_noPath9
#print axioms mut_noPath9
end I2
