import Necessary10

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7 V2.Prover8 V2.Compose
open alloc.vec
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem unique_endpoints {x y : Vec U16} (hx : Endpoints x) (hy : Endpoints y) : x = y := by
  obtain ⟨s,es,ex⟩ := hx
  obtain ⟨t,et,ey⟩ := hy
  have e := core.result.Result.Ok.inj (Result.ok_injective (es.symm.trans et))
  subst t
  exact Result.ok_injective (ex.symm.trans ey)

def exclude (x : Slice U16) : SortOp := fun {T} ord ys =>
  if h : T = U16 then
    if h ▸ ys = x then .div else core.slice.Slice.sort_unstable ord ys
  else core.slice.Slice.sort_unstable ord ys

theorem untouched (x : Slice U16) {T : Type} (ord : core.cmp.Ord T) (ys : Slice T)
    (hne : ¬ HEq ys x) : exclude x ord ys = core.slice.Slice.sort_unstable ord ys := by
  unfold exclude
  split
  · rename_i h
    subst T
    exact ite_eq_right (fun e => hne (heq_of_eq e))
  · rfl

theorem still_pinned (lib : Pinned) (x : Slice U16) :
    All (at32 pinned (@exclude x) pinnedDedup) aspis_prover.host_hashv
      (@core.iter.traits.iterator.Iterator.any.default) := by
  have eq : exclude x core.cmp.OrdU32 = pinned.sort := by
    funext ys
    simp only [exclude,dite_eq_right (Ne.symm widths)]
    rfl
  unfold at32
  rw [eq]
  exact lib

theorem blocked {rows : Vec U16} (e : Endpoints rows) (d : DedupOp) (zs : Vec U16) :
    enumerate (@exclude rows.slice) d ≠ Result.ok (.Ok zs) := by
  intro h
  obtain ⟨rs,_,he,hs,_⟩ := (enum_iff _ _ _).mp h
  have eq := unique_endpoints he e
  subst rs
  simp [sort16,exclude,Vec.deref_mut] at hs

/-- If issuance holds, there is a unique input where the sort must terminate.
Changing just that input precludes enumeration and preserves all contracts. -/
theorem single_input (lib : Pinned) {p} (h : Fixture.Issued p) :
    ∃ rows : Vec U16, Endpoints rows ∧
      (∃ ys, sort16 pinnedSort rows.slice = Result.ok ys) ∧
      All (at32 pinned (@exclude rows.slice) pinnedDedup) aspis_prover.host_hashv
        (@core.iter.traits.iterator.Iterator.any.default) ∧
      ∀ zs, enumerate (@exclude rows.slice) pinnedDedup ≠ Result.ok (.Ok zs) := by
  obtain ⟨_,rs,ys,_,he,hs,_⟩ := issued_needs_rows h
  exact ⟨rs,he,⟨ys,hs⟩,still_pinned lib _,blocked he pinnedDedup⟩

#print axioms unique_endpoints
#print axioms untouched
#print axioms still_pinned
#print axioms blocked
#print axioms single_input
end
end V2.Prover10
