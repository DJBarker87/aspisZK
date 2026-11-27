import OccupancyOrigins12
import OccupancyTable12
import TupleSmallTweak12
import TranslatedTagged12
import ScalarForest12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
def ForestOccupancyShape12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .InputSecondCommitment => aspis_statement.pool_v1.pair_trace.tuple_cells 64#usize 8#usize 8#usize true = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 1017#usize 2#usize 8#usize false = ok l.consumer ∧ l.weight=.One
  | .InputSelectedSide => aspis_statement.pool_v1.pair_trace.tuple_cells 913#usize 0#usize 1#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 1017#usize 10#usize 1#usize false = ok l.consumer ∧ l.weight=.One
  | .OutputSecondCommitment => aspis_statement.pool_v1.pair_trace.tuple_cells 523#usize 0#usize 8#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 1018#usize 2#usize 8#usize false = ok l.consumer ∧ l.weight=.PrivateTransferOnly
  | .OutputPairFirst => aspis_statement.pool_v1.pair_trace.tuple_cells 475#usize 0#usize 8#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 540#usize 0#usize 8#usize false = ok l.consumer ∧ l.weight=.PrivateTransferOnly
  | .OutputPairFirstWithdrawal => aspis_statement.pool_v1.pair_trace.tuple_cells 523#usize 0#usize 8#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 540#usize 0#usize 8#usize false = ok l.consumer ∧ l.weight=.WithdrawalOnly
  | .OutputPairSecond => aspis_statement.pool_v1.pair_trace.tuple_cells 1018#usize 2#usize 8#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 528#usize 8#usize 8#usize true = ok l.consumer ∧ l.weight=.One
  | _ => True

theorem forest_occupancy_shape12 (platform : I1.PlatformWord64) legacy scheduled id link
    (oldshape : ∀ l ∈ legacy.val, LegacyOccupancyShape12 l)
    (oldtable : ∀ l ∈ legacy.val, OccupancyTable12 l)
    (hk : familyOf scheduled.kind = .occupancy)
    (h : forest_copy_link legacy scheduled id = ok (.Ok link)) :
    ForestOccupancyShape12 link := by
  have hp : path_kind scheduled.kind = ok false := by
    cases he : scheduled.kind <;> simp_all [familyOf,path_kind]
  unfold forest_copy_link at h
  rw [hp] at h
  simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨o,ho,h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none => simp at h
  | some found =>
    obtain ⟨old,hread,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨hb,hkind⟩ := first_kind_read12 legacy scheduled.kind found ho
    have spec := Slice.index_usize_spec legacy found hb
    rw [hread] at spec
    have he := (Aeneas.Std.WP.spec_ok old).mp spec
    have member : old ∈ legacy.val := by rw [he]; exact List.getElem_mem hb
    have kind : old.kind = scheduled.kind := by rw [he]; exact hkind
    have shape := oldshape old member
    have table := oldtable old member
    obtain ⟨producer,hprod,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨consumer,hcons,h⟩ := I1.bind_returns _ _ _ h
    cases hs : scheduled.kind <;> simp only [hs,familyOf,reduceCtorEq] at hk
    case InputSecondCommitment =>
      simp only [LegacyOccupancyShape12,kind,hs] at shape
      obtain ⟨pp,cc,ww⟩ := shape
      have eqp : producer = old.producer := Result.ok_injective (hprod.symm.trans
        (tuple_small8_tweak12 platform 64#usize 8#usize true old.producer (by decide) pp))
      subst producer
      have pp' := pp
      have cc' := translated_cells12 platform 969#usize 2#usize 8#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 969#usize 1017#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestOccupancyShape12,hs]; exact ⟨pp',cc',ww⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case InputSelectedSide =>
      simp only [LegacyOccupancyShape12,kind,hs] at shape
      obtain ⟨pp,cc,ww⟩ := shape
      simp only [OccupancyTable12,kind,hs] at table
      have roweq : UScalar.cast .Usize old.producer.row = 865#usize := by
        apply UScalar.eq_of_val_eq
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform,table]
        decide
      rw [roweq] at pp
      have pp' := translated_cells12 platform 865#usize 0#usize 1#usize old.producer producer (by decide) (by decide) pp hprod
      rw [shifted_literal12 platform 865#usize 913#usize (by decide) (by decide)] at pp'
      have cc' := translated_cells12 platform 969#usize 10#usize 1#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 969#usize 1017#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestOccupancyShape12,hs]; exact ⟨pp',cc',ww⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case OutputSecondCommitment =>
      simp only [LegacyOccupancyShape12,kind,hs] at shape
      obtain ⟨pp,cc,ww⟩ := shape
      have pp' := translated_cells12 platform 523#usize 0#usize 8#usize old.producer producer (by decide) (by decide) pp hprod
      rw [shifted_literal12 platform 523#usize 523#usize (by decide) (by decide)] at pp'
      have cc' := translated_cells12 platform 970#usize 2#usize 8#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 970#usize 1018#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestOccupancyShape12,hs]; exact ⟨pp',cc',ww⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case OutputPairFirst =>
      simp only [LegacyOccupancyShape12,kind,hs] at shape
      obtain ⟨pp,cc,ww⟩ := shape
      have pp' := translated_cells12 platform 475#usize 0#usize 8#usize old.producer producer (by decide) (by decide) pp hprod
      rw [shifted_literal12 platform 475#usize 475#usize (by decide) (by decide)] at pp'
      have cc' := translated_cells12 platform 540#usize 0#usize 8#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 540#usize 540#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestOccupancyShape12,hs]; exact ⟨pp',cc',ww⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case OutputPairFirstWithdrawal =>
      simp only [LegacyOccupancyShape12,kind,hs] at shape
      obtain ⟨pp,cc,ww⟩ := shape
      have pp' := translated_cells12 platform 523#usize 0#usize 8#usize old.producer producer (by decide) (by decide) pp hprod
      rw [shifted_literal12 platform 523#usize 523#usize (by decide) (by decide)] at pp'
      have cc' := translated_cells12 platform 540#usize 0#usize 8#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 540#usize 540#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestOccupancyShape12,hs]; exact ⟨pp',cc',ww⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case OutputPairSecond =>
      simp only [LegacyOccupancyShape12,kind,hs] at shape
      obtain ⟨pp,cc,ww⟩ := shape
      have pp' := translated_cells12 platform 970#usize 2#usize 8#usize old.producer producer (by decide) (by decide) pp hprod
      rw [shifted_literal12 platform 970#usize 1018#usize (by decide) (by decide)] at pp'
      have eqc : consumer = old.consumer := Result.ok_injective (hcons.symm.trans
        (tuple_small8_tweak12 platform 528#usize 8#usize true old.consumer (by decide) cc))
      subst consumer
      have cc' := cc
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestOccupancyShape12,hs]; exact ⟨pp',cc',ww⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h

theorem registry_occupancy_shape12 (platform : I1.PlatformWord64) registry
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) link
    (hl : link ∈ registry.val) (hk : familyOf link.kind = .occupancy) :
    ForestOccupancyShape12 link := by
  obtain ⟨legacy,schedule,hs,hlegacy,origins⟩ := registry_origins_return12 registry h
  obtain ⟨scheduled,hm,id,hc⟩ := origins link hl
  have kind := forest_kind9 _ _ _ _ hc
  apply forest_occupancy_shape12 platform (alloc.vec.Vec.deref legacy) scheduled id link ?_ ?_ (kind ▸ hk) hc
  · simpa [alloc.vec.Vec.deref,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse] using legacy_occupancy_registry12 legacy hlegacy
  · simpa [alloc.vec.Vec.deref,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse] using legacy_occupancy_table12 platform legacy hlegacy

#print axioms forest_occupancy_shape12
#print axioms registry_occupancy_shape12
end I2
