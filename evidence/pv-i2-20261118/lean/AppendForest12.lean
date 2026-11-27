import AppendOrigins12
import AppendTable12
import TupleSmallTweak12
import ScalarForest12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
theorem forest_append_shape12 (platform : I1.PlatformWord64) legacy scheduled id link
    (oldshape : ∀ l ∈ legacy.val, LegacyAppendShape12 l)
    (oldtable : ∀ l ∈ legacy.val, AppendTable12 l)
    (hk : familyOf scheduled.kind = .append)
    (h : forest_copy_link legacy scheduled id = ok (.Ok link)) :
    LegacyAppendShape12 link ∧ AppendTable12 link := by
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
    case AppendCurrentLeft n =>
      simp only [LegacyAppendShape12,AppendTable12,kind,hs] at shape table
      obtain ⟨pp,cc,ww⟩ := shape
      have bounds : old.producer.row.val < 864 ∧ old.consumer.row.val < 864 := by omega
      have rp : (UScalar.cast .Usize old.producer.row).val < 864 := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        omega
      have rc : (UScalar.cast .Usize old.consumer.row).val < 864 := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        omega
      have ip := tuple_small8_tweak12 platform _ 0#usize false old.producer rp pp
      have ic := tuple_small8_tweak12 platform _ 0#usize false old.consumer rc cc
      have ep : producer = old.producer := Result.ok_injective (hprod.symm.trans ip)
      have ec : consumer = old.consumer := Result.ok_injective (hcons.symm.trans ic)
      subst producer
      subst consumer
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [LegacyAppendShape12,AppendTable12,hs]; exact ⟨⟨pp,cc,ww⟩,table⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case AppendCurrentRight n =>
      simp only [LegacyAppendShape12,AppendTable12,kind,hs] at shape table
      obtain ⟨pp,cc,ww⟩ := shape
      have bounds : old.producer.row.val < 864 ∧ old.consumer.row.val < 864 := by omega
      have rp : (UScalar.cast .Usize old.producer.row).val < 864 := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        omega
      have rc : (UScalar.cast .Usize old.consumer.row).val < 864 := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        omega
      have ip := tuple_small8_tweak12 platform _ 0#usize false old.producer rp pp
      have ic := tuple_small8_tweak12 platform _ 8#usize true old.consumer rc cc
      have ep : producer = old.producer := Result.ok_injective (hprod.symm.trans ip)
      have ec : consumer = old.consumer := Result.ok_injective (hcons.symm.trans ic)
      subst producer
      subst consumer
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [LegacyAppendShape12,AppendTable12,hs]; exact ⟨⟨pp,cc,ww⟩,table⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
theorem registry_append_shape12 (platform : I1.PlatformWord64) registry
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) link
    (hl : link ∈ registry.val) (hk : familyOf link.kind = .append) :
    LegacyAppendShape12 link ∧ AppendTable12 link := by
  obtain ⟨legacy,schedule,hs,hlegacy,origins⟩ := registry_origins_return12 registry h
  obtain ⟨scheduled,hm,id,hc⟩ := origins link hl
  have kind := forest_kind9 _ _ _ _ hc
  apply forest_append_shape12 platform (alloc.vec.Vec.deref legacy) scheduled id link ?_ ?_ (kind ▸ hk) hc
  · simpa [alloc.vec.Vec.deref,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse] using legacy_append_registry12 legacy hlegacy
  · simpa [alloc.vec.Vec.deref,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse] using legacy_append_table12 platform legacy hlegacy

#print axioms forest_append_shape12
#print axioms registry_append_shape12
end I2
