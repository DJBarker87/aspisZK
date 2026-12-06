import ValueOrigins12
import ValueTable12
import TranslatedTagged12
import ScalarForest12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
def ForestValueShape12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .ValueSource f =>
    aspis_statement.pool_v1.pair_trace.tuple_cells (UScalar.cast .Usize l.producer.row) 0#usize 1#usize false = ok l.producer ∧
    aspis_statement.pool_v1.pair_trace.tuple_cells (UScalar.cast .Usize l.consumer.row) 10#usize 1#usize false = ok l.consumer ∧
    l.weight = (if f=1#u8 then .PrivateTransferOnly else .One)
  | .ConservationInput => aspis_statement.pool_v1.pair_trace.tuple_cells 1008#usize 10#usize 1#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 1014#usize 0#usize 1#usize false = ok l.consumer
  | .ConservationRecipient => aspis_statement.pool_v1.pair_trace.tuple_cells 1010#usize 10#usize 1#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 1014#usize 1#usize 1#usize false = ok l.consumer
  | .ConservationChange => aspis_statement.pool_v1.pair_trace.tuple_cells 1012#usize 10#usize 1#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 1015#usize 1#usize 1#usize false = ok l.consumer
  | .ConservationPartial => aspis_statement.pool_v1.pair_trace.tuple_cells 1014#usize 2#usize 1#usize false = ok l.producer ∧ aspis_statement.pool_v1.pair_trace.tuple_cells 1015#usize 0#usize 1#usize false = ok l.consumer
  | _ => True

def ForestValueTable12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .ValueSource f => (f.val,l.producer.row.val,l.consumer.row.val) ∈ [(0,44,1008),(1,460,1010),(2,508,1012)]
  | _ => True

theorem forest_value_shape12 (platform : I1.PlatformWord64) legacy scheduled id link
    (oldshape : ∀ l ∈ legacy.val, LegacyValueShape12 l)
    (oldtable : ∀ l ∈ legacy.val, ValueTable12 l)
    (hk : familyOf scheduled.kind = .value)
    (h : forest_copy_link legacy scheduled id = ok (.Ok link)) :
    ForestValueShape12 link ∧ ForestValueTable12 link := by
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
    case ValueSource f =>
      simp only [LegacyValueShape12,ValueTable12,kind,hs] at shape table
      obtain ⟨pp,cc,ww⟩ := shape
      have bounds : old.producer.row.val < 976 ∧ old.consumer.row.val < 976 := by
        simp only [valueNumbers12,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Prod.mk.injEq] at table
        omega
      have rp : (UScalar.cast .Usize old.producer.row).val = old.producer.row.val := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      have rc : (UScalar.cast .Usize old.consumer.row).val = old.consumer.row.val := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      have pp' := translated_tagged_cells12 platform _ 0#usize 1#usize old.producer producer (by rw [rp]; exact bounds.1) (by decide) pp hprod
      have cc' := translated_tagged_cells12 platform _ 10#usize 1#usize old.consumer consumer (by rw [rc]; exact bounds.2) (by decide) cc hcons
      have pv := translate_row_val12 old.producer producer bounds.1 hprod
      have cv := translate_row_val12 old.consumer consumer bounds.2 hcons
      have table' : (f.val,producer.row.val,consumer.row.val) ∈ [(0,44,1008),(1,460,1010),(2,508,1012)] := by
        simp only [valueNumbers12,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Prod.mk.injEq] at table ⊢
        rcases table with tab | tab | tab
        all_goals
          obtain ⟨ff,pr,cr⟩ := tab
          rw [pv,cv,pr,cr,ff]
          decide
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestValueShape12,ForestValueTable12,hs]; exact ⟨⟨pp',cc',ww⟩,table'⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case ConservationInput =>
      simp only [LegacyValueShape12,kind,hs] at shape
      obtain ⟨pp,cc⟩ := shape
      have pp' := translated_cells12 platform 960#usize 10#usize 1#usize old.producer producer (by decide) (by decide) pp hprod
      have cc' := translated_cells12 platform 966#usize 0#usize 1#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 960#usize 1008#usize (by decide) (by decide)] at pp'
      rw [shifted_literal12 platform 966#usize 1014#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestValueShape12,ForestValueTable12,hs]; exact ⟨⟨pp',cc'⟩,trivial⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case ConservationRecipient =>
      simp only [LegacyValueShape12,kind,hs] at shape
      obtain ⟨pp,cc⟩ := shape
      have pp' := translated_cells12 platform 962#usize 10#usize 1#usize old.producer producer (by decide) (by decide) pp hprod
      have cc' := translated_cells12 platform 966#usize 1#usize 1#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 962#usize 1010#usize (by decide) (by decide)] at pp'
      rw [shifted_literal12 platform 966#usize 1014#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestValueShape12,ForestValueTable12,hs]; exact ⟨⟨pp',cc'⟩,trivial⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case ConservationChange =>
      simp only [LegacyValueShape12,kind,hs] at shape
      obtain ⟨pp,cc⟩ := shape
      have pp' := translated_cells12 platform 964#usize 10#usize 1#usize old.producer producer (by decide) (by decide) pp hprod
      have cc' := translated_cells12 platform 967#usize 1#usize 1#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 964#usize 1012#usize (by decide) (by decide)] at pp'
      rw [shifted_literal12 platform 967#usize 1015#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestValueShape12,ForestValueTable12,hs]; exact ⟨⟨pp',cc'⟩,trivial⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h
    case ConservationPartial =>
      simp only [LegacyValueShape12,kind,hs] at shape
      obtain ⟨pp,cc⟩ := shape
      have pp' := translated_cells12 platform 966#usize 2#usize 1#usize old.producer producer (by decide) (by decide) pp hprod
      have cc' := translated_cells12 platform 967#usize 0#usize 1#usize old.consumer consumer (by decide) (by decide) cc hcons
      rw [shifted_literal12 platform 966#usize 1014#usize (by decide) (by decide)] at pp'
      rw [shifted_literal12 platform 967#usize 1015#usize (by decide) (by decide)] at cc'
      repeat' first
        | (solve | cases Result.ok_injective h; simp only [ForestValueShape12,ForestValueTable12,hs]; exact ⟨⟨pp',cc'⟩,trivial⟩)
        | (solve | simp at h)
        | (simp only [lift,bind_ok] at h)
        | split at h

theorem registry_value_shape12 (platform : I1.PlatformWord64) registry
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) link
    (hl : link ∈ registry.val) (hk : familyOf link.kind = .value) :
    ForestValueShape12 link ∧ ForestValueTable12 link := by
  obtain ⟨legacy,schedule,hs,hlegacy,origins⟩ := registry_origins_return12 registry h
  obtain ⟨scheduled,hm,id,hc⟩ := origins link hl
  have kind := forest_kind9 _ _ _ _ hc
  apply forest_value_shape12 platform (alloc.vec.Vec.deref legacy) scheduled id link ?_ ?_ (kind ▸ hk) hc
  · simpa [alloc.vec.Vec.deref,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse] using legacy_value_registry12 legacy hlegacy
  · simpa [alloc.vec.Vec.deref,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse] using legacy_value_table12 platform legacy hlegacy

#print axioms forest_value_shape12
#print axioms registry_value_shape12
end I2
