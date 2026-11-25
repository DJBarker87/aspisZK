import CompilerRowCopyEndpoint25
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

/-- Path kinds: the emitted `forest_copy_link` builds the three path tuples directly. -/
theorem forest_path25 (legacy : Slice PoolV1PairCopyLinkV1) (s : PoolV1PairCopyRowLinkV1) (id : U16)
    (link : PoolV1PairCopyLinkV1)
    (hk : (∃ l, s.kind = .PrivatePathCurrent l) ∨ (∃ l, s.kind = .PrivatePathLeft l) ∨
      (∃ l, s.kind = .PrivatePathRight l))
    (h : forest_copy_link legacy s id = ok (.Ok link)) : LinkIs25 s id link := by
  unfold forest_copy_link at h
  rcases hk with ⟨l,hk⟩ | ⟨l,hk⟩ | ⟨l,hk⟩
  all_goals
    simp only [path_kind,hk,lift,bind_ok,↓reduceIte] at h
    obtain ⟨producer,hprod,h⟩ := I1.bind_returns _ _ _ h
    try simp only [lift,bind_ok] at h
    obtain ⟨consumer,hcons,h⟩ := I1.bind_returns _ _ _ h
    rw [from_eq_cast25] at hprod
    split at h
    · simp at h
    · split at h
      · simp at h
      · try simp only [lift,bind_ok] at h
        have hl := Result.ok_injective h
        have hl' := core.result.Result.Ok.inj hl
        subst hl'
        refine ⟨rfl,rfl,hk.symm,?_,?_,?_⟩
        · rw [hk]; rfl
        · simp only [params25,hk]; exact hprod
        · simp only [params25,hk]; rw [from_eq_cast25] at hcons; exact hcons

/-- Non-path kinds: the link is the translated legacy link of the same kind. -/
theorem forest_nonpath25 (platform : I1.PlatformWord64) (legacy : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (hleg : List.Forall₂ LegacyImage25 legacyRows10 legacy.val)
    (s : PoolV1PairCopyRowLinkV1) (id : U16) (link : PoolV1PairCopyLinkV1)
    (hnp : path_kind s.kind = ok false)
    (h : forest_copy_link (alloc.vec.Vec.deref legacy) s id = ok (.Ok link)) : LinkIs25 s id link := by
  unfold forest_copy_link at h
  rw [hnp] at h
  simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨o,ho,h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none => simp at h
  | some found =>
    simp only at h
    obtain ⟨old,hold,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨producer,hprod,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨consumer,hcons,h⟩ := I1.bind_returns _ _ _ h
    split at h
    · simp at h
    · rename_i hrp
      split at h
      · simp at h
      · rename_i hrc
        try simp only [lift,bind_ok] at h
        have hl := Result.ok_injective h
        have hl' := core.result.Result.Ok.inj hl
        subst hl'
        have hv : (alloc.vec.Vec.deref legacy).val = legacy.val := by simp [alloc.vec.Vec.deref]
        obtain ⟨hb,hkind⟩ := first_link_kind25 _ _ _ ho
        obtain ⟨hb2,hold_eq⟩ := slice_index_read24 _ found old hold
        rw [hv] at hb hb2
        obtain ⟨hlen,hall⟩ := List.forall₂_iff_get.mp hleg
        have hb3 : found.val < legacyRows10.length := by omega
        have himg := hall found.val hb3 hb
        have hg : legacy.val[found.val]! = legacy.val[found.val]'hb := getElem!_pos legacy.val found.val hb
        have hold' : old = legacy.val[found.val]'hb := by
          rw [hold_eq,hv]; exact hg
        have hmem : legacyRows10.get ⟨found.val,hb3⟩ ∈ legacyRows10 := List.get_mem _ _
        have hok := legacy_rows_ok25 _ hmem
        obtain ⟨_,hk_old,hw_old,hprod_old,hcons_old⟩ := himg
        simp only [List.get_eq_getElem] at hk_old hw_old hprod_old hcons_old hok
        rw [← hold'] at hk_old hw_old hprod_old hcons_old
        have hkold2 : old.kind = s.kind := by
          have := hkind
          simp only [hv] at this
          rw [← hold'] at this
          exact this
        have hkr : (legacyRows10[found.val]'hb3).kind = s.kind := hk_old.symm.trans hkold2
        have hp : params25 (legacyRows10[found.val]'hb3) = params25 s := by
          unfold params25; rw [hkr]
        obtain ⟨hr1,hr2,hc1,hc2,ht1,ht2⟩ := hok
        have tp := translate_endpoint25 platform _ _ _ _ old.producer producer
          (by rw [legP25_val]; exact hr1) hc1
          (fun ht => by obtain ⟨a,b⟩ := ht1 ht; exact ⟨a,by rw [legP25_val]; exact b⟩)
          hprod_old hprod
        have tc := translate_endpoint25 platform _ _ _ _ old.consumer consumer
          (by rw [legC25_val]; exact hr2) hc2
          (fun ht => by obtain ⟨a,b⟩ := ht2 ht; exact ⟨a,by rw [legC25_val]; exact b⟩)
          hcons_old hcons
        have erp : producer.row = s.producer_row := UScalar.eq_of_val_eq (by simpa using hrp)
        have erc : consumer.row = s.consumer_row := UScalar.eq_of_val_eq (by simpa using hrc)
        rw [erp,hp] at tp
        rw [erc,hp] at tc
        refine ⟨rfl,rfl,rfl,?_,tp,tc⟩
        show old.weight = wOfKind25 s.kind
        rw [hw_old,hkr]

theorem forest_copy_link_is25 (platform : I1.PlatformWord64) (legacy : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (hleg : List.Forall₂ LegacyImage25 legacyRows10 legacy.val)
    (s : PoolV1PairCopyRowLinkV1) (id : U16) (link : PoolV1PairCopyLinkV1)
    (h : forest_copy_link (alloc.vec.Vec.deref legacy) s id = ok (.Ok link)) : LinkIs25 s id link := by
  cases hk : s.kind with
  | PrivatePathCurrent l => exact forest_path25 _ s id link (Or.inl ⟨l,hk⟩) h
  | PrivatePathLeft l => exact forest_path25 _ s id link (Or.inr (Or.inl ⟨l,hk⟩)) h
  | PrivatePathRight l => exact forest_path25 _ s id link (Or.inr (Or.inr ⟨l,hk⟩)) h
  | _ => exact forest_nonpath25 platform legacy hleg s id link (by simp [path_kind,hk]) h

#print axioms forest_path25
#print axioms forest_nonpath25
#print axioms forest_copy_link_is25
end I3
