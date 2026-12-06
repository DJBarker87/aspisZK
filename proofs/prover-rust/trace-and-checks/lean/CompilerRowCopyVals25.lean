import CompilerRowCopyCanon25
import CompilerRowCopyHelperV1_22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

/-- Kind-level side conditions of the emitted tuple constructors (no schedule needed). -/
theorem params25_side (s : PoolV1PairCopyRowLinkV1) :
    ((params25 s).pc.val ≤ 16 ∧ (params25 s).cc.val ≤ 16) ∧
    (((params25 s).pt = false ∨ (params25 s).pc = 8#usize) ∧ ((params25 s).ct = false ∨ (params25 s).cc = 8#usize)) ∧
    ((params25 s).ps.val + (params25 s).pc.val ≤ 16 ∧ (params25 s).cs.val + (params25 s).cc.val ≤ 16) := by
  cases hk : s.kind <;> simp only [params25,hk] <;> decide

theorem tag_canon25 (id : U16) (hid : id.val < 1000) : CanonM31 (tagOf25 id) := by
  have hf : (core.convert.num.FromU32U16.from id).val = id.val := core.convert.num.FromU32U16.from_val_eq id
  unfold CanonM31 tagOf25 POOL_V1_PAIR_COPY_TAG_BASE_V1
  simp only [U32.wrapping_add,UScalar.wrapping_add_val_eq,hf,UScalar.size_def,UScalarTy.numBits,
    show (1124073472#u32).val = 1124073472 from rfl]
  simp [P]
  omega

/-- The compressed tuple value of a registry link side is canonical (given canonical banks and `lambda`). -/
theorem link_compress_canon25 (platform : I1.PlatformWord64) (trace : PoolV1PairForestTraceV1)
    (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (s : PoolV1PairCopyRowLinkV1) (id : U16) (link : PoolV1PairCopyLinkV1) (hid : id.val < 1000)
    (hl25 : LinkIs25 s id link) :
    (link.producer.row.val < 1024 → ∀ q, linkCompressRes trace link.tag link.producer lambda = ok q → CanonQM31 q) ∧
    (link.consumer.row.val < 1024 → ∀ q, linkCompressRes trace link.tag link.consumer lambda = ok q → CanonQM31 q) := by
  obtain ⟨_,htag,_,_,hprod,hcons⟩ := hl25
  obtain ⟨⟨hc1,hc2⟩,⟨h81,h82⟩,⟨hst1,hst2⟩⟩ := params25_side s
  have tagc : CanonM31 link.tag := by rw [htag]; exact tag_canon25 id hid
  have side : ∀ (t : PoolV1PairCopyTupleV1) (r : U16) (ps pc : Usize) (pt : Bool),
      aspis_statement.pool_v1.pair_forest_trace.tuple_cells (UScalar.cast .Usize r) ps pc pt = ok t →
      pc.val ≤ 16 → (pt = false ∨ pc = 8#usize) → ps.val + pc.val ≤ 16 → t.row = r →
      t.row.val < 1024 → ∀ q, linkCompressRes trace link.tag t lambda = ok q → CanonQM31 q := by
    intro t r ps pc pt hch hpc h8 hst hrow hlt q hq
    have hr1 : (UScalar.cast .Usize r).val < 1024 := by rw [cast_usize_val25,← hrow]; exact hlt
    obtain ⟨a,ha,hac⟩ := tuple_value_canon25 platform trace hs hl _ ps pc pt t hr1 hpc h8 hst hch
    unfold linkCompressRes at hq
    obtain ⟨a',ha',hq⟩ := I1.bind_returns _ _ _ hq
    have eq : a' = a := Result.ok_injective (ha'.symm.trans ha)
    subst eq
    simp only [lift,bind_ok] at hq
    refine compress_canon25 link.tag _ lambda q tagc ?_ hlam hq
    intro y hy
    apply hac
    simpa [Array.to_slice] using hy
  refine ⟨?_,?_⟩
  · intro hlt
    have hrowp : link.producer.row = s.producer_row := by
      obtain ⟨limbs,_,hte⟩ := tuple_cells_bank _ _ _ _ _ hprod
      rw [hte]; dsimp only; rw [u16_usize_roundtrip10]
    exact side link.producer s.producer_row _ _ _ hprod hc1 h81 hst1 hrowp hlt
  · intro hlt
    have hrowc : link.consumer.row = s.consumer_row := by
      obtain ⟨limbs,_,hte⟩ := tuple_cells_bank _ _ _ _ _ hcons
      rw [hte]; dsimp only; rw [u16_usize_roundtrip10]
    exact side link.consumer s.consumer_row _ _ _ hcons hc2 h82 hst2 hrowc hlt

/-- Registry links are `LinkIs25` of some scheduled row, with a small id. -/
theorem reg_links25 (platform : I1.PlatformWord64) (R : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R)) :
    R.val.length = 136 ∧ ∀ link ∈ R.val, ∃ s id, id.val < 136 ∧ LinkIs25 s id link := by
  obtain ⟨legacy,schedule,hs,hl,hlen,hslen,hpos⟩ := registry_positional24 platform R h
  obtain ⟨leg',hleg,himg,_⟩ := legacy_registry_is25 platform
  have hlegeq : legacy = leg' := by
    have := hl.symm.trans hleg
    exact core.result.Result.Ok.inj (Result.ok_injective this)
  subst hlegeq
  refine ⟨hlen,?_⟩
  intro link hlink
  obtain ⟨k,hk,hkl⟩ := List.mem_iff_getElem.mp hlink
  have hk136 : k < 136 := hlen ▸ hk
  obtain ⟨s,link',hsk,hrk,hfc⟩ := hpos k hk136
  rw [List.getElem?_eq_getElem hk,hkl] at hrk
  have eq : link = link' := Option.some.inj hrk
  subst eq
  refine ⟨s,u16n9 k,?_,forest_copy_link_is25 platform _ himg s _ link hfc⟩
  simp [u16n9]
  omega

theorem place_endpoint_vals25 (rows rows1 : Slice CLRow) (trace : PoolV1PairForestTraceV1)
    (tag : aspis_core.field.M31) (tuple : PoolV1PairCopyTupleV1) (producer : Bool)
    (weight : aspis_core.field.M31) (lambda : aspis_core.field.QM31)
    (hr : ∀ r ∈ rows.val, RowCanon r) (hv : ∀ r ∈ rows.val, RowValuesCanon r) (cw : CanonM31 weight)
    (hlen : rows.val.length = 1024)
    (hq : tuple.row.val < 1024 → ∀ q, linkCompressRes trace tag tuple lambda = ok q → CanonQM31 q)
    (success : place_copy_endpoint rows trace tag tuple producer weight lambda = ok (.Ok (),rows1)) :
    tuple.row.val < 1024 ∧ rows1.val.length = rows.val.length ∧ (∀ r ∈ rows1.val, RowValuesCanon r) := by
  unfold place_copy_endpoint at success
  simp only [lift,bind_ok] at success
  obtain ⟨⟨row,back⟩,hidx,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨hbd,erow,eback⟩ := slice_index_mut_read rows _ row back hidx
  have hcast : (UScalar.cast .Usize tuple.row).val = tuple.row.val := by simp
  rw [hcast] at hbd erow
  have hmem : rows.val[tuple.row.val]! ∈ rows.val := by
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hbd,Option.getD_some] using List.getElem_mem hbd
  have hrc : RowCanon row := by rw [erow]; exact hr _ hmem
  have hrv : RowValuesCanon row := by rw [erow]; exact hv _ hmem
  have hlt : tuple.row.val < 1024 := by omega
  cases producer
  · simp only [Bool.false_eq_true,↓reduceIte] at success
    obtain ⟨o,ho,success⟩ := I1.bind_returns _ _ _ success
    cases o with
    | none => simp at success
    | some found =>
      obtain ⟨hf,hz⟩ := first_zero_weight_spec row.consumer_weights hrc.2 _ ho found rfl
      obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨q,hq',success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a1,ha1,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a2,ha2,success⟩ := I1.bind_returns _ _ _ success
      have e := Prod.mk.inj (Result.ok_injective success)
      have hrows1 : rows1=Slice.set rows (UScalar.cast .Usize tuple.row) { row with consumer_values:=a1,consumer_weights:=a2 } := by
        rw [← e.2,eback]
      have hq'' : linkCompressRes trace tag tuple lambda=ok q := by
        simp [linkCompressRes,ha,hq',lift,bind_ok]
      have cq : CanonQM31 q := hq hlt q hq''
      have hvc : ∀ y ∈ a1.val, CanonQM31 y := array_update_predicate CanonQM31 row.consumer_values a1 found q hrv.2 cq ha1
      refine ⟨hlt,?_,?_⟩
      · rw [hrows1]; simp
      · intro r hrm
        rw [hrows1] at hrm
        simp only [Slice.set_val_eq] at hrm
        refine I1.list_set_preserves RowValuesCanon rows.val hv _ _ ?_ r hrm
        exact ⟨hrv.1,hvc⟩
  · simp only [↓reduceIte] at success
    obtain ⟨o,ho,success⟩ := I1.bind_returns _ _ _ success
    cases o with
    | none => simp at success
    | some found =>
      obtain ⟨hf,hz⟩ := first_zero_weight_spec row.producer_weights hrc.1 _ ho found rfl
      obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨q,hq',success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a1,ha1,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a2,ha2,success⟩ := I1.bind_returns _ _ _ success
      have e := Prod.mk.inj (Result.ok_injective success)
      have hrows1 : rows1=Slice.set rows (UScalar.cast .Usize tuple.row) { row with producer_values:=a1,producer_weights:=a2 } := by
        rw [← e.2,eback]
      have hq'' : linkCompressRes trace tag tuple lambda=ok q := by
        simp [linkCompressRes,ha,hq',lift,bind_ok]
      have cq : CanonQM31 q := hq hlt q hq''
      have hvc : ∀ y ∈ a1.val, CanonQM31 y := array_update_predicate CanonQM31 row.producer_values a1 found q hrv.1 cq ha1
      refine ⟨hlt,?_,?_⟩
      · rw [hrows1]; simp
      · intro r hrm
        rw [hrows1] at hrm
        simp only [Slice.set_val_eq] at hrm
        refine I1.list_set_preserves RowValuesCanon rows.val hv _ _ ?_ r hrm
        exact ⟨hvc,hrv.2⟩

theorem place_link_vals25 (rows rows1 : Slice CLRow) (trace : PoolV1PairForestTraceV1)
    (link : PoolV1PairCopyLinkV1) (weight : aspis_core.field.M31) (lambda : aspis_core.field.QM31)
    (hr : ∀ r ∈ rows.val, RowCanon r) (hv : ∀ r ∈ rows.val, RowValuesCanon r) (cw : CanonM31 weight)
    (hlen : rows.val.length = 1024)
    (hqp : link.producer.row.val < 1024 → ∀ q, linkCompressRes trace link.tag link.producer lambda = ok q → CanonQM31 q)
    (hqc : link.consumer.row.val < 1024 → ∀ q, linkCompressRes trace link.tag link.consumer lambda = ok q → CanonQM31 q)
    (success : place_copy_link rows trace link weight lambda = ok (.Ok (),rows1)) :
    link.producer.row.val < 1024 ∧ link.consumer.row.val < 1024 ∧ (∀ r ∈ rows1.val, RowValuesCanon r) := by
  unfold place_copy_link at success
  obtain ⟨⟨r1,rowsM⟩,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cf,hcf,success⟩ := I1.bind_returns _ _ _ success
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  | Ok u =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp only at success
    obtain ⟨canM,effM⟩ := place_endpoint_effect 0 rows rowsM _ link.tag link.producer true weight lambda hr cw h1
    obtain ⟨b1,len1,v1⟩ := place_endpoint_vals25 rows rowsM trace link.tag link.producer true weight lambda hr hv cw hlen hqp h1
    obtain ⟨b2,len2,v2⟩ := place_endpoint_vals25 rowsM rows1 trace link.tag link.consumer false weight lambda canM v1 cw
      (by rw [len1]; exact hlen) hqc success
    exact ⟨b1,b2,v2⟩

#print axioms params25_side
#print axioms tag_canon25
#print axioms link_compress_canon25
#print axioms reg_links25
#print axioms place_endpoint_vals25
#print axioms place_link_vals25
end I3
