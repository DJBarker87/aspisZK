import CompilerRowCopyVals25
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

theorem emptyCopyRow_vals : RowValuesCanon emptyCopyRow := by
  constructor <;>
  · intro y hy
    simp only [emptyCopyRow,Array.repeat_val,List.mem_replicate] at hy
    rw [hy.2]; exact qm31_zero_canon

def ValDone25 (R : alloc.vec.Vec CLink) (rows : alloc.vec.Vec CLRow) : Prop :=
  (∀ r ∈ rows.val, RowValuesCanon r) ∧ ∀ j, j < R.val.length → ∃ link, R.val[j]? = some link ∧
    link.producer.row.val < 1024 ∧ link.consumer.row.val < 1024

def ValInv25 (R : alloc.vec.Vec CLink) (st : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize) : Prop :=
  st.2.1 = none → (∀ r ∈ st.1.val, RowValuesCanon r) ∧ ∀ j, j < st.2.2.val → ∃ link, R.val[j]? = some link ∧
    link.producer.row.val < 1024 ∧ link.consumer.row.val < 1024

def ValStepPost25 (R : alloc.vec.Vec CLink) :
    ControlFlow (alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize)
      (alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1) → Prop
  | .cont st => ValInv25 R st
  | .done y => y.2 = none → ValDone25 R y.1

theorem vals_body_step25 (platform : I1.PlatformWord64) (chi : QM31Exact) (trace : CTrace) (append : U64)
    (lambda : aspis_core.field.QM31) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (hlam : CanonQM31 lambda) (R : alloc.vec.Vec CLink) (hR : R.val.length < 65536)
    (hRl : ∀ link ∈ R.val, ∃ s id, id.val < 136 ∧ LinkIs25 s id link)
    (rows : alloc.vec.Vec CLRow) (failure : Option PoolV1PairTraceErrorV1) (index : Usize)
    (hinv1 : CopyLoopInv chi trace append lambda R (rows,failure,index))
    (hinv : ValInv25 R (rows,failure,index)) :
    I1.Returns (fun cf => CopyLoopStepPost chi trace append lambda R cf ∧ ValStepPost25 R cf)
      (pool_v1_pair_forest_copy_rows_v1_loop.body trace append lambda R rows failure index) := by
  have h1 := copy_rows_body_step platform chi trace append lambda R hR rows failure index hinv1
  have h2 : I1.Returns (ValStepPost25 R)
      (pool_v1_pair_forest_copy_rows_v1_loop.body trace append lambda R rows failure index) := by
    obtain ⟨hidx,hinv1'⟩ := hinv1
    dsimp only at hidx hinv1'
    intro cf hcf
    unfold pool_v1_pair_forest_copy_rows_v1_loop.body at hcf
    by_cases hlt : index < alloc.vec.Vec.len R
    · have hlt' : index.val < R.val.length := by
        have : index.val < (alloc.vec.Vec.len R).val := hlt
        simpa using this
      simp only [hlt,↓reduceIte] at hcf
      cases failure with
      | some e =>
        simp [core.option.Option.is_none] at hcf
        subst hcf
        dsimp only [ValStepPost25,ValInv25]
        intro h; simp at h
      | none =>
        simp [core.option.Option.is_none,lift,bind_ok] at hcf
        obtain ⟨hlen,hcan,hs'⟩ := hinv1' rfl
        obtain ⟨hvr,hbd⟩ := hinv rfl
        obtain ⟨link,hlink,hcf⟩ := I1.bind_returns _ _ _ hcf
        obtain ⟨weight,hweight,hcf⟩ := I1.bind_returns _ _ _ hcf
        obtain ⟨⟨r,s1⟩,hpl,hcf⟩ := I1.bind_returns _ _ _ hcf
        have hlink' := registry_index_some R index link hlink
        have cw := copy_weight_canon _ _ _ weight hweight
        have hn : (Usize.wrapping_add index 1#usize).val = index.val+1 := by
          simpa using I2.wrap_add_small platform index 1#usize (by simp; omega)
        cases r with
        | Err e =>
          simp at hcf
          subst hcf
          dsimp only [ValStepPost25,ValInv25]
          intro h; simp at h
        | Ok u =>
          simp at hcf
          subst hcf
          obtain ⟨s',id',hid',hl25⟩ := hRl link (List.mem_of_getElem? hlink')
          obtain ⟨hq1,hq2⟩ := link_compress_canon25 platform trace hs hl lambda hlam s' id' link (by omega) hl25
          obtain ⟨b1,b2,hv1⟩ := place_link_vals25 rows.slice s1 trace link weight lambda hcan hvr cw hlen hq1 hq2 hpl
          dsimp only [ValStepPost25,ValInv25]
          refine fun _ => ⟨hv1,?_⟩
          intro j hj
          rw [hn] at hj
          by_cases hjl : j < index.val
          · exact hbd j hjl
          · have : j = index.val := by omega
            subst this
            exact ⟨link,hlink',b1,b2⟩
    · simp only [hlt,↓reduceIte] at hcf
      cases Result.ok_injective hcf
      dsimp only [ValStepPost25,ValDone25]
      intro hf
      obtain ⟨hvr,hbd⟩ := hinv hf
      refine ⟨hvr,?_⟩
      intro j hj
      apply hbd
      have hge : R.val.length ≤ index.val := by
        by_contra hn
        apply hlt
        show index.val < (alloc.vec.Vec.len R).val
        simpa using (by omega : index.val < R.val.length)
      show j < index.val
      omega
  intro cf hcf
  exact ⟨h1 cf hcf,h2 cf hcf⟩

/-- hvals (item 3): for a successful emitted copy-row construction from canonical banks and a canonical
`lambda`, every value written into a copy-logup row is canonical; the registry the construction used
has all link rows below 1024. -/
theorem copy_rows_vals25 (platform : I1.PlatformWord64) (chi : QM31Exact) (trace : CTrace) (append : U64)
    (lambda : aspis_core.field.QM31) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (hlam : CanonQM31 lambda) (rows : alloc.vec.Vec CLRow)
    (success : pool_v1_pair_forest_copy_rows_v1 trace append lambda = ok (.Ok rows)) :
    ∃ R, build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R) ∧ R.val.length = 136 ∧
      (∀ r ∈ rows.val, RowValuesCanon r) ∧
      ∀ link ∈ R.val, link.producer.row.val < 1024 ∧ link.consumer.row.val < 1024 := by
  unfold pool_v1_pair_forest_copy_rows_v1 at success
  obtain ⟨rows0,hrows0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cf,hcf,success⟩ := I1.bind_returns _ _ _ success
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  | Ok R =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp only at success
    obtain ⟨⟨rows1,failure⟩,hloop,success⟩ := I1.bind_returns _ _ _ success
    cases failure with
    | some e => simp at success
    | none =>
      have hrr : rows1 = rows := by
        simp at success
        exact success
      subst hrr
      obtain ⟨hlenR,hRl⟩ := reg_links25 platform R hr
      refine ⟨R,hr,hlenR,?_⟩
      obtain ⟨v,hv,vals,vlen⟩ := I2.spec_return7 _ _
        (alloc.vec.from_elem_spec aspis_statement.logup.CopyLogUpRow.Insts.CoreCloneClone emptyCopyRow 1024#usize rfl)
      have hv0 : v = rows0 := Result.ok_injective (hv.symm.trans hrows0)
      subst hv0
      unfold pool_v1_pair_forest_copy_rows_v1_loop at hloop
      have post := I1.loop_return_invariant
        (fun p : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize =>
          pool_v1_pair_forest_copy_rows_v1_loop.body trace append lambda R p.1 p.2.1 p.2.2)
        (fun st => CopyLoopInv chi trace append lambda R st ∧ ValInv25 R st)
        (fun y : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 =>
          (y.2 = none → CopyRowsPost chi trace append lambda R y.1) ∧ (y.2 = none → ValDone25 R y.1))
        (fun x hx y hy => by
          have h := vals_body_step25 platform chi trace append lambda hs hl hlam R (by omega) hRl
            x.1 x.2.1 x.2.2 hx.1 hx.2 y hy
          cases y with
          | cont a => exact h
          | done b => exact h)
        (v,none,0#usize) ⟨⟨by simp,fun _ => ⟨by simpa using vlen,?_,?_⟩⟩,fun _ => ⟨?_,?_⟩⟩ _ hloop
      · obtain ⟨_,hd⟩ := post
        obtain ⟨hv',hb⟩ := hd rfl
        refine ⟨hv',?_⟩
        intro link hlink
        obtain ⟨j,hj,hjl⟩ := List.mem_iff_getElem.mp hlink
        obtain ⟨link',hl',b1,b2⟩ := hb j hj
        rw [List.getElem?_eq_getElem hj,hjl] at hl'
        have : link = link' := Option.some.inj hl'
        subst this
        exact ⟨b1,b2⟩
      · intro r hr
        rw [vals] at hr
        simp only [List.mem_replicate] at hr
        rw [hr.2]; exact emptyCopyRow_canon
      · intro r hr
        have h1024 : (1024#usize).val = 1024 := rfl
        have hrv : v.val[r]! = emptyCopyRow := by
          rw [vals,h1024]
          simp only [List.getElem!_replicate,hr,↓reduceIte]
        change rowP chi v.val[r]! = regP chi trace append lambda R.val 0 r ∧
          rowC chi v.val[r]! = regC chi trace append lambda R.val 0 r
        rw [hrv,regP_zero,regC_zero]
        exact emptyCopyRow_sums chi
      · intro r hr
        rw [vals] at hr
        simp only [List.mem_replicate] at hr
        rw [hr.2]; exact emptyCopyRow_vals
      · intro j hj; simp at hj

#print axioms emptyCopyRow_vals
#print axioms vals_body_step25
#print axioms copy_rows_vals25
end I3
