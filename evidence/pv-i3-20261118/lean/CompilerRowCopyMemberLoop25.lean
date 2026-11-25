import CompilerRowCopyMember25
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

/-- Every registry link placed so far, when enabled, has its compressed pair in a slot of both its rows. -/
def LinkMem25 (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31) (rows : Slice CLRow)
    (link : PoolV1PairCopyLinkV1) : Prop :=
  ∃ cP cC, linkCompressRes trace link.tag link.producer lambda = ok cP ∧
    linkCompressRes trace link.tag link.consumer lambda = ok cC ∧
    ∀ w, copy_weight link.weight append trace.variant = ok w → ¬ absM31 w = 0 →
      SlotHas25 rows link.producer.row.val true cP w ∧ SlotHas25 rows link.consumer.row.val false cC w

def MemInv25 (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31) (R : alloc.vec.Vec CLink)
    (st : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize) : Prop :=
  st.2.1 = none → ∀ j, j < st.2.2.val → ∃ link, R.val[j]? = some link ∧ LinkMem25 trace append lambda st.1.slice link

def MemStepPost25 (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31) (R : alloc.vec.Vec CLink) :
    ControlFlow (alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize)
      (alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1) → Prop
  | .cont st => MemInv25 trace append lambda R st
  | .done y => y.2 = none → ∀ j, j < R.val.length → ∃ link, R.val[j]? = some link ∧
      LinkMem25 trace append lambda y.1.slice link

theorem mem_body_step25 (platform : I1.PlatformWord64) (chi : QM31Exact) (trace : CTrace) (append : U64)
    (lambda : aspis_core.field.QM31) (R : alloc.vec.Vec CLink) (hR : R.val.length < 65536)
    (rows : alloc.vec.Vec CLRow) (failure : Option PoolV1PairTraceErrorV1) (index : Usize)
    (hinv1 : CopyLoopInv chi trace append lambda R (rows,failure,index))
    (hinv : MemInv25 trace append lambda R (rows,failure,index)) :
    I1.Returns (fun cf => CopyLoopStepPost chi trace append lambda R cf ∧ MemStepPost25 trace append lambda R cf)
      (pool_v1_pair_forest_copy_rows_v1_loop.body trace append lambda R rows failure index) := by
  have h1 := copy_rows_body_step platform chi trace append lambda R hR rows failure index hinv1
  have h2 : I1.Returns (MemStepPost25 trace append lambda R)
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
        dsimp only [MemStepPost25,MemInv25]
        intro h; simp at h
      | none =>
        simp [core.option.Option.is_none,lift,bind_ok] at hcf
        obtain ⟨hlen,hcan,hs'⟩ := hinv1' rfl
        have hm := hinv rfl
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
          dsimp only [MemStepPost25,MemInv25]
          intro h; simp at h
        | Ok u =>
          simp at hcf
          subst hcf
          obtain ⟨cP,cC,hcP,hcC,hnew,hkeep⟩ := place_link_mem25 rows.slice s1 trace link weight lambda hcan cw hlen hpl
          dsimp only [MemStepPost25,MemInv25]
          refine fun _ => ?_
          intro j hj
          rw [hn] at hj
          by_cases hjl : j < index.val
          · obtain ⟨l',hl',cP',cC',hP',hC',hall⟩ := hm j hjl
            refine ⟨l',hl',cP',cC',hP',hC',?_⟩
            intro w hw hw0
            obtain ⟨a,b⟩ := hall w hw hw0
            exact ⟨hkeep _ _ _ _ a hw0,hkeep _ _ _ _ b hw0⟩
          · have : j = index.val := by omega
            subst this
            refine ⟨link,hlink',cP,cC,hcP,hcC,?_⟩
            intro w hw hw0
            have hwe : w = weight := Result.ok_injective (hw.symm.trans hweight)
            subst hwe
            exact hnew hw0
    · simp only [hlt,↓reduceIte] at hcf
      cases Result.ok_injective hcf
      dsimp only [MemStepPost25]
      intro hf j hj
      have hge : R.val.length ≤ index.val := by
        by_contra hn
        apply hlt
        show index.val < (alloc.vec.Vec.len R).val
        simpa using (by omega : index.val < R.val.length)
      exact hinv hf j (by show j < index.val; omega)
  intro cf hcf
  exact ⟨h1 cf hcf,h2 cf hcf⟩

/-- Pole-freeness transfer (membership half): after a successful copy-row construction, every enabled
registry link has its compressed endpoint pair in a slot of its producer and of its consumer row. -/
theorem copy_rows_mem25 (platform : I1.PlatformWord64) (chi : QM31Exact) (trace : CTrace) (append : U64)
    (lambda : aspis_core.field.QM31) (rows : alloc.vec.Vec CLRow)
    (success : pool_v1_pair_forest_copy_rows_v1 trace append lambda = ok (.Ok rows)) :
    ∃ R, build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R) ∧ R.val.length = 136 ∧
      ∀ link ∈ R.val, LinkMem25 trace append lambda rows.slice link := by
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
      have hlenR := I2.registry_success_length12 R hr
      refine ⟨R,hr,hlenR,?_⟩
      obtain ⟨v,hv,vals,vlen⟩ := I2.spec_return7 _ _
        (alloc.vec.from_elem_spec aspis_statement.logup.CopyLogUpRow.Insts.CoreCloneClone emptyCopyRow 1024#usize rfl)
      have hv0 : v = rows0 := Result.ok_injective (hv.symm.trans hrows0)
      subst hv0
      unfold pool_v1_pair_forest_copy_rows_v1_loop at hloop
      have post := I1.loop_return_invariant
        (fun p : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize =>
          pool_v1_pair_forest_copy_rows_v1_loop.body trace append lambda R p.1 p.2.1 p.2.2)
        (fun st => CopyLoopInv chi trace append lambda R st ∧ MemInv25 trace append lambda R st)
        (fun y : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 =>
          (y.2 = none → CopyRowsPost chi trace append lambda R y.1) ∧
          (y.2 = none → ∀ j, j < R.val.length → ∃ link, R.val[j]? = some link ∧
            LinkMem25 trace append lambda y.1.slice link))
        (fun x hx y hy => by
          have h := mem_body_step25 platform chi trace append lambda R (by omega)
            x.1 x.2.1 x.2.2 hx.1 hx.2 y hy
          cases y with
          | cont a => exact h
          | done b => exact h)
        (v,none,0#usize) ⟨⟨by simp,fun _ => ⟨by simpa using vlen,?_,?_⟩⟩,fun _ j hj => by simp at hj⟩ _ hloop
      · obtain ⟨_,hd⟩ := post
        have hb := hd rfl
        intro link hlink
        obtain ⟨j,hj,hjl⟩ := List.mem_iff_getElem.mp hlink
        obtain ⟨link',hl',hm⟩ := hb j hj
        rw [List.getElem?_eq_getElem hj,hjl] at hl'
        have : link = link' := Option.some.inj hl'
        subst this
        exact hm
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

#print axioms mem_body_step25
#print axioms copy_rows_mem25
end I3
