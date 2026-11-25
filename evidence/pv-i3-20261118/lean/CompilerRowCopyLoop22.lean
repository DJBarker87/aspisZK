import CompilerRowCopyRows22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def CopyRowsPost (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : alloc.vec.Vec CLink) (rows : alloc.vec.Vec CLRow) : Prop :=
  rows.val.length=1024 ∧ (∀ r ∈ rows.val, RowCanon r) ∧ ∀ r, r<1024 →
    rowP chi rows.val[r]! = regP chi trace append lambda R.val R.val.length r ∧
    rowC chi rows.val[r]! = regC chi trace append lambda R.val R.val.length r

def CopyLoopInv (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : alloc.vec.Vec CLink) (st : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize) : Prop :=
  st.2.2.val≤R.val.length ∧ (st.2.1=none → st.1.val.length=1024 ∧ (∀ r ∈ st.1.val, RowCanon r) ∧ ∀ r, r<1024 →
    rowP chi st.1.val[r]! = regP chi trace append lambda R.val st.2.2.val r ∧
    rowC chi st.1.val[r]! = regC chi trace append lambda R.val st.2.2.val r)

def CopyLoopStepPost (chi : QM31Exact) (trace : CTrace) (append : U64) (lambda : aspis_core.field.QM31)
    (R : alloc.vec.Vec CLink) :
    ControlFlow (alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize)
      (alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1) → Prop
  | .cont st => CopyLoopInv chi trace append lambda R st
  | .done y => y.2=none → CopyRowsPost chi trace append lambda R y.1

theorem copy_rows_body_step (platform : I1.PlatformWord64) (chi : QM31Exact) (trace : CTrace) (append : U64)
    (lambda : aspis_core.field.QM31) (R : alloc.vec.Vec CLink) (hR : R.val.length<65536)
    (rows : alloc.vec.Vec CLRow) (failure : Option PoolV1PairTraceErrorV1) (index : Usize)
    (hinv : CopyLoopInv chi trace append lambda R (rows,failure,index)) :
    I1.Returns (CopyLoopStepPost chi trace append lambda R)
      (pool_v1_pair_forest_copy_rows_v1_loop.body trace append lambda R rows failure index) := by
  obtain ⟨hidx,hinv⟩ := hinv
  dsimp only at hidx hinv
  intro cf hcf
  unfold pool_v1_pair_forest_copy_rows_v1_loop.body at hcf
  by_cases hlt : index<alloc.vec.Vec.len R
  · have hlt' : index.val<R.val.length := by
      have : index.val<(alloc.vec.Vec.len R).val := hlt
      simpa using this
    simp only [hlt,↓reduceIte] at hcf
    cases failure with
    | some e =>
      simp [core.option.Option.is_none] at hcf
      subst hcf
      dsimp only [CopyLoopStepPost]
      intro h; simp at h
    | none =>
      simp [core.option.Option.is_none,lift,bind_ok] at hcf
      obtain ⟨hl,hcan,hs⟩ := hinv rfl
      obtain ⟨link,hlink,hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨weight,hweight,hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨⟨r,s1⟩,hpl,hcf⟩ := I1.bind_returns _ _ _ hcf
      have hlink' := registry_index_some R index link hlink
      have cw := copy_weight_canon _ _ _ weight hweight
      have hLW : linkW trace append link=weight := successfulValue_eq _ _ hweight
      have hn : (Usize.wrapping_add index 1#usize).val=index.val+1 := by
        simpa using I2.wrap_add_small platform index 1#usize (by simp; omega)
      cases r with
      | Err e =>
        simp at hcf
        subst hcf
        dsimp only [CopyLoopStepPost,CopyLoopInv]
        refine ⟨by rw [hn]; omega,?_⟩
        intro h; simp at h
      | Ok u =>
        simp at hcf
        subst hcf
        obtain ⟨can1,hl1,hsum⟩ := place_link_spec chi rows.slice s1 trace link weight lambda hcan cw hpl
        dsimp only [CopyLoopStepPost,CopyLoopInv]
        refine ⟨by rw [hn]; omega,fun _ => ⟨?_,?_,?_⟩⟩
        · exact hl1.trans hl
        · exact can1
        · intro r hr
          have hr' : r<rows.slice.val.length := by
            have : rows.slice.val.length=1024 := hl
            omega
          obtain ⟨p,c⟩ := hsum r hr'
          obtain ⟨h1,h2⟩ := hs r hr
          change rowP chi rows.slice.val[r]! = _ at h1
          change rowC chi rows.slice.val[r]! = _ at h2
          rw [hn]
          constructor
          · change rowP chi s1.val[r]! = _
            rw [p,h1,regP_succ chi trace append lambda R.val index.val r link hlink']
            unfold linkTP
            rw [hLW]
          · change rowC chi s1.val[r]! = _
            rw [c,h2,regC_succ chi trace append lambda R.val index.val r link hlink']
            unfold linkTC
            rw [hLW]
  · simp only [hlt,↓reduceIte] at hcf
    cases Result.ok_injective hcf
    dsimp only [CopyLoopStepPost]
    intro hf
    obtain ⟨hl,hcan,hs⟩ := hinv hf
    have hge : R.val.length ≤ index.val := by
      by_contra hn
      apply hlt
      show index.val<(alloc.vec.Vec.len R).val
      simpa using (by omega : index.val<R.val.length)
    have he : index.val=R.val.length := by omega
    refine ⟨hl,hcan,?_⟩
    intro r hr
    have := hs r hr
    rw [he] at this
    exact this

#print axioms copy_rows_body_step
end I3
