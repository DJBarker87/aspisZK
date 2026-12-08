import R2LAttemptCWeightArithmetic

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Totality of the actual endpoint digit loop. Its evolving field value is
canonical; typed source arrays supply all bounds. No return equation premise. -/
theorem endpoint_inner_total {Q : Type} [CommSemiring Q]
    (platform : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (k start : Usize) (initial : ValueFactors) (x : K)
    (hk : k.val<2) (hs : start.val≤5) (cx : ValueCanonical x) :
    ∃ out, weights.Weights.new_loop1_loop0 { start:=start, «end»:=5#usize }
      initial k x=ok out := by
  let Inv : core.ops.range.Range Usize × ValueFactors × K → Prop := fun s =>
    s.1.«end»=5#usize ∧ s.1.start.val≤5 ∧ ValueCanonical s.2.2
  let Post : ValueFactors → Prop := fun _ => True
  have step : ∀ s, Inv s → ∃ cf,
      weights.Weights.new_loop1_loop0.body k s.1 s.2.1 s.2.2=ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 5-t.1.start.val<5-s.1.start.val
      | .done out => Post out := by
    rintro ⟨⟨d,stop⟩,factors,v⟩ ⟨hstop,hd,cv⟩
    dsimp only at hstop hd cv
    subst stop
    by_cases hit : d.val<5
    · obtain ⟨next,hn,hrange⟩ := range_next_small platform d 5#usize (by scalar_tac) (by scalar_tac)
      obtain ⟨y,hy,cy⟩ := weight_double_canonical platform D addRef mulRef v cv
      obtain ⟨q,hq,cq,_⟩ := mulRef v y cv cy
      obtain ⟨v1,hv1,cv1⟩ := weight_double_canonical platform D addRef mulRef y cy
      let idx := Usize.wrapping_add 3#usize k
      have hidx : idx.val=3+k.val := by
        simpa only [idx,show (3#usize).val=3 from rfl] using
          add_val platform 3#usize k (by scalar_tac)
      have hfac := index_bang factors idx (by simp;omega)
      let block : Array K 4#usize := Array.make 4#usize [aspis_core.field.QM31.ONE,v,y,q]
      have hupdate := array_update factors.val[idx.val]! d block (by simpa using hit)
      dsimp only [idx] at hfac
      dsimp only [block,idx] at hupdate
      refine ⟨.cont ({ start:=next, «end»:=5#usize },
        factors.set idx ((factors.val[idx.val]!).set d block),v1),?_,?_,?_⟩
      · simp only [weights.Weights.new_loop1_loop0.body,hrange,bind_ok,uncurry_apply_pair,
          hy,hq,lift,Array.index_mut_usize,hfac,bind_tc_ok,hupdate,hv1]
        rfl
      · exact ⟨rfl,by dsimp only;omega,cv1⟩
      · dsimp only;omega
    · have hnot : ¬d<5#usize := by scalar_tac
      have hrange := range_next_done d 5#usize hnot
      exact ⟨.done factors,by simp only [weights.Weights.new_loop1_loop0.body,
        hrange,bind_ok,uncurry_apply_pair],True.intro⟩
  obtain ⟨out,success,_⟩ := loop_total
    (fun s : core.ops.range.Range Usize × ValueFactors × K =>
      weights.Weights.new_loop1_loop0.body k s.1 s.2.1 s.2.2)
    Inv (fun s => 5-s.1.start.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv) ({ start:=start, «end»:=5#usize },initial,x)
      ⟨rfl,hs,cx⟩
  exact ⟨out,success⟩

#print axioms endpoint_inner_total
end PTOP.R2L.C
end
