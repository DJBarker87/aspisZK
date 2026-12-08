import R2LAttemptCEndpointInnerTotal

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Both native endpoint kinds return for canonical coordinates, independently
of the incoming factor cells. The factor arrays are always bounded by type. -/
theorem endpoint_total {Q : Type} [CommSemiring Q]
    (platform : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) (initial : ValueFactors)
    (cz : ∀ (i : Nat) (hi : i < 2),
      ValueCanonical (z.val[i]'(by simpa using hi)).x ∧
      ValueCanonical (z.val[i]'(by simpa using hi)).y) :
    ∃ out, weights.Weights.new_loop1 { start:=0#usize, «end»:=2#usize }
      z initial=ok out := by
  let Inv : core.ops.range.Range Usize × ValueFactors → Prop := fun s =>
    s.1.«end»=2#usize ∧ s.1.start.val≤2
  let Post : ValueFactors → Prop := fun _ => True
  have step : ∀ s, Inv s → ∃ cf,
      weights.Weights.new_loop1.body z s.1 s.2=ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 2-t.1.start.val<2-s.1.start.val
      | .done out => Post out := by
    rintro ⟨⟨k,stop⟩,factors⟩ ⟨hstop,hk⟩
    dsimp only at hstop hk
    subst stop
    by_cases hit : k.val<2
    · obtain ⟨next,hn,hrange⟩ := range_next_small platform k 2#usize (by scalar_tac) (by scalar_tac)
      let point := z.val[k.val]'(by simpa using hit)
      have hz : Array.index_usize z k=ok point := array_index z k (by simpa using hit)
      obtain ⟨q,hq,cq,_⟩ := mulRef point.x point.y (cz k.val hit).1 (cz k.val hit).2
      obtain ⟨x,hx,cx⟩ := weight_double_canonical platform D addRef mulRef point.x (cz k.val hit).1
      let idx := Usize.wrapping_add 3#usize k
      have hidx : idx.val=3+k.val := by
        simpa only [idx,show (3#usize).val=3 from rfl] using add_val platform 3#usize k (by scalar_tac)
      have hfac := index_bang factors idx (by simp;omega)
      let block : Array K 4#usize := Array.make 4#usize [aspis_core.field.QM31.ONE,point.y,point.x,q]
      let updated := factors.set idx ((factors.val[idx.val]!).set 0#usize block)
      have hupdate := array_update factors.val[idx.val]! 0#usize block (by simp)
      obtain ⟨out,hinner⟩ := endpoint_inner_total platform D addRef mulRef k 1#usize updated x hit (by scalar_tac) cx
      dsimp only [idx] at hfac
      dsimp only [block,idx] at hupdate
      dsimp only [updated,idx,block] at hinner
      refine ⟨.cont ({ start:=next, «end»:=2#usize },out),?_,?_,?_⟩
      · simp only [weights.Weights.new_loop1.body,hrange,bind_ok,uncurry_apply_pair,
          hz,hq,lift,Array.index_mut_usize,hfac,bind_tc_ok,hupdate,hx,hinner]
      · exact ⟨rfl,by dsimp only;omega⟩
      · dsimp only;omega
    · have hnot : ¬k<2#usize := by scalar_tac
      have hrange := range_next_done k 2#usize hnot
      exact ⟨.done factors,by simp only [weights.Weights.new_loop1.body,
        hrange,bind_ok,uncurry_apply_pair],True.intro⟩
  obtain ⟨out,success,_⟩ := loop_total
    (fun s : core.ops.range.Range Usize × ValueFactors => weights.Weights.new_loop1.body z s.1 s.2)
    Inv (fun s => 2-s.1.start.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv) ({ start:=0#usize, «end»:=2#usize },initial)
      ⟨rfl,by change 0≤2;omega⟩
  exact ⟨out,success⟩

#print axioms endpoint_total
end PTOP.R2L.C
end
