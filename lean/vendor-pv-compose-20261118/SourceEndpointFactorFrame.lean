import SourceConstructorPair
import SourceNativeBind
import GuardReturning

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def SemanticKindsFrame (initial current : ValueFactors) : Prop :=
  ∀ k : Fin 3, current.val[k.val]! = initial.val[k.val]!

/-- Successful endpoint construction cannot overwrite any semantic kind. -/
theorem endpoint_inner_semantic_frame (word64 : PlatformWord64) (k : Usize)
    (hk : k.val < 2) (initial out : ValueFactors) (x : K) (start : Usize)
    (hs : start.val ≤ 5)
    (returned : weights.Weights.new_loop1_loop0 { start := start,«end» := 5#usize }
      initial k x = ok out) : SemanticKindsFrame initial out := by
  let Inv : core.ops.range.Range Usize × ValueFactors × K → Prop := fun s =>
    s.1.«end» = 5#usize ∧ s.1.start.val ≤ 5 ∧ SemanticKindsFrame initial s.2.1
  let Post : ValueFactors → Prop := SemanticKindsFrame initial
  have step : ∀ s, Inv s → ∀ cf,
      weights.Weights.new_loop1_loop0.body k s.1 s.2.1 s.2.2 = ok cf →
      match cf with
      | .cont t => Inv t ∧ 5-t.1.start.val < 5-s.1.start.val
      | .done result => Post result := by
    rintro ⟨⟨d,stop⟩,factors,v⟩ ⟨hstop,hd,hframe⟩ cf hc
    dsimp only at hstop hd hframe
    subst stop
    by_cases hit : d.val < 5
    · obtain ⟨next,hn,hrange⟩ := range_next_small word64 d 5#usize (by scalar_tac) (by scalar_tac)
      simp only [weights.Weights.new_loop1_loop0.body,hrange,bind_ok,uncurry_apply_pair,lift] at hc
      obtain ⟨y,hy,hc⟩ := native_bind_return _ _ _ hc
      obtain ⟨q,hq,hc⟩ := native_bind_return _ _ _ hc
      let idx := Usize.wrapping_add 3#usize k
      have hidx : idx.val = 3+k.val := by
        have h3 : (3#usize).val = 3 := by scalar_tac
        simpa only [idx,h3] using add_val word64 3#usize k (by scalar_tac)
      have hfac : Array.index_usize factors idx = ok factors.val[idx.val]! :=
        index_bang factors idx (by simp; omega)
      let block : Array K 4#usize := Array.make 4#usize [aspis_core.field.QM31.ONE,v,y,q]
      have hupdate := array_update factors.val[idx.val]! d block (by simpa using hit)
      dsimp only [idx] at hfac
      dsimp only [idx,block] at hupdate
      simp only [Array.index_mut_usize,hfac,bind_ok,bind_tc_ok,uncurry_apply_pair,hupdate] at hc
      obtain ⟨v',hv',hc⟩ := native_bind_return _ _ _ hc
      have hcf := Result.ok.injEq.mp hc
      cases hcf
      refine ⟨⟨rfl,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
      intro t
      change (factors.set idx ((factors.val[idx.val]!).set d block)).val[t.val]! = initial.val[t.val]!
      rw [set_ne factors idx t.val _ (by have ht := t.isLt; omega)]
      exact hframe t
    · have hnot : ¬ d < 5#usize := by scalar_tac
      have hrange := range_next_done d 5#usize hnot
      simp only [weights.Weights.new_loop1_loop0.body,hrange,bind_ok,uncurry_apply_pair] at hc
      have hcf := Result.ok.injEq.mp hc
      cases hcf
      exact hframe
  exact PVGuard.loop_returning
    (fun s : core.ops.range.Range Usize × ValueFactors × K =>
      weights.Weights.new_loop1_loop0.body k s.1 s.2.1 s.2.2)
    Inv (fun s => 5-s.1.start.val) Post (fun s hs cf hc => by
      have h := step s hs cf hc
      cases cf <;> exact h)
    ({ start := start,«end» := 5#usize },initial,x)
    ⟨rfl,hs,by intro t; rfl⟩ out returned

/-- The complete returning endpoint-factor loop frames the three semantic rows. -/
theorem endpoint_semantic_frame (word64 : PlatformWord64)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) (initial out : ValueFactors)
    (returned : weights.Weights.new_loop1 { start := 0#usize,«end» := 2#usize } z initial = ok out) :
    SemanticKindsFrame initial out := by
  let Inv : core.ops.range.Range Usize × ValueFactors → Prop := fun s =>
    s.1.«end» = 2#usize ∧ s.1.start.val ≤ 2 ∧ SemanticKindsFrame initial s.2
  let Post : ValueFactors → Prop := SemanticKindsFrame initial
  have step : ∀ s, Inv s → ∀ cf,
      weights.Weights.new_loop1.body z s.1 s.2 = ok cf →
      match cf with
      | .cont t => Inv t ∧ 2-t.1.start.val < 2-s.1.start.val
      | .done result => Post result := by
    rintro ⟨⟨k,stop⟩,factors⟩ ⟨hstop,hk,hframe⟩ cf hc
    dsimp only at hstop hk hframe
    subst stop
    by_cases hit : k.val < 2
    · obtain ⟨next,hn,hrange⟩ := range_next_small word64 k 2#usize (by scalar_tac) (by scalar_tac)
      have hz := array_index z k (by simpa using hit)
      let point := z.val[k.val]'(by simpa using hit)
      simp only [weights.Weights.new_loop1.body,hrange,bind_ok,uncurry_apply_pair,lift,hz] at hc
      obtain ⟨q,hq,hc⟩ := native_bind_return _ _ _ hc
      let idx := Usize.wrapping_add 3#usize k
      have hidx : idx.val = 3+k.val := by
        have h3 : (3#usize).val = 3 := by scalar_tac
        simpa only [idx,h3] using add_val word64 3#usize k (by scalar_tac)
      have hfac : Array.index_usize factors idx = ok factors.val[idx.val]! :=
        index_bang factors idx (by simp; omega)
      let block : Array K 4#usize := Array.make 4#usize [aspis_core.field.QM31.ONE,point.y,point.x,q]
      let updated := factors.set idx ((factors.val[idx.val]!).set 0#usize block)
      have hupdate := array_update factors.val[idx.val]! 0#usize block (by simp)
      dsimp only [idx] at hfac
      dsimp only [idx,block,point] at hupdate
      simp only [Array.index_mut_usize,hfac,bind_ok,bind_tc_ok,uncurry_apply_pair,hupdate] at hc
      obtain ⟨x,hx,hc⟩ := native_bind_return _ _ _ hc
      obtain ⟨nextFactors,hinner,hc⟩ := native_bind_return _ _ _ hc
      have hi : SemanticKindsFrame updated nextFactors :=
        endpoint_inner_semantic_frame word64 k hit updated nextFactors x 1#usize (by scalar_tac) hinner
      have hcf := Result.ok.injEq.mp hc
      cases hcf
      refine ⟨⟨rfl,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
      intro t
      rw [hi t]
      change (factors.set idx ((factors.val[idx.val]!).set 0#usize block)).val[t.val]! = initial.val[t.val]!
      rw [set_ne factors idx t.val _ (by have ht := t.isLt; omega)]
      exact hframe t
    · have hnot : ¬ k < 2#usize := by scalar_tac
      have hrange := range_next_done k 2#usize hnot
      simp only [weights.Weights.new_loop1.body,hrange,bind_ok,uncurry_apply_pair] at hc
      have hcf := Result.ok.injEq.mp hc
      cases hcf
      exact hframe
  exact PVGuard.loop_returning
    (fun s : core.ops.range.Range Usize × ValueFactors => weights.Weights.new_loop1.body z s.1 s.2)
    Inv (fun s => 2-s.1.start.val) Post (fun s hs cf hc => by
      have h := step s hs cf hc
      cases cf <;> exact h)
    ({ start := 0#usize,«end» := 2#usize },initial)
    ⟨rfl,by change 0 ≤ 2; omega,by intro t; rfl⟩ out returned

#print axioms endpoint_semantic_frame

#print axioms endpoint_inner_semantic_frame
end PVSim.SourceGuard
