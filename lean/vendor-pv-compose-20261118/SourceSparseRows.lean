import SourceSparseSuffix

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def sparseNativeRow (p : Usize) (trailing : U32) (suffix : Usize) : Usize :=
  Usize.wrapping_shl p trailing ||| suffix

/-- Exact row-generator order and coefficients, before interpreting the
prefix evaluator. No full sparse/raw identity is a premise. -/
theorem sparse_weight_rows_loop (word64 : PlatformWord64)
    (point : Array K 10#usize) (prefixLen trailing : U32) (suffix count : Usize)
    (hcount : count.val ≤ 1024) (prefixValue : Usize → K)
    (hp : ∀ p : Usize, p.val < count.val →
      aspis_statement.constraints_v4.sparse_eq_prefix_weight point p prefixLen = ok (prefixValue p)) :
    ∃ out, aspis_statement.constraints_v4.sparse_eq_weight_rows_loop point prefixLen
        trailing suffix count (alloc.vec.Vec.new (Usize × K)) 0#usize = ok out ∧
      out.length = count.val ∧ ∀ i, i < count.val →
        ∃ p : Usize, p.val = i ∧ out.val[i]! = (sparseNativeRow p trailing suffix,prefixValue p) := by
  let Inv : alloc.vec.Vec (Usize × K) × Usize → Prop := fun s =>
    s.1.length = s.2.val ∧ s.2.val ≤ count.val ∧ ∀ i, i < s.2.val →
      ∃ p : Usize, p.val = i ∧ s.1.val[i]! = (sparseNativeRow p trailing suffix,prefixValue p)
  let Post : alloc.vec.Vec (Usize × K) → Prop := fun out =>
    out.length = count.val ∧ ∀ i, i < count.val →
      ∃ p : Usize, p.val = i ∧ out.val[i]! = (sparseNativeRow p trailing suffix,prefixValue p)
  have step : ∀ s, Inv s → ∃ cf,
      aspis_statement.constraints_v4.sparse_eq_weight_rows_loop.body point prefixLen trailing suffix count s.1 s.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ count.val-t.2.val < count.val-s.2.val
      | .done out => Post out := by
    rintro ⟨weights,p⟩ ⟨hlen,hpbound,hentries⟩
    dsimp only at hlen hpbound hentries
    by_cases hit : p.val < count.val
    · have hlt : p < count := by scalar_tac
      have hspace : weights.length < Usize.max := by rw [hlen]; scalar_tac
      have hs : ∀ (r : Result (alloc.vec.Vec (Usize × K))) (P : alloc.vec.Vec (Usize × K) → Prop),
          (r ⦃ P ⦄) ↔ ∃ v, r = ok v ∧ P v := by intro r P; cases r <;> simp
      obtain ⟨next,hpush,hvalues⟩ := (hs _ _).mp
        (alloc.vec.Vec.push_spec weights (sparseNativeRow p trailing suffix,prefixValue p) hspace)
      have hn : (Usize.wrapping_add p 1#usize).val = p.val+1 := by
        simpa using add_val word64 p 1#usize (by scalar_tac)
      have hlength : next.length = p.val+1 := by
        change next.val.length = _
        rw [hvalues,List.length_append,List.length_singleton]
        exact congrArg (fun x => x+1) hlen
      refine ⟨.cont (next,Usize.wrapping_add p 1#usize),?_,?_,?_⟩
      · simp only [aspis_statement.constraints_v4.sparse_eq_weight_rows_loop.body,hlt,ite_true,
          lift,bind_ok,hp p hit]
        change (do let w ← alloc.vec.Vec.push weights (sparseNativeRow p trailing suffix,prefixValue p); ok (cont (w,Usize.wrapping_add p 1#usize))) = _
        simp only [hpush,bind_tc_ok]
      · refine ⟨by change next.length = (Usize.wrapping_add p 1#usize).val; omega,
          by change (Usize.wrapping_add p 1#usize).val ≤ count.val; omega,?_⟩
        intro i hi
        change i < (Usize.wrapping_add p 1#usize).val at hi
        by_cases hi' : i < p.val
        · obtain ⟨q,hq,he⟩ := hentries i hi'
          refine ⟨q,hq,?_⟩
          have hiw : i < weights.val.length := by change i < weights.length; omega
          rw [hvalues,List.getElem!_eq_getElem?_getD,List.getElem?_append_left hiw]
          simpa only [List.getElem!_eq_getElem?_getD] using he
        · have heq : i = p.val := by omega
          subst i
          refine ⟨p,rfl,?_⟩
          rw [hvalues]
          have hl : weights.val.length = p.val := hlen
          simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (l₁ := weights.val) (l₂ := [(sparseNativeRow p trailing suffix,prefixValue p)]) (i := p.val) (by omega),hl,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
      · change count.val-(Usize.wrapping_add p 1#usize).val < count.val-p.val
        omega
    · have hn : ¬ p < count := by scalar_tac
      have heq : p.val = count.val := by omega
      refine ⟨.done weights,?_,?_,?_⟩
      · simp only [aspis_statement.constraints_v4.sparse_eq_weight_rows_loop.body,hn,ite_false]
      · omega
      · simpa only [heq] using hentries
  apply loop_total
    (fun s : alloc.vec.Vec (Usize × K) × Usize =>
      aspis_statement.constraints_v4.sparse_eq_weight_rows_loop.body point prefixLen trailing suffix count s.1 s.2)
    Inv (fun s => count.val-s.2.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv) (alloc.vec.Vec.new (Usize × K),0#usize)
  exact ⟨rfl,by change 0 ≤ count.val; omega,by intro i hi; change i < 0 at hi; omega⟩

#print axioms sparse_weight_rows_loop
end PVSim.SourceGuard
