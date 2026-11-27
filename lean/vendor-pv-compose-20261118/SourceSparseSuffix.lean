import SourceNativeBoolean

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
noncomputable section
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩
local instance : DecidableEq K := Classical.decEq _

/-- Native suffix recurrence; this uses the exact source equality and bit append. -/
def sparseSuffixWord (coordinates : Slice K) : Nat → Usize :=
  evaluationPrefix (fun i s =>
    (Usize.wrapping_shl s 1#u32) |||
      core.convert.num.FromUsizeBool.from (decide (coordinates.val[i]! = aspis_core.field.QM31.ONE))) 0#usize

/-- All suffix coordinates, including zero coordinates, are consumed in order. -/
theorem sparse_suffix_loop (coordinates : Slice K) :
    ∃ suffix, aspis_statement.constraints_v4.sparse_eq_weights_loop
        { slice := coordinates, i := 0 } 0#usize = ok suffix ∧
      suffix = sparseSuffixWord coordinates coordinates.length := by
  let Inv : core.slice.iter.Iter K × Usize → Prop := fun s =>
    s.1.slice = coordinates ∧ s.1.i ≤ coordinates.length ∧
    s.2 = sparseSuffixWord coordinates s.1.i
  let Post : Usize → Prop := fun suffix => suffix = sparseSuffixWord coordinates coordinates.length
  have step : ∀ s, Inv s → ∃ cf,
      aspis_statement.constraints_v4.sparse_eq_weights_loop.body s.1 s.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ coordinates.length-t.1.i < coordinates.length-s.1.i
      | .done suffix => Post suffix := by
    rintro ⟨⟨slice,i⟩,suffix⟩ ⟨hs,hi,hvalue⟩
    dsimp only at hs hi hvalue
    subst slice
    by_cases hit : i < coordinates.length
    · have hnext : core.slice.iter.IteratorSliceIter.next
          { slice := coordinates, i := i } = ok
          (some coordinates.val[i]!,{ slice := coordinates, i := i+1 }) := by
        simp [core.slice.iter.IteratorSliceIter.next,hit,getElem!_pos coordinates.val i hit]
        rfl
      let out := (Usize.wrapping_shl suffix 1#u32) |||
        core.convert.num.FromUsizeBool.from (decide (coordinates.val[i]! = aspis_core.field.QM31.ONE))
      refine ⟨.cont ({ slice := coordinates,i := i+1 },out),?_,?_,by dsimp only; omega⟩
      · simp only [aspis_statement.constraints_v4.sparse_eq_weights_loop.body,hnext,bind_ok,
          qm31_native_eq,lift,uncurry_apply_pair]
        rfl
      · refine ⟨rfl,by dsimp only; omega,?_⟩
        change out = sparseSuffixWord coordinates (i+1)
        simp only [sparseSuffixWord,evaluationPrefix,hvalue,out]
    · have hnext : core.slice.iter.IteratorSliceIter.next
          { slice := coordinates,i := i } = ok
          (none,{ slice := coordinates,i := i }) := by
        simp [core.slice.iter.IteratorSliceIter.next,hit]
      have hieq : i = coordinates.length := by omega
      refine ⟨.done suffix,?_,?_⟩
      · simp only [aspis_statement.constraints_v4.sparse_eq_weights_loop.body,hnext,bind_ok,uncurry_apply_pair]
      · simpa only [Post,hieq] using hvalue
  apply loop_total
    (fun s : core.slice.iter.Iter K × Usize =>
      aspis_statement.constraints_v4.sparse_eq_weights_loop.body s.1 s.2)
    Inv (fun s => coordinates.length-s.1.i) Post (by
      intro s h
      obtain ⟨cf,hc,hp⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hp
      | done a => exact hp) ({ slice := coordinates,i := 0 },0#usize)
  exact ⟨rfl,by change 0 ≤ coordinates.length; omega,rfl⟩

#print axioms sparse_suffix_loop
end
end PVSim.SourceGuard
