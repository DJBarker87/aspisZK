import SourceEvaluationFold

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Explicit arithmetic refinement premise for the exact emitted operation. -/
def QM31AddRefinement {Q : Type} [Add Q] (valid : K → Prop) (D : K → Q) : Prop :=
  ∀ a b, valid a → valid b → ∃ c,
    aspis_core.field.QM31.add a b = ok c ∧ valid c ∧ D c = D a + D b

def QM31MulRefinement {Q : Type} [Mul Q] (valid : K → Prop) (D : K → Q) : Prop :=
  ∀ a b, valid a → valid b → ∃ c,
    aspis_core.field.QM31.mul a b = ok c ∧ valid c ∧ D c = D a * D b

theorem slice_index_bang {T : Type} [Inhabited T] (v : Slice T) (i : Usize)
    (hi : i.val < v.length) : Slice.index_usize v i = ok v.val[i.val]! := by
  have hs : ∀ (r : Result T) (P : T → Prop),
      (r ⦃ P ⦄) ↔ ∃ v, r = ok v ∧ P v := by intro r P; cases r <;> simp
  obtain ⟨x,hx,he⟩ := (hs _ _).mp (Slice.index_usize_spec v i hi)
  simpa only [he,getElem!_pos v.val i.val hi] using hx

theorem vec_index_bang {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok v.val[i.val]! := by
  have hs : ∀ (r : Result T) (P : T → Prop),
      (r ⦃ P ⦄) ↔ ∃ v, r = ok v ∧ P v := by intro r P; cases r <;> simp
  obtain ⟨x,hx,he⟩ := (hs _ _).mp (alloc.vec.Vec.index_usize_spec v i hi)
  rw [alloc.vec.Vec.index_slice_index]
  simpa only [he,getElem!_pos v.val i.val hi] using hx

/-- This is the actual emitted evaluator loop, for arbitrary sparse entries.
It does not identify sparse_eq_weights with Weights.raw. -/
theorem multilinear_loop_inner_product {Q : Type} [Semiring Q]
    (word64 : PlatformWord64) (valid : K → Prop) (D : K → Q)
    (addRef : QM31AddRefinement valid D) (mulRef : QM31MulRefinement valid D)
    (column : Slice K) (weights : alloc.vec.Vec (Usize × K)) (initial : K)
    (hinit : valid initial)
    (hcol : ∀ r, r < column.length → valid column.val[r]!)
    (hweights : ∀ i, i < weights.length →
      weights.val[i]!.1.val < column.length ∧ valid weights.val[i]!.2)
    (hlen : (alloc.vec.Vec.len weights).val = weights.length)
    (hbound : weights.length < 2^64) :
    ∃ out, aspis_statement.constraints_v4.multilinear_evaluate_qm31_loop
        column weights initial 0#usize = ok out ∧ valid out ∧
      D out = D initial + ∑ i ∈ Finset.range weights.length,
        D weights.val[i]!.2 * D column.val[weights.val[i]!.1.val]! := by
  let term : Nat → Q := fun i =>
    D weights.val[i]!.2 * D column.val[weights.val[i]!.1.val]!
  obtain ⟨out,he,hvalid,hout⟩ := evaluation_loop word64
    (fun s => aspis_statement.constraints_v4.multilinear_evaluate_qm31_loop.body
      column weights s.1 s.2) D valid (fun i s => s + term i)
    initial (alloc.vec.Vec.len weights) (by omega) hinit (by
      intro s i hs hi
      have hiw : i.val < weights.length := by omega
      obtain ⟨hrow,hw⟩ := hweights i.val hiw
      have hc := hcol weights.val[i.val]!.1.val hrow
      obtain ⟨prod,hprod,hvp,hdp⟩ := mulRef _ _ hw hc
      obtain ⟨sum,hsum,hvs,hds⟩ := addRef _ _ hs hvp
      refine ⟨sum,?_,hvs,?_⟩
      · have hit : i < alloc.vec.Vec.len weights := by scalar_tac
        simp only [aspis_statement.constraints_v4.multilinear_evaluate_qm31_loop.body,
          hit,ite_true,vec_index_bang weights i hiw,bind_ok]
        rcases hp : weights.val[i.val]! with ⟨row,q⟩
        simp only [hp] at hrow hprod
        simp only [uncurry_apply_pair,slice_index_bang column row hrow,hprod,hsum,bind_ok,lift]
      · simpa only [term,hdp] using hds) (by
      intro s i hs hi
      simp only [aspis_statement.constraints_v4.multilinear_evaluate_qm31_loop.body,
        hi,ite_false])
  refine ⟨out,he,hvalid,?_⟩
  rw [evaluationPrefix_inner_product,hlen] at hout
  exact hout

#print axioms slice_index_bang
#print axioms vec_index_bang
#print axioms multilinear_loop_inner_product
end PVSim.SourceGuard
