import AspisWideArithmeticRefine

open scoped BigOperators

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Horner expression used by the emitted cubic; pure algebra only. -/
def firstCubic {E : Type} [Semiring E] (alpha a b c d : E) : E :=
  a+alpha*(b+alpha*(c+alpha*d))

/-- Exact emitted cubic on canonical inputs. Challenges are inputs, not
sampler conclusions. No assertion about the accumulator inputs is assumed. -/
theorem first_cubic_refines (alpha : aspis_core.field.wide_exact.WideExact)
    (h : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (SamplerFact_alpha0 : CanonE alpha) (ch : ∀ x ∈ h.val, CanonE x) :
    ∃ z, aspis_r1_cost_probe.verifier.candidate.one_tx.cubic alpha h = Result.ok z ∧
      CanonE z ∧ absE z = firstCubic (absE alpha)
        (absE (h.val[0]'(by simp))) (absE (h.val[1]'(by simp)))
        (absE (h.val[2]'(by simp))) (absE (h.val[3]'(by simp))) := by
  let a := h.val[0]'(by simp)
  let b := h.val[1]'(by simp)
  let c := h.val[2]'(by simp)
  let d := h.val[3]'(by simp)
  have ca : CanonE a := ch a (List.getElem_mem (by simp))
  have cb : CanonE b := ch b (List.getElem_mem (by simp))
  have cc : CanonE c := ch c (List.getElem_mem (by simp))
  have cd : CanonE d := ch d (List.getElem_mem (by simp))
  obtain ⟨p,hp,cp,ep⟩ := wide_mul_refines alpha d SamplerFact_alpha0 cd
  obtain ⟨s,hs,cs,es⟩ := wide_add_refines c p cc cp
  obtain ⟨t,ht,ct,et⟩ := wide_mul_refines alpha s SamplerFact_alpha0 cs
  obtain ⟨u,hu,cu,eu⟩ := wide_add_refines b t cb ct
  obtain ⟨v,hv,cv,ev⟩ := wide_mul_refines alpha u SamplerFact_alpha0 cu
  obtain ⟨z,hz,cz,ez⟩ := wide_add_refines a v ca cv
  refine ⟨z,?_,cz,?_⟩
  · have read (i : Usize) (hi : i.val < 4) : Array.index_usize h i =
        Result.ok (h.val[i.val]'(by simp; omega)) := by simp [Array.index_usize,hi]
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.cubic
    simp only [read 0#usize (by decide),read 1#usize (by decide),
      read 2#usize (by decide),read 3#usize (by decide),UScalar.ofNatCore_val_eq,
      bind_ok]
    change (do let p ← aspis_core.field.wide_exact.WideExact.mul alpha d
               let s ← aspis_core.field.wide_exact.WideExact.add c p
               let t ← aspis_core.field.wide_exact.WideExact.mul alpha s
               let u ← aspis_core.field.wide_exact.WideExact.add b t
               let v ← aspis_core.field.wide_exact.WideExact.mul alpha u
               aspis_core.field.wide_exact.WideExact.add a v) = Result.ok z
    simp only [hp,hs,ht,hu,hv,hz,bind_ok]
  · unfold firstCubic
    rw [ez,ev,eu,et,es,ep]

/-- Moving the cubic through a finite weighted sum. This is an algebra
lemma, not a source refinement or an assumption about actual fold sums. -/
theorem first_cubic_sum {E I : Type} [CommSemiring E] (s : Finset I)
    (alpha : E) (w : I → E) (v : I → Fin 4 → E) :
    firstCubic alpha (∑ i ∈ s, w i*v i 0) (∑ i ∈ s, w i*v i 1)
      (∑ i ∈ s, w i*v i 2) (∑ i ∈ s, w i*v i 3) =
      ∑ i ∈ s, w i*firstCubic alpha (v i 0) (v i 1) (v i 2) (v i 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [firstCubic]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    unfold firstCubic
    ring

#print axioms first_cubic_refines
#print axioms first_cubic_sum
end AspisRefine
