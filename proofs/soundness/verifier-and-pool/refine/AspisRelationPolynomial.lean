import AspisRelationFieldRefine
import AspisRelationBytes
import R1OpeningPolynomialView

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower
open scoped BigOperators

/-- The source loop's descending Horner recurrence, with an arbitrary accumulator. -/
def horner (c : Nat → WideExact) (x : WideExact) (a : WideExact) : Nat → WideExact
  | 0 => a
  | n+1 => horner c x (a*x+c n) n

theorem horner_sum (c : Nat → WideExact) (x a : WideExact) (n : Nat) :
    horner c x a n = a*x^n + ∑ i ∈ Finset.range n, c i*x^i := by
  induction n generalizing a with
  | zero => simp [horner]
  | succ n ih => rw [horner,ih,Finset.sum_range_succ,pow_succ]; ring

/-- Prefix-valid polynomial bytes: only the seven decoded coefficients are required;
this does not require, or ignore, the source's behaviour on invalid bytes. -/
def Coefficients (bytes : Slice U8) (c : Fin 7 → WideExact) : Prop :=
  224 ≤ bytes.val.length ∧ ∀ i : Fin 7,
    AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (fieldChunk bytes i.val)) = some (c i)

/-- Counted emitted loop, with the wrapping decrement proved non-wrapping. -/
theorem polynomial_loop_refines (bytes : Slice U8) (c : Fin 7 → WideExact)
    (hbytes : Coefficients bytes c) (x a : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (ha : CanonE a) (n : Nat) (hn : n ≤ 7)
    (i : Usize) (hi : i.val = n) :
    ∃ z, verifier.polynomial_loop bytes x a i = .ok z ∧ CanonE z ∧
      absE z = horner (fun j => if h : j < 7 then c ⟨j,h⟩ else 0) (absE x) (absE a) n := by
  induction n generalizing a i with
  | zero =>
    have hz : i = 0#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst i
    refine ⟨a,?_,ha,rfl⟩
    unfold verifier.polynomial_loop
    rw [loop]
    simp [verifier.polynomial_loop.body]
  | succ n ih =>
    have hip : i > 0#usize := by scalar_tac
    have hp : (Usize.wrapping_sub i 1#usize).val = n := by
      rw [Usize.wrapping_sub_val_eq]
      simp only [show (1#usize).val = 1 from by scalar_tac,hi]
      have hs : 1024 < UScalar.size .Usize := by
        simp only [UScalar.size_def, UScalarTy.Usize_numBits_eq]
        cases System.Platform.numBits_eq <;> simp_all
      rw [show n+1+(UScalar.size .Usize-1) = n+UScalar.size .Usize from by omega]
      simp only [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show n < UScalar.size .Usize by omega)
    obtain ⟨m,hm,cm,em⟩ := wide_mul_refines a x ha hx
    obtain ⟨b,hb,cb,eb⟩ := field_read_refines bytes (Usize.wrapping_sub i 1#usize)
      (by rw [hp]; omega) (by rw [hp]; have := hbytes.1; omega) (c ⟨n,by omega⟩)
      (by simpa only [hp] using hbytes.2 ⟨n,by omega⟩)
    obtain ⟨s,hs,cs,es⟩ := wide_add_refines m b cm cb
    obtain ⟨z,hz,cz,ez⟩ := ih s cs (by omega) (Usize.wrapping_sub i 1#usize) hp
    refine ⟨z,?_,cz,?_⟩
    · unfold verifier.polynomial_loop at hz ⊢
      rw [loop]
      simp only [verifier.polynomial_loop.body,hip,ite_true,lift,bind_ok,hm,hb,hs]
      simpa only [verifier.polynomial_loop.body,lift,bind_ok] using hz
    · rw [ez,horner,es,em,eb]
      simp only [dif_pos (show n < 7 by omega)]

/-- Literal emitted polynomial equals the existing opening-polynomial model. -/
theorem polynomial_refines (bytes : Slice U8) (c : Fin 7 → WideExact)
    (hbytes : Coefficients bytes c) (alpha : aspis_core.field.wide_exact.WideExact)
    (SamplerFact_alpha : CanonE alpha) :
    ∃ z, verifier.polynomial bytes alpha = .ok z ∧ CanonE z ∧
      absE z = (AspisR1.OpeningPolynomialView.polynomial c).eval (absE alpha) := by
  obtain ⟨z,hz,cz,ez⟩ := polynomial_loop_refines bytes c hbytes alpha
    aspis_core.field.wide_exact.WideExact.ZERO SamplerFact_alpha e_zero_canon 7 (by omega) 7#usize (by scalar_tac)
  refine ⟨z,hz,cz,?_⟩
  rw [ez,horner_sum,absE_zero,zero_mul,zero_add,AspisR1.OpeningPolynomialView.polynomial_eval]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [j.isLt]

#print axioms horner_sum
#print axioms polynomial_loop_refines
#print axioms polynomial_refines
end AspisRefine.Relation
