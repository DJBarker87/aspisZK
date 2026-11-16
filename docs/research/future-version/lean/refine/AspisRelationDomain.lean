import AspisRelationRound

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

/-- Finite source semantics on arbitrary bytes and arbitrary limbs. Together with
field_read_cases, this exposes every panic, arithmetic abort, and ignored suffix. -/
def polynomialRun (bytes : Slice U8) (x : aspis_core.field.wide_exact.WideExact)
    (a : aspis_core.field.wide_exact.WideExact) : Nat → Result aspis_core.field.wide_exact.WideExact
  | 0 => .ok a
  | n+1 => do
    let m ← aspis_core.field.wide_exact.WideExact.mul a x
    let b ← weights.field bytes (Usize.ofNat (n % 32) (by scalar_tac))
    let s ← aspis_core.field.wide_exact.WideExact.add m b
    polynomialRun bytes x s n

theorem polynomial_loop_expands (bytes : Slice U8) (x a : aspis_core.field.wide_exact.WideExact)
    (n : Nat) (hn : n ≤ 7) (i : Usize) (hi : i.val = n) :
    verifier.polynomial_loop bytes x a i = polynomialRun bytes x a n := by
  induction n generalizing a i with
  | zero =>
    have hz : i = 0#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst i
    unfold verifier.polynomial_loop
    rw [loop]
    simp [verifier.polynomial_loop.body,polynomialRun]
  | succ n ih =>
    have hip : i > 0#usize := by scalar_tac
    have hs : 1024 < UScalar.size .Usize := by
      simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
      cases System.Platform.numBits_eq <;> simp_all
    have hp : (Usize.wrapping_sub i 1#usize).val = n := by
      rw [Usize.wrapping_sub_val_eq]
      simp only [show (1#usize).val = 1 from by scalar_tac,hi]
      rw [show n+1+(UScalar.size .Usize-1) = n+UScalar.size .Usize from by omega]
      simp only [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have he : Usize.wrapping_sub i 1#usize = Usize.ofNat (n % 32) (by scalar_tac) := by
      apply UScalar.val_eq_imp
      rw [hp]
      symm
      scalar_tac
    unfold verifier.polynomial_loop
    rw [loop]
    simp only [verifier.polynomial_loop.body,hip,ite_true,lift,bind_ok,polynomialRun,he]
    simp only [Aeneas.Std.bind_assoc,bind_ok]
    congr 1
    funext m
    congr 1
    funext b
    congr 1
    funext s
    have hh := ih s (by omega) (Usize.ofNat (n % 32) (by scalar_tac)) (by scalar_tac)
    simpa only [verifier.polynomial_loop,verifier.polynomial_loop.body,lift,bind_ok] using hh

/-- No validity, length, canonicality, or sampler premise. -/
theorem polynomial_whole_domain (bytes : Slice U8) (x : aspis_core.field.wide_exact.WideExact) :
    verifier.polynomial bytes x = polynomialRun bytes x aspis_core.field.wide_exact.WideExact.ZERO 7 :=
  polynomial_loop_expands bytes x aspis_core.field.wide_exact.WideExact.ZERO 7 (by omega) 7#usize (by scalar_tac)


/-- Exact whole-domain relation behaviour. Boundary rejection happens before the
remaining coefficient reads; malformed later coefficients need not be reached. -/
theorem finish_relation_round_whole_domain (bytes : Slice U8)
    (alpha claim : aspis_core.field.wide_exact.WideExact) (round : Usize) :
    verifier.finish_relation_round bytes alpha claim round = (do
      let b0 ← weights.field bytes 0#usize
      let b4 ← weights.field bytes 4#usize
      let lhs ← aspis_core.field.wide_exact.WideExact.add b0 b4
      let rhs ← aspis_core.field.wide_exact.WideExact.mul_m31 claim weights.QUARTER
      let mismatch ← core.cmp.PartialEq.ne.trait_default
        aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact lhs rhs
      if mismatch then .ok (.Err verifier.Error.Relation)
      else do
        let z ← polynomialRun bytes alpha aspis_core.field.wide_exact.WideExact.ZERO 7
        .ok (.Ok z)) := by
  simp only [verifier.finish_relation_round,trace.value,lift,bind_ok,polynomial_whole_domain]

#print axioms polynomial_loop_expands
#print axioms polynomial_whole_domain
#print axioms finish_relation_round_whole_domain
end AspisRefine.Relation
