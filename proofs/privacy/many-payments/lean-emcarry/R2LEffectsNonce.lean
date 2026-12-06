import R2LEffectsBoundary

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Pure monadic list core; keeps the callback opaque during induction. -/
theorem allM_zip_refl {A : Type} (p : A × A → Result Bool)
    (hp : ∀ x, p (x,x) = ok true) (xs : List A) :
    List.allM p (List.zip xs xs) = ok true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zip_cons_cons, List.allM, hp, bind_tc_eq, bind_ok]
    exact ih

/-- The scalar callback is normalized only after the list proof is complete. -/
theorem byte_eq_self_list (xs : List U8) :
    List.allM (fun (p : U8 × U8) => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      ok (!b)) (List.zip xs xs) = ok true := by
  apply allM_zip_refl
  intro x
  simp [core.cmp.PartialEqU8, core.cmp.impls.PartialEqU8.ne, liftFun2, lift,
    bind_tc_eq, bind_ok]

/-- The actual native array-equality operation returns true on any byte array
compared with itself; no external equality row is assumed. -/
theorem byte_array_eq_self {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = ok true := by
  simp only [core.array.equality.PartialEqArray.eq]
  exact byte_eq_self_list a.val

/-- Every entropy implementation and initial state: a zero supplied nonce
returns RepeatedZeroBlock without entering its fill operation. -/
theorem source_zero_nonce {T : Type} (entropyInst : EntropySource T) (entropy : T) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy entropyInst
      (Array.repeat 32#usize 0#u8) entropy =
    ok (core.result.Result.Err StateOnlyAttemptEntropyError.RepeatedZeroBlock, entropy) := by
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy, byte_array_eq_self,
    bind_tc_eq, bind_ok, Bool.true_eq, ite_true]

#print axioms allM_zip_refl
#print axioms byte_eq_self_list
#print axioms byte_array_eq_self
#print axioms source_zero_nonce
end PTOP.R2L
end
