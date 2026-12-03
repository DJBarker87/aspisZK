import R2LCompileCanonicalWitness
import CompilerRowBindEntry32b

namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- The symbolic list core of reflexivity of the actual byte-array comparison. -/
theorem allM_self (xs : List U8) :
    List.allM (fun xy : U8 × U8 =>
      (do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne xy.1 xy.2
          ok (decide (¬ b = true)))) (xs.zip xs) = ok true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [List.zip, List.allM, core.cmp.impls.PartialEqU8.ne,
      liftFun2, bind_tc_eq, bind_ok] using ih

/-- No comparison-success premise: the native byte equality is reflexive. -/
theorem byte_array_ne_self {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = ok false := by
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = ok true := by
    unfold core.array.equality.PartialEqArray.eq
    simp only [Array.length, a.property, ↓reduceIte]
    exact allM_self a.val
  unfold core.array.equality.PartialEqArray.ne
  rw [he]
  simp only [bind_tc_eq, bind_ok, not_true_eq_false, decide_false]

/-- The adopted Option equality row is sufficient for the conservation guard. -/
theorem conservation_ne_false (std : I1.StdOptionEqU32) (a b total : U32)
    (sum : U32.checked_add a b = some total) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32)
      (U32.checked_add a b) (some total) = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption]
  rw [std, sum]
  simp

/-- Honest value arithmetic supplies checked addition; no execution equation. -/
theorem checked_add_of_conservation (a b total : U32)
    (sum : a.val + b.val = total.val) :
    U32.checked_add a b = some total := by
  have hs := U32.checked_add_bv_spec a b
  cases h : U32.checked_add a b with
  | none =>
    rw [h] at hs
    have hb := total.hmax
    change total.val < 4294967296 at hb
    change U32.max < a.val + b.val at hs
    have hm : U32.max = 4294967295 := U32.max_eq
    rw [hm] at hs
    omega
  | some c =>
    rw [h] at hs
    have hc : c = total := UScalar.eq_of_val_eq (by omega)
    simpa [hc]

#print axioms allM_self
#print axioms byte_array_ne_self
#print axioms conservation_ne_false
#print axioms checked_add_of_conservation
end PTOP.R2L.Inhab
