import R2LAttemptCIndexed

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- One pair of bits is transported using native wrapping shifts and or.
The table is arbitrary; only its five-entry read bound is needed. -/
def coverageTauAction (j : Usize) (transport : Array U32 5#usize) (r : Usize) (d : U32) : Result Usize :=
  ok (r ||| Usize.wrapping_shl
    (Usize.wrapping_shr j (U32.wrapping_mul 2#u32 d) &&& 3#usize)
    (U32.wrapping_mul 2#u32 transport[(UScalar.cast .Usize d).val]!))

theorem coverage_tau_cast_bound (d : U32) (entered : d < 5#u32) :
    UScalar.cast .Usize d < 5#usize := by
  scalar_tac

theorem guard3_coverage_tau_body_spec (j : Usize) (transport : Array U32 5#usize)
    (r : Usize) (d : U32) :
    prover.guard3.coverage_tau_loop.body j transport r d =
      indexedStep 5 (fun i : U32 => i.val) (fun i => U32.wrapping_add i 1#u32)
        (coverageTauAction j transport) r d := by
  by_cases entered : d < 5#u32
  · simp only [prover.guard3.coverage_tau_loop.body, indexedStep, coverageTauAction,
      entered, show d.val < 5 from entered, ite_true, lift, bind_ok]
    rw [I2.idx_ok29 transport (UScalar.cast .Usize d) (coverage_tau_cast_bound d entered), bind_ok]
  · simp only [prover.guard3.coverage_tau_loop.body, indexedStep,
      entered, show ¬d.val < 5 from entered, ite_false]

theorem coverage_tau_progress (d : U32) (entered : d.val < 5) :
    (U32.wrapping_add d 1#u32).val = d.val + 1 := by
  rw [U32.wrapping_add_val_eq]
  simp only [show (1#u32).val = 1 from rfl, UScalar.size]
  change (d.val + 1) % 4294967296 = d.val + 1
  exact Nat.mod_eq_of_lt (by omega)

theorem guard3_coverage_tau_loop_spec (j : Usize) (transport : Array U32 5#usize)
    (r : Usize) (d : U32) :
    prover.guard3.coverage_tau_loop j transport r d =
      indexedModel 5 (fun i : U32 => i.val) (fun i => U32.wrapping_add i 1#u32)
        (coverageTauAction j transport) (5-d.val) r d := by
  unfold prover.guard3.coverage_tau_loop
  simp only [guard3_coverage_tau_body_spec]
  exact indexed_loop_spec 5 (fun i : U32 => i.val) (fun i => U32.wrapping_add i 1#u32)
    (coverageTauAction j transport) coverage_tau_progress r d

theorem guard3_coverage_tau_spec (j : Usize) :
    prover.guard3.coverage_tau j =
      indexedModel 5 (fun i : U32 => i.val) (fun i => U32.wrapping_add i 1#u32)
        (coverageTauAction j (Array.make 5#usize [3#u32, 4#u32, 2#u32, 0#u32, 1#u32]))
        5 0#usize 0#u32 := by
  exact guard3_coverage_tau_loop_spec j _ 0#usize 0#u32

#print axioms coverage_tau_cast_bound
#print axioms guard3_coverage_tau_body_spec
#print axioms coverage_tau_progress
#print axioms guard3_coverage_tau_loop_spec
#print axioms guard3_coverage_tau_spec
end PTOP.R2L.C
end
