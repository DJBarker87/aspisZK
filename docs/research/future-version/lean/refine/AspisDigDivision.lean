import AspisDigSamplerDecode

/-! Symbolic base-2^32 long division used by the pinned qm31_div_pass.
No recurrence on concrete 256-bit numerals is normalised here. -/
set_option autoImplicit false
namespace AspisRefine.SamplerDivision
open Aeneas Aeneas.Std AspisX1

abbrev B : Nat := 2^32
abbrev P : Nat := 2^31-1

def dividend (r w : Nat) : Nat := r * B + w

/-- The loop invariant supplies precisely the S1 shift and narrowing bounds. -/
theorem step_bounds (r w : Nat) (hr : r < P) (hw : w < B) :
    r * B < 2^64 ∧ dividend r w < P * B ∧
    dividend r w < 2^64 ∧ dividend r w / P < B ∧
    dividend r w % P < P := by
  dsimp only [P, B] at hr hw ⊢
  have hd : dividend r w < P * B := by unfold dividend B P; omega
  refine ⟨by omega, hd, by dsimp only [P, B] at hd; omega, ?_, Nat.mod_lt _ (by decide)⟩
  exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [P, B, Nat.mul_comm] using hd)

/-- One append preserves the division equation for the processed prefix. -/
theorem prefix_step (n q r w : Nat) (inv : n = P*q+r) :
    n*B+w = P*(q*B + dividend r w / P) + dividend r w % P := by
  have h := Nat.mod_add_div (dividend r w) P
  unfold dividend at h ⊢
  rw [inv]
  nlinarith

/-- A high-to-low word stream, as visited by qm31_div_pass (indices 7..0). -/
def rank (n : Nat) : List Nat → Nat
  | [] => n
  | w :: ws => rank (n*B+w) ws

def divide (q r : Nat) : List Nat → Nat × Nat
  | [] => (q,r)
  | w :: ws => divide (q*B+dividend r w/P) (dividend r w%P) ws

/-- Symbolic invariant for any number of limbs; only the limb and remainder
bounds are preconditions, not correctness of any sampler. -/
theorem divide_invariant (ws : List Nat) (n q r : Nat)
    (inv : n = P*q+r) (hr : r < P) (hw : ∀ w ∈ ws, w < B) :
    rank n ws = P*(divide q r ws).1 + (divide q r ws).2 ∧
    (divide q r ws).2 < P := by
  induction ws generalizing n q r with
  | nil => exact ⟨inv, hr⟩
  | cons w ws ih =>
    exact ih _ _ _ (prefix_step n q r w inv)
      (step_bounds r w hr (hw w (by simp))).2.2.2.2
      (fun v hv => hw v (by simp [hv]))

/-- At termination the invariant uniquely identifies both quotient and residue. -/
theorem divide_correct (ws : List Nat) (hw : ∀ w ∈ ws, w < B) :
    divide 0 0 ws = (rank 0 ws / P, rank 0 ws % P) := by
  obtain ⟨he, hr⟩ := divide_invariant ws 0 0 0 (by simp) (by decide) hw
  apply Prod.ext <;> dsimp only
  · dsimp only [P] at he hr ⊢
    omega
  · dsimp only [P] at he hr ⊢
    omega

/-- The actual emitted wrapping shift is exact under the invariant. -/
theorem remainder_shift_no_wrap (r : U64) (hr : r.val < P) :
    (U64.wrapping_shl r 32#u32).val = r.val * B := by
  change (r.bv.shiftLeft (32 % 64)).toNat = _
  change (r.bv <<< (32 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft]
  simp only [Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]
  exact Nat.mod_eq_of_lt (step_bounds r.val 0 hr (by decide)).1

/-- Narrowing the quotient to u32 is lossless at every division step. -/
theorem quotient_cast_no_wrap (r w : Nat) (hr : r < P) (hw : w < B)
    (d : U64) (hd : d.val = dividend r w / P) :
    (UScalar.cast .U32 d).val = dividend r w / P := by
  rw [UScalar.cast_val_eq, hd]
  exact Nat.mod_eq_of_lt (step_bounds r w hr hw).2.2.2.1

#print axioms step_bounds
#print axioms prefix_step
#print axioms divide_invariant
#print axioms divide_correct
#print axioms remainder_shift_no_wrap
#print axioms quotient_cast_no_wrap
end AspisRefine.SamplerDivision
