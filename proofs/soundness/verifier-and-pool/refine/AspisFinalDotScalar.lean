import AspisMersenneFold
import AspisFinalArithmeticNeeds

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

/-- The private canonical kernel and public field use the same prime. -/
theorem final_dot_prime : canonical.P = aspis_core.field.P := by
  unfold canonical.P aspis_core.field.P
  rfl

def finalDotFold (x : U64) : U64 :=
  U64.wrapping_add (x &&& core.convert.num.FromU64U32.from canonical.P)
    (U64.wrapping_shr x 31#u32)

/-- No bound on the raw product is assumed beyond its u64 type. -/
theorem final_dot_fold (x : U64) :
    (finalDotFold x).val = mersenneFold x.val ∧ (finalDotFold x).val < 2^34 ∧
      ((finalDotFold x).val : M31Exact) = (x.val : M31Exact) := by
  have hp : core.convert.num.FromU64U32.from canonical.P = UScalar.cast .U64 aspis_core.field.P := by
    rw [final_dot_prime]
    rfl
  have he : (finalDotFold x).val = mersenneFold x.val := by
    simpa only [finalDotFold,hp] using reduce_first_no_wrap x
  refine ⟨he,?_,?_⟩
  · rw [he]
    have hb := mersenneFold_u64_bound x.val (by have := U64.le_max x; omega)
    norm_num; omega
  · rw [he,mersenneFold_residue]

/-- Both additions in the private Dot.push loop are certified before use.
The enclosing public accumulators enforce n<4096. -/
theorem final_dot_add (s raw : U64) (n : Nat) (hn : n < 4096)
    (hs : s.val ≤ n*2^34) :
    (U64.wrapping_add s (finalDotFold raw)).val = s.val+(finalDotFold raw).val ∧
    (U64.wrapping_add s (finalDotFold raw)).val ≤ (n+1)*2^34 ∧
    ((U64.wrapping_add s (finalDotFold raw)).val : M31Exact) =
      (s.val : M31Exact)+(raw.val : M31Exact) := by
  obtain ⟨ef,bf,rf⟩ := final_dot_fold raw
  have he := u64_add_no_wrap s (finalDotFold raw) (by
    have hm : n*2^34 ≤ 4095*2^34 := Nat.mul_le_mul_right _ (by omega)
    norm_num at hs bf hm ⊢
    omega)
  refine ⟨he,?_,?_⟩
  · rw [he]; nlinarith
  · rw [he,Nat.cast_add,rf]

#print axioms final_dot_prime
#print axioms final_dot_fold
#print axioms final_dot_add
end AspisRefine
