import AspisFinalPairNoWrap
import AspisFinalKOf
import AspisFinalDotScalar

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- The exact widening order of the pair-expansion capture. -/
def finalPairLimbs (x : aspis_core.field.QM31) : Array U64 4#usize :=
  Array.make 4#usize [core.convert.num.FromU64U32.from x.c0.a,
    core.convert.num.FromU64U32.from x.c0.b,core.convert.num.FromU64U32.from x.c1.a,
    core.convert.num.FromU64U32.from x.c1.b]

def finalPairWord (delta l0 l1 l01 a b ab : U64) : U64 :=
  U64.wrapping_add (U64.wrapping_add (U64.wrapping_add delta (U64.wrapping_mul l0 a))
    (U64.wrapping_mul l1 b)) (U64.wrapping_mul l01 ab)

@[simp] theorem final_u64_zero_add (x : U64) : U64.wrapping_add 0#u64 x = x := by
  apply UScalar.val_eq_imp
  simpa only [UScalar.ofNatCore_val_eq,Nat.zero_add] using u64_add_no_wrap 0#u64 x
    (by have := U64.le_max x; change 0+x.val < 18446744073709551616; omega)

theorem final_pair_limbs_bound (x : aspis_core.field.QM31) (hx : CanonQM31 x) (k : Fin 4) :
    ((finalPairLimbs x).val[k.val]'(by simp)).val < 2147483648 := by
  rcases k with ⟨k,hk⟩
  interval_cases k
  all_goals simp only [finalPairLimbs,Array.make,Array.from_val,List.getElem_cons_zero,
    List.getElem_cons_succ,core.convert.num.FromU64U32.from_val_eq]
  all_goals first
    | (have h := hx.1.1; unfold CanonM31 P at h; omega)
    | (have h := hx.1.2; unfold CanonM31 P at h; omega)
    | (have h := hx.2.1; unfold CanonM31 P at h; omega)
    | (have h := hx.2.2; unfold CanonM31 P at h; omega)

def finalPairFactorRaw (x y xy : aspis_core.field.QM31) (a b ab : aspis_core.field.M31) :
    Result aspis_core.field.QM31 :=
  let l0 := finalPairLimbs x
  let l1 := finalPairLimbs y
  let l01 := finalPairLimbs xy
  let av := core.convert.num.FromU64U32.from a
  let bv := core.convert.num.FromU64U32.from b
  let abv := core.convert.num.FromU64U32.from ab
  aspis_r1_cost_probe.verifier.candidate.one_tx.k_of (Array.make 4#usize [
    finalPairWord 1#u64 l0.val[0] l1.val[0] l01.val[0] av bv abv,
    finalPairWord 0#u64 l0.val[1] l1.val[1] l01.val[1] av bv abv,
    finalPairWord 0#u64 l0.val[2] l1.val[2] l01.val[2] av bv abv,
    finalPairWord 0#u64 l0.val[3] l1.val[3] l01.val[3] av bv abv])

/-- Complete arithmetic of a paired factor's four source limbs. xy and ab
are ordinary canonical operands here; their product identities are supplied
by the actual source multiplications at the consuming loop, not assumed here. -/
theorem final_pair_factor_raw_refines (x y xy : aspis_core.field.QM31)
    (a b ab : aspis_core.field.M31) (hx : CanonQM31 x) (hy : CanonQM31 y) (hxy : CanonQM31 xy)
    (ha : CanonM31 a) (hb : CanonM31 b) (hab : CanonM31 ab) :
    ∃ z, finalPairFactorRaw x y xy a b ab = Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = 1 + absQM31 x * algebraMap M31Exact QM31Exact (absM31 a) +
        absQM31 y * algebraMap M31Exact QM31Exact (absM31 b) +
        absQM31 xy * algebraMap M31Exact QM31Exact (absM31 ab) := by
  let av := core.convert.num.FromU64U32.from a
  let bv := core.convert.num.FromU64U32.from b
  let abv := core.convert.num.FromU64U32.from ab
  have base (m : aspis_core.field.M31) (hm : CanonM31 m) :
      (core.convert.num.FromU64U32.from m).val < 2147483648 := by
    rw [core.convert.num.FromU64U32.from_val_eq]
    unfold CanonM31 P at hm
    omega
  have word (k : Fin 4) (delta : U64) (hd : delta.val ≤ 1) :
      (finalPairWord delta (finalPairLimbs x).val[k.val] (finalPairLimbs y).val[k.val]
        (finalPairLimbs xy).val[k.val] av bv abv).val =
        delta.val + ((finalPairLimbs x).val[k.val]).val*av.val +
          ((finalPairLimbs y).val[k.val]).val*bv.val + ((finalPairLimbs xy).val[k.val]).val*abv.val := by
    obtain ⟨_,_,_,_,_,e,_,_⟩ := final_pair_limb_no_wrap
      (finalPairLimbs x).val[k.val] (finalPairLimbs y).val[k.val] (finalPairLimbs xy).val[k.val]
      av bv abv delta (final_pair_limbs_bound x hx k) (final_pair_limbs_bound y hy k)
      (final_pair_limbs_bound xy hxy k) (base a ha) (base b hb) (base ab hab) hd
    exact e
  let w0 := finalPairWord 1#u64 (finalPairLimbs x).val[0] (finalPairLimbs y).val[0] (finalPairLimbs xy).val[0] av bv abv
  let w1 := finalPairWord 0#u64 (finalPairLimbs x).val[1] (finalPairLimbs y).val[1] (finalPairLimbs xy).val[1] av bv abv
  let w2 := finalPairWord 0#u64 (finalPairLimbs x).val[2] (finalPairLimbs y).val[2] (finalPairLimbs xy).val[2] av bv abv
  let w3 := finalPairWord 0#u64 (finalPairLimbs x).val[3] (finalPairLimbs y).val[3] (finalPairLimbs xy).val[3] av bv abv
  obtain ⟨z,hz,cz,ez⟩ := final_k_of_refines w0 w1 w2 w3
  refine ⟨z,hz,cz,?_⟩
  rw [ez]
  have e0 := word 0 1#u64 (by decide)
  have e1 := word 1 0#u64 (by decide)
  have e2 := word 2 0#u64 (by decide)
  have e3 := word 3 0#u64 (by decide)
  change w0.val = _ at e0
  change w1.val = _ at e1
  change w2.val = _ at e2
  change w3.val = _ at e3
  ext <;> simp [e0,e1,e2,e3,absQM31,absCM31,absM31,finalPairLimbs,av,bv,abv,
    Nat.cast_add,Nat.cast_mul] <;> ring <;> rfl

#print axioms final_u64_zero_add
#print axioms final_pair_limbs_bound
#print axioms final_pair_factor_raw_refines
end AspisRefine
