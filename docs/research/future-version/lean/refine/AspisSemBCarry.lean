import AspisSemBWindow
import R0P.Digest
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The fixed U64 one-bit shift is exact. -/
theorem semB_carry_shift (index : U64) :
    (U64.wrapping_shr index 1#u32).val=index.val >>> 1 := by
  change (index.bv.ushiftRight (1%64)).toNat=_
  rw [show 1%64=1 from by decide]
  change (index.bv >>> 1).toNat=_
  rw [BitVec.toNat_ushiftRight,UScalar.bv_toNat]

/-- Native low-bit equality and the existing model's natural bit operation. -/
theorem semB_carry_low (index : U64) :
    index &&& 1#u64=0#u64 ↔ index.val &&& 1=0 := by
  constructor
  · intro h
    have e := congrArg UScalar.val h
    simpa only [UScalar.val_and,show (1#u64).val=1 from by scalar_tac,
      show (0#u64).val=0 from by scalar_tac] using e
  · intro h
    apply UScalar.val_eq_imp
    simpa only [UScalar.val_and,show (1#u64).val=1 from by scalar_tac,
      show (0#u64).val=0 from by scalar_tac] using h

theorem semB_carry_loop (index : U64) (carry : Usize) (hc : carry.val≤20) :
    ∃ out, bounded_append_carry_loop index carry=.ok out ∧ out.val≤20 ∧
      out.val=carry.val+R0P.digestTrailingOnes (20-carry.val) index.val := by
  by_cases h20 : carry.val<20
  · by_cases hz : index.val &&& 1=0
    · refine ⟨carry,?_,hc,?_⟩
      · unfold bounded_append_carry_loop
        rw [loop.eq_1]
        simp only [bounded_append_carry_loop.body,show carry<20#usize from h20,ite_true,
          lift,bind_ok,(semB_carry_low index).mpr hz]
      · have hn : 20-carry.val=(20-(carry.val+1))+1 := by omega
        rw [hn,R0P.digestTrailingOnes,if_pos hz,Nat.add_zero]
    · let next := Usize.wrapping_add carry 1#usize
      have en : next.val=carry.val+1 := semB_add carry 1#usize (by scalar_tac)
      obtain ⟨out,ho,co,eo⟩ := semB_carry_loop (U64.wrapping_shr index 1#u32) next (by rw [en]; omega)
      refine ⟨out,?_,co,?_⟩
      · unfold bounded_append_carry_loop
        rw [loop.eq_1]
        simp only [bounded_append_carry_loop.body,show carry<20#usize from h20,ite_true,
          lift,bind_ok,show ¬index &&& 1#u64=0#u64 from fun h => hz ((semB_carry_low index).mp h),ite_false]
        simpa only [bounded_append_carry_loop,bounded_append_carry_loop.body,next,bind_ok,lift] using ho
      · have hn : 20-carry.val=(20-(carry.val+1))+1 := by omega
        rw [eo,en,semB_carry_shift,hn,R0P.digestTrailingOnes,if_neg hz]
        omega
  · refine ⟨carry,?_,hc,?_⟩
    · unfold bounded_append_carry_loop
      rw [loop.eq_1]
      simp only [bounded_append_carry_loop.body,show ¬carry<20#usize from h20,ite_false,bind_ok]
    · rw [show 20-carry.val=0 from by omega,R0P.digestTrailingOnes,Nat.add_zero]
termination_by 20-carry.val
decreasing_by rw [en]; omega

/-- Full U64 domain; the twenty-bit carry scan always succeeds and equals the
existing model, including the saturated case. -/
theorem SemBFact_bounded_append_carry (index : U64) :
    ∃ out, bounded_append_carry index=.ok out ∧ out.val≤20 ∧
      out.val=R0P.digestCarry index.val := by
  obtain ⟨out,ho,co,eo⟩ := semB_carry_loop index 0#usize (by scalar_tac)
  exact ⟨out,ho,co,by simpa only [show (0#usize).val=0 from by scalar_tac,Nat.sub_zero,
    Nat.zero_add,R0P.digestCarry] using eo⟩

#print axioms semB_carry_shift
#print axioms semB_carry_low
#print axioms semB_carry_loop
#print axioms SemBFact_bounded_append_carry
end AspisRefine.Semantic
