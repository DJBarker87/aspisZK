import SourceValueComplement
import SourceTrailingBoolean

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

noncomputable def sparsePrefixFactor (point : Array K 10#usize) (p n i : Nat) : K :=
  if p / 2^(n-1-i) % 2 = 0 then nativeComplement point.val[i]! else point.val[i]!

theorem sparse_prefix_bit (word64 : PlatformWord64) (p : Usize) (n i : U32)
    (hn : n.val ≤ 10) (hi : i.val < n.val) :
    ((Usize.wrapping_shr p (U32.wrapping_sub (U32.wrapping_sub n 1#u32) i)) &&& 1#usize).val =
      p.val / 2^(n.val-1-i.val) % 2 := by
  have hs : (U32.wrapping_sub (U32.wrapping_sub n 1#u32) i).val = n.val-1-i.val := by
    rw [PVSourcePort.M31.wrap_sub_val _ _ (by
      rw [PVSourcePort.M31.wrap_sub_val _ _ (by scalar_tac)]
      change i.val ≤ n.val-1
      omega),PVSourcePort.M31.wrap_sub_val _ _ (by scalar_tac)]
    rfl
  unfold Usize.wrapping_shr
  have hand : ∀ a b : Usize, (a &&& b).val = a.val &&& b.val :=
    fun a b => BitVec.toNat_and _ _
  rw [hand,PVSourcePort.wrapping_shr_nat,hs]
  have hbits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits,word64]
  rw [hbits,Nat.mod_eq_of_lt (by omega)]
  change (p.val/2^(n.val-1-i.val)) &&& 1 = _
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

/-- The emitted prefix step uses the same native complement as the factor constructor. -/
theorem sparse_prefix_step {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (weight value : K) (p : Usize) (n i : U32)
    (hw : ValueCanonical weight) (hv : ValueCanonical value)
    (hn : n.val ≤ 10) (hi : i.val < n.val) :
    ∃ out, aspis_statement.constraints_v4.sparse_eq_weight_step weight p n i value = ok out ∧
      ValueCanonical out ∧ D out = D weight *
        D (if p.val/2^(n.val-1-i.val)%2 = 0 then nativeComplement value else value) := by
  obtain ⟨hcomp,hvalid⟩ := native_complement_canonical word64 value hv
  let bit := (Usize.wrapping_shr p (U32.wrapping_sub (U32.wrapping_sub n 1#u32) i)) &&& 1#usize
  have hb := sparse_prefix_bit word64 p n i hn hi
  have hb' : bit.val = p.val/2^(n.val-1-i.val)%2 := hb
  have hzeroVal : (0#usize).val = 0 := by scalar_tac
  have hz : (bit = 0#usize) ↔ p.val/2^(n.val-1-i.val)%2 = 0 := by
    constructor
    · intro h
      have hh := congrArg UScalar.val h
      simpa only [hb',hzeroVal] using hh
    · intro h
      apply UScalar.eq_of_val_eq
      simpa only [hb',hzeroVal] using h
  by_cases ht : bit = 0#usize
  · obtain ⟨out,he,hv',hd⟩ := mulRef weight (nativeComplement value) hw hvalid
    refine ⟨out,?_,hv',?_⟩
    · simp only [aspis_statement.constraints_v4.sparse_eq_weight_step,lift,bind_ok]
      change (do let v ← (if bit = 0#usize then aspis_core.field.QM31.sub aspis_core.field.QM31.ONE value else ok value); aspis_core.field.QM31.mul weight v) = _
      simp only [if_pos ht,hcomp,bind_ok,bind_tc_ok,he]
    · simpa only [if_pos (hz.mp ht)] using hd
  · obtain ⟨out,he,hv',hd⟩ := mulRef weight value hw hv
    refine ⟨out,?_,hv',?_⟩
    · simp only [aspis_statement.constraints_v4.sparse_eq_weight_step,lift,bind_ok]
      change (do let v ← (if bit = 0#usize then aspis_core.field.QM31.sub aspis_core.field.QM31.ONE value else ok value); aspis_core.field.QM31.mul weight v) = _
      simp only [if_neg ht,bind_ok,bind_tc_ok,he]
    · simpa only [if_neg (fun h => ht (hz.mpr h))] using hd

#print axioms sparse_prefix_bit
#print axioms sparse_prefix_step
end PVSim.SourceGuard
