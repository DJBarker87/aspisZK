import WideScan
import TaggedShape
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open AspisV2.aspis_r1_cost_probe.f5w24_verify

theorem groups_ok (b : Slice U8) (n : ℕ) (len : b.val.length = 20*n) :
    wordsOK (bytes b.val) (20*n) ↔ ∀ i < n, groupOK b i := by
  have eq : (bytes b.val).length = 20*n := by simp [bytes,len]
  constructor
  · intro ok i hi j hj
    rw [show 20*i+4*j = 4*(5*i+j) by omega]
    exact ok.2 _ (by omega)
  · intro all
    refine ⟨eq,fun i hi => ?_⟩
    have e := all (i/5) (by omega) (i%5) (by omega)
    rwa [show 20*(i/5)+4*(i%5) = 4*i by omega] at e

def twice (u : U32) := U64.wrapping_mul 2#u64 (UScalar.cast .U64 u)

theorem wide_invalid (b : Slice U8) (old t : Quintic)
    (bad : ¬ wordsOK (bytes b.val) 540) :
    wide_round_f5 b old t = Result.ok (.Err .Semantic) := by
  by_cases len : b.val.length = 540
  · obtain ⟨v,read,ok,_⟩ := field_read b 0#usize (by rw [len]; decide)
    let c := Array.repeat 27#usize Quintic.ZERO
    have upd : Array.update c 0#usize v = Result.ok (Aeneas.Std.Array.set c 0#usize v) := by
      simp [Array.update,Aeneas.Std.Array.set]
    obtain ⟨a,m,x,y,z,q,r,run,clear⟩ := wide_scan b len (Aeneas.Std.Array.set c 0#usize v)
      (flagF v) (twice (limb v 0)) (twice (limb v 1)) (twice (limb v 2))
      (twice (limb v 3)) (twice (limb v 4)) 1#usize (by decide)
    have mask : (m &&& 2147483648#u32) ≠ 0#u32 := by
      rw [Ne,clear_mask,clear,clear_five,ok]
      rintro ⟨first,more⟩
      apply bad
      apply (groups_ok b 27 len).mpr
      intro i hi
      cases i with
      | zero => exact first
      | succ i => exact more _ (Nat.succ_pos _) hi
    have l : Slice.len b = 540#usize := UScalar.val_eq_imp _ _ len
    unfold c at upd run
    unfold twice flagF flag at run
    simp only [wide_round_f5,f5w24_format.F_BYTES,bind_lift,wrapping_product 27#usize 20#usize 540#usize rfl,
      l,ne_eq,not_true_eq_false,↓reduceIte,read,upd,idx0,idx1,idx2,idx3,idx4,
      bind_ok,run,bne_iff_ne]
    exact ite_eq_left mask
  · have ne : Slice.len b ≠ 540#usize := fun e => len (congrArg UScalar.val e)
    simp only [wide_round_f5,f5w24_format.F_BYTES,bind_lift,wrapping_product 27#usize 20#usize 540#usize rfl,
      bne_iff_ne]
    rw [ite_eq_left ne]

#print axioms groups_ok
#print axioms wide_invalid
end
end V2.Refine
