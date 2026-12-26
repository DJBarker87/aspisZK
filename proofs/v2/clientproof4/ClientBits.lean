import ClientPublic
import ClientDecode
noncomputable section
namespace V2.ClientProof.Construction.Value
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open V2.ClientProof.Interval (inc number more ended)
open Sound
open scoped V2.Sound.Concrete Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

abbrev Grid := Table 24#usize

def Writes (a u : Grid) (i j : Nat) (x : U32) :=
  read u i j = some x ∧ ∀ c r, i ≠ c ∨ j ≠ r → read u c r = read a c r

theorem save (a : Grid) (i j : Usize) (x : U32)
    (ha : Fits a) (hi : i.val < 24) (hj : j.val < 1024) (hx : x.val < P24) :
    ∃ v old, Array.index_mut_usize a i = .ok (v,a.set i) ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v j =
        .ok (old,v.set j) ∧ Fits (a.set i (v.set j x)) ∧
      Writes a (a.set i (v.set j x)) i.val j.val x := by
  obtain ⟨v,old,h,m,f,_⟩ := put a i j x ha hi hj hx
  obtain ⟨w,e,mem⟩ := pick a i hi
  have eq : v = w := by
    simp only [Array.index_mut_usize,e,bind_tc_ok,Result.ok.injEq,Prod.mk.injEq] at h
    exact h.1.symm
  subst w
  have len := (ha v mem).1
  refine ⟨v,old,h,m,f,?_,unchanged h⟩
  simp [read,Array.set_val_eq,alloc.vec.Vec.set_val_eq,hi,len,hj]

def bit (x : U32) (j : Nat) := x.val / 2^j % 2

theorem bitEq (x : U32) (i : Usize) (hi : i.val < 30) :
    (U32.wrapping_shr x (UScalar.cast .U32 i) &&& 1#u32).val = bit x i.val := by
  have cast : (UScalar.cast .U32 i).val = i.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    change i.val < 2^32
    omega
  change ((x.bv >>> ((UScalar.cast .U32 i).val % UScalarTy.U32.numBits)) &&& ((1 : BitVec 32))).toNat = _
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,cast,Nat.mod_eq_of_lt (by change i.val < 32; omega),
    Nat.shiftRight_eq_div_pow,show ((1 : BitVec 32)).toNat = 1 from rfl,Nat.and_one_is_mod]
  rfl

theorem expand (x n : Nat) :
    (∑ i ∈ Finset.range n, 2^i * (x / 2^i % 2)) + 2^n * (x / 2^n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_assoc,pow_succ,← Nat.div_div_eq_div_mul,
      mul_assoc (2^n),← mul_add,Nat.mod_add_div]
    exact ih

theorem binary (x : U32) (h : x.val < 2^30) (f : IOP.Payment.State)
    (val : ∀ j < 30, f j = (bit x j : F)) :
    IOP.Payment.binaryValue f = x.val ∧ ∀ i, IOP.Payment.bits f i = 0 := by
  constructor
  · have e := expand x.val 30
    rw [Nat.div_eq_of_lt h,mul_zero,add_zero,← Fin.sum_univ_eq_sum_range] at e
    have m := congrArg (fun n : Nat => (n : F)) e
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at m
    unfold IOP.Payment.binaryValue
    exact (Finset.sum_congr rfl (fun (i : Fin 30) _ => congrArg ((2:F)^i.val * ·) (val i i.isLt))).trans m
  intro i
  unfold IOP.Payment.bits
  split
  · rename_i hi
    rw [val i hi]
    have b : bit x i = 0 ∨ bit x i = 1 := by unfold bit; omega
    rcases b with e|e <;> simp [e]
  rfl

#print axioms save
#print axioms bitEq
#print axioms binary
end V2.ClientProof.Construction.Value
