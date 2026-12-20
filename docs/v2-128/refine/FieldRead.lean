import BadWord
import LeafBytes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem slice_word (x : Bytes) (k n i : ℕ) (h : i+4 ≤ n) :
    Payload.word (slice x k n) i = Payload.word x (k+i) := by
  simp only [Payload.word,slice,List.getElem?_take,List.getElem?_drop,
    ite_eq_left (show i < n by omega),ite_eq_left (show i+1 < n by omega),
    ite_eq_left (show i+2 < n by omega),ite_eq_left (show i+3 < n by omega),Nat.add_assoc]

def groupOK (b : Slice U8) (i : ℕ) :=
  ∀ j < 5, Payload.word (bytes b.val) (20*i+4*j) < p

theorem field_read (b : Slice U8) (i : Usize) (bound : 20*i.val+20 ≤ b.val.length) :
    ∃ v, f5w24_weights.field_f b i = Result.ok v ∧ (CanonF v ↔ groupOK b i.val) ∧
      absF v = readF (bytes b.val) i.val := by
  let a := Usize.wrapping_mul 20#usize i
  let z := Usize.wrapping_add a 20#usize
  have hi : b.val.length < UScalar.size .Usize := UScalar.hSize (Slice.len b)
  have ha : a.val = 20*i.val := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have hz : z.val = 20*i.val+20 := by
    rw [Usize.wrapping_add_val_eq,ha,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s,e,f⟩ := leaf_slice b a z (by omega) (by omega)
  rw [show z.val-a.val = 20 by omega,ha] at f
  have h : s.val.length = 20 := by
    have t := congrArg List.length f
    simp only [bytes,slice,List.length_map,List.length_take,List.length_drop] at t
    omega
  refine ⟨unpack s,?_,?_,?_⟩
  · unfold z a at e
    simp only [f5w24_weights.field_f,bind_lift,e,bind_ok,
      slice_at s 0#usize (by rw [h]; simp),
      slice_at s 1#usize (by rw [h]; simp),
      slice_at s 2#usize (by rw [h]; simp),
      slice_at s 3#usize (by rw [h]; simp),
      slice_at s 4#usize (by rw [h]; simp),
      slice_at s 5#usize (by rw [h]; simp),
      slice_at s 6#usize (by rw [h]; simp),
      slice_at s 7#usize (by rw [h]; simp),
      slice_at s 8#usize (by rw [h]; simp),
      slice_at s 9#usize (by rw [h]; simp),
      slice_at s 10#usize (by rw [h]; simp),
      slice_at s 11#usize (by rw [h]; simp),
      slice_at s 12#usize (by rw [h]; simp),
      slice_at s 13#usize (by rw [h]; simp),
      slice_at s 14#usize (by rw [h]; simp),
      slice_at s 15#usize (by rw [h]; simp),
      slice_at s 16#usize (by rw [h]; simp),
      slice_at s 17#usize (by rw [h]; simp),
      slice_at s 18#usize (by rw [h]; simp),
      slice_at s 19#usize (by rw [h]; simp),
      UScalar.ofNatCore_val_eq]
    rfl
  · rw [unpack_ok,f]
    unfold groupOK
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [slice_word _ _ _ _ (by omega)]
  · rw [unpack_value,f]
    unfold readF
    congr 1
    funext j
    rw [Nat.mul_zero,Nat.zero_add,slice_word _ _ _ _ (by omega)]

#print axioms slice_word
#print axioms field_read
end
end V2.Refine
