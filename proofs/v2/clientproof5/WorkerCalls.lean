import ClientTasks
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.m31_simd
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option pp.maxSteps 150

def reversals :=
  (∀ i : Usize, i.val < 2048 →
    ∃ y, AspisV2Client.core.num.U32.reverse_bits (UScalar.cast .U32 (Usize.wrapping_mul i 1024#usize)) = .ok y) ∧
  (∀ i : Usize, i.val < 128 →
    (∃ y, AspisV2Client.core.num.U8.reverse_bits (UScalar.cast .U8 (Usize.wrapping_mul 2#usize i)) = .ok y) ∧
    (∃ y, AspisV2Client.core.num.U8.reverse_bits
      (UScalar.cast .U8 (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize)) = .ok y))

theorem fillCalls (d u : BlockDomainF5) (table : SharedLoPoints) (start : Usize)
    (h : d.fill_block table start = .ok u) :
    ∃ y, AspisV2Client.core.num.U32.reverse_bits (UScalar.cast .U32 start) = .ok y := by
  unfold BlockDomainF5.fill_block at h
  obtain ⟨_,_,h⟩ := returned h
  simp only [lift,bind_ok] at h
  obtain ⟨y,rev,_⟩ := returned h
  exact ⟨y,rev⟩

theorem byteCalls (coeffs : Array M31x4 256#usize) (m : Usize) (tw : alloc.vec.Vec U32)
    (i : Usize) (hi : i.val < 128) (v z : Slice M31x4)
    (h : BlockDomainF5.eval_256_m31x4_loop0 ⟨0#usize,128#usize⟩ coeffs v m tw = .ok z) :
    (∃ y, AspisV2Client.core.num.U8.reverse_bits (UScalar.cast .U8 (Usize.wrapping_mul 2#usize i)) = .ok y) ∧
    (∃ y, AspisV2Client.core.num.U8.reverse_bits
      (UScalar.cast .U8 (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize)) = .ok y) := by
  suffices ∀ n : Nat, ∀ j : Usize, j.val+n = i.val → ∀ a,
      BlockDomainF5.eval_256_m31x4_loop0 ⟨j,128#usize⟩ coeffs a m tw = .ok z →
      (∃ y, AspisV2Client.core.num.U8.reverse_bits (UScalar.cast .U8 (Usize.wrapping_mul 2#usize i)) = .ok y) ∧
      (∃ y, AspisV2Client.core.num.U8.reverse_bits
        (UScalar.cast .U8 (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize)) = .ok y) from
    this i.val 0#usize (Nat.zero_add _) v h
  intro n
  induction n with
  | zero =>
    intro j eq a ha
    have e := UScalar.val_eq_imp j i (by omega)
    subst j
    unfold BlockDomainF5.eval_256_m31x4_loop0 at ha
    rw [loop.eq_1] at ha
    simp only [BlockDomainF5.eval_256_m31x4_loop0.body,more i 128#usize hi,uncurry,
      bind_ok,lift,Std.bind_assoc] at ha
    obtain ⟨x,left,ha⟩ := returned ha
    obtain ⟨_,_,ha⟩ := returned ha
    obtain ⟨y,right,_⟩ := returned ha
    exact ⟨⟨x,left⟩,y,right⟩
  | succ n ih =>
    intro j eq a ha
    have lt : j.val < 128 := by omega
    unfold BlockDomainF5.eval_256_m31x4_loop0 at ha
    rw [loop.eq_1] at ha
    simp only [BlockDomainF5.eval_256_m31x4_loop0.body,more j 128#usize lt,uncurry,
      bind_ok,lift,Std.bind_assoc] at ha
    iterate 4
      obtain ⟨_,_,ha⟩ := returned ha
    obtain ⟨⟨_,_⟩,_,ha⟩ := returned ha
    obtain ⟨_,_,ha⟩ := returned ha
    simp only [BlockDomainF5.eval_256_m31x4_loop0,BlockDomainF5.eval_256_m31x4_loop0.body,
      lift,bind_ok] at ih
    exact ih (inc j) (by rw [number j 128#usize lt]; omega) _ ha

theorem encodeCalls (d e : BlockDomainF5) (n : Usize)
    (job : Array (Array (Array M31x4 256#usize) 4#usize) 8#usize)
    (a b : Slice U8) (c c' : Channels) (s s' : Slice M31x4)
    (h : encode_c1_block_into_loop0 ⟨0#usize,8#usize⟩ d job a c s n = .ok (e,b,c',s')) :
    ∀ i : Usize, i.val < 128 →
    (∃ y, AspisV2Client.core.num.U8.reverse_bits (UScalar.cast .U8 (Usize.wrapping_mul 2#usize i)) = .ok y) ∧
    (∃ y, AspisV2Client.core.num.U8.reverse_bits
      (UScalar.cast .U8 (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize)) = .ok y) := by
  unfold encode_c1_block_into_loop0 at h
  rw [loop.eq_1] at h
  simp only [encode_c1_block_into_loop0.body,more 0#usize 8#usize (by decide),uncurry,
    bind_ok,lift,Std.bind_assoc] at h
  obtain ⟨_,run,_⟩ := returned h
  unfold encode_c1_block_into_loop0_loop0 at run
  rw [loop.eq_1] at run
  simp only [encode_c1_block_into_loop0_loop0.body,more 0#usize 4#usize (by decide),uncurry,
    bind_ok,lift,Std.bind_assoc] at run
  iterate 2
    obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,ev,_⟩ := returned run
  unfold BlockDomainF5.eval_256_m31x4 at ev
  simp only [lift,bind_ok] at ev
  obtain ⟨_,_,ev⟩ := returned ev
  obtain ⟨_,init,_⟩ := returned ev
  exact fun i hi => byteCalls _ _ _ i hi _ _ init

#print axioms encodeCalls
end V2.ClientProof.Interval
