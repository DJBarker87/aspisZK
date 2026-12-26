import ClientStages
noncomputable section
namespace V2.ClientProof.Buffer
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended returned Channels Pack reversals)
open V2.ClientProof.Matrix (pick Range plus)
open Domain (both Shape)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 130000
set_option pp.maxSteps 200

open BlockDomainF5

theorem twiddle (d : BlockDomainF5) (h : Shape d) (i : Usize) (lt : i.val < 8) :
    ∃ t, Array.index_usize d.lvl_even i = .ok t ∧ t.val.length = Domain.width i.val := by
  have hi : i.val < d.lvl_even.val.length := by rw [d.lvl_even.property]; exact lt
  exact ⟨_,Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem hi),h.rows _ lt⟩

theorem arithmetic (n : Nat) (h : n < 7) :
    2^n*(1024/2^n) = 1024 ∧ 1024/2^n = 2*(1024/2^(n+1)) := by
  interval_cases n <;> decide

theorem depth (i : Usize) (lt : i.val < 7) (t : alloc.vec.Vec U32)
    (len : t.val.length = Domain.width i.val) (s : V) (hs : s.val.length = 1024) :
    Overwrites 1024 (eval_256_m31x4.stage 1024#usize i t.deref s) := by
  let j := UScalar.cast .U32 i
  have eq : j.val = i.val := by
    unfold j
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
  have small : j.val < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits,h]; omega
    | inr h => rw [UScalarTy.numBits,h]; omega
  let top := Usize.wrapping_shl 1#usize j
  let c := Usize.wrapping_shr 1024#usize j
  let k := Usize.wrapping_shr c 1#u32
  have e : top.val = 2^i.val := by
    change ((1#usize).bv <<< (j.val % UScalarTy.Usize.numBits)).toNat = _
    rw [Nat.mod_eq_of_lt small, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,eq]
    change 1 * 2^i.val % 2^UScalarTy.Usize.numBits = _
    rw [Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  have f : c.val = 1024/2^i.val := (Domain.shift j (by omega)).trans (by rw [eq])
  have g : k.val = Domain.width i.val := by
    rw [show k.val = c.val/2 from (Domain.even c).2,f,Domain.width,pow_succ,← Nat.div_div_eq_div_mul]
  have sizes : top.val*c.val = 1024 ∧ c.val = 2*k.val := by
    rw [e,f,g,Domain.width]
    exact arithmetic i.val lt
  unfold eval_256_m31x4.stage
  simp only [lift,bind_ok]
  exact later top k c (by rw [e]; positivity) sizes.1 sizes.2 t.deref (by rw [alloc.vec.Vec.deref,Slice.from_val,len,g]) s hs

theorem evaluate (calls : reversals) (d : BlockDomainF5) (h : Shape d) (a : Coeff)
    (x y u v : V) (hx : x.val.length = 1024) (hy : y.val.length = 1024)
    (hu : u.val.length = 1024) (hv : v.val.length = 1024) :
    ∃ p q, d.eval_256_m31x4 a x u = .ok (p,q) ∧ d.eval_256_m31x4 a y v = .ok (p,q) ∧
      p.val.length = 1024 ∧ q.val.length = 1024 := by
  have shift : Usize.wrapping_shr 1024#usize 8#u32 = 4#usize := by
    apply UScalar.val_eq_imp; rw [Domain.shift _ (by decide)]; rfl
  obtain ⟨t7,e7,l7⟩ := twiddle d h 7#usize (by decide)
  obtain ⟨z7,r7,s7,h7⟩ := firstStage calls a t7 l7 u v hu hv
  obtain ⟨t6,e6,l6⟩ := twiddle d h 6#usize (by decide)
  obtain ⟨z6,r6,s6,h6⟩ := depth 6#usize (by decide) _ l6 z7 h7 x y hx hy
  obtain ⟨t5,e5,l5⟩ := twiddle d h 5#usize (by decide)
  obtain ⟨z5,r5,_,h5⟩ := depth 5#usize (by decide) _ l5 z6 h6 z7 z7 h7 h7
  obtain ⟨t4,e4,l4⟩ := twiddle d h 4#usize (by decide)
  obtain ⟨z4,r4,_,h4⟩ := depth 4#usize (by decide) _ l4 z5 h5 z6 z6 h6 h6
  obtain ⟨t3,e3,l3⟩ := twiddle d h 3#usize (by decide)
  obtain ⟨z3,r3,_,h3⟩ := depth 3#usize (by decide) _ l3 z4 h4 z5 z5 h5 h5
  obtain ⟨t2,e2,l2⟩ := twiddle d h 2#usize (by decide)
  obtain ⟨z2,r2,_,h2⟩ := depth 2#usize (by decide) _ l2 z3 h3 z4 z4 h4 h4
  obtain ⟨t1,e1,l1⟩ := twiddle d h 1#usize (by decide)
  obtain ⟨z1,r1,_,h1⟩ := depth 1#usize (by decide) _ l1 z2 h2 z3 z3 h3 h3
  obtain ⟨t0,e0,l0⟩ := twiddle d h 0#usize (by decide)
  obtain ⟨z0,r0,_,h0⟩ := depth 0#usize (by decide) _ l0 z1 h1 z2 z2 h2 h2
  refine ⟨z0,z1,?_,?_,h0,h1⟩ <;>
    simp only [eval_256_m31x4,h.len,lift,bind_ok,shift,e7,e6,e5,e4,e3,e2,e1,e0,
      r7,s7,r6,s6,r5,r4,r3,r2,r1,r0]

#print axioms evaluate
end V2.ClientProof.Buffer
