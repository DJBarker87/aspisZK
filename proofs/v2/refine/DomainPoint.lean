import DomainTableA

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK.Honest.Trial
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe.fast_domain
open AspisV2.aspis_core.r0.domain

-- Ported from AspisGeometryIndices.lean at 1b85fbcc301, widened from 9 to 11 bits.
theorem usize_mask2047 (u : Usize) : (u &&& 2047#usize).val = u.val % 2048 := by
  rw [UScalar.val_and]
  change u.val &&& (2 ^ 11 - 1) = u.val % 2 ^ 11
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem usize_shr11 (u : Usize) : (Usize.wrapping_shr u 11#u32).val = u.val / 2048 := by
  have hb : 11 < UScalarTy.Usize.numBits := by
    have := System.Platform.le_numBits
    change 11 < System.Platform.numBits
    omega
  change (u.bv.ushiftRight (11 % UScalarTy.Usize.numBits)).toNat = _
  rw [Nat.mod_eq_of_lt hb, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem usize_div_ok (x y : Usize) (hy : y.val ≠ 0) :
    ∃ q, (x / y : Result Usize) = Result.ok q ∧ q.val = x.val / y.val := by
  have hbv : y.bv ≠ 0 := fun h => hy (by change y.bv.toNat = 0; rw [h]; rfl)
  refine ⟨⟨x.bv / y.bv⟩, ?_, ?_⟩
  · change UScalar.div x y = _
    unfold UScalar.div
    simp only [bne_iff_ne, ne_eq, hbv, not_false_eq_true, ↓reduceIte, BitVec.udiv_eq]
  · change (x.bv / y.bv).toNat = x.bv.toNat / y.bv.toNat
    exact BitVec.toNat_udiv

theorem usize_mod_ok (x y : Usize) (hy : y.val ≠ 0) :
    ∃ r, (x % y : Result Usize) = Result.ok r ∧ r.val = x.val % y.val := by
  refine ⟨⟨x.bv % y.bv⟩, ?_, ?_⟩
  · change UScalar.rem x y = _
    unfold UScalar.rem
    simp only [bne_iff_ne, ne_eq, hy, not_false_eq_true, ↓reduceIte, BitVec.umod_eq]
  · change (x.bv % y.bv).toNat = x.bv.toNat % y.bv.toNat
    exact BitVec.toNat_umod

theorem fibre_count_val : aspis_core.r0.FIBRE_COUNT = Result.ok 2097152#usize := by
  unfold aspis_core.r0.FIBRE_COUNT
  have hb : 21 < UScalarTy.Usize.numBits := by
    have := System.Platform.le_numBits
    change 21 < System.Platform.numBits
    omega
  have hge : (0 : Int) ≤ (21#i32).val := by decide
  have hto : (21#i32).toNat = 21 := by decide
  change UScalar.shiftLeft_IScalar 1#usize 21#i32 = Result.ok 2097152#usize
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
  simp only [hge, ↓reduceIte, hto, hb]
  congr 1
  apply UScalar.eq_of_val_eq
  change ((1#usize).bv <<< 21).toNat = (2097152#usize).val
  have hlt : 2097152 < 2 ^ UScalarTy.Usize.numBits := by
    have := UScalar.hBounds 2097152#usize
    simpa [UScalar.ofNatCore_val_eq] using this
  rw [BitVec.toNat_shiftLeft, show (1#usize).bv.toNat = 1 by rfl,
    show 1 <<< 21 = 2097152 by decide, Nat.mod_eq_of_lt hlt, UScalar.ofNatCore_val_eq]

theorem fibre_index_new_ok (u : Usize) (hu : u.val < 2097152) :
    FibreIndex.new u = Result.ok (.Ok u) := by
  simp only [FibreIndex.new, fibre_count_val, bind_ok]
  have hlt : u < 2097152#usize := by
    rw [UScalar.lt_equiv]
    exact hu
  simp only [hlt, ↓reduceIte]

theorem fibre_point_refines (u : FibreIndex) (hu : u.val < 2097152) :
    ∃ pt, fibre_point u = Result.ok pt ∧
      CanonM31 pt.x ∧ CanonM31 pt.y ∧
      (absM31 pt.x, absM31 pt.y) = Domain.factored u.val := by
  have hlo_val : (u &&& 2047#usize).val = u.val % 2048 := usize_mask2047 u
  have hhi_val : (Usize.wrapping_shr u 11#u32).val = u.val / 2048 := usize_shr11 u
  obtain ⟨rA, erA, vrA⟩ := usize_div_ok (u &&& 2047#usize) 64#usize (by decide)
  obtain ⟨cA, ecA, vcA⟩ := usize_mod_ok (u &&& 2047#usize) 64#usize (by decide)
  obtain ⟨rB, erB, vrB⟩ := usize_div_ok (Usize.wrapping_shr u 11#u32) 64#usize (by decide)
  obtain ⟨cB, ecB, vcB⟩ := usize_mod_ok (Usize.wrapping_shr u 11#u32) 64#usize (by decide)
  have hrA : rA.val < 32 := by
    rw [vrA, hlo_val, UScalar.ofNatCore_val_eq]; omega
  have hcA : cA.val < 64 := by
    rw [vcA, hlo_val, UScalar.ofNatCore_val_eq]; omega
  have hrB : rB.val < 16 := by
    rw [vrB, hhi_val, UScalar.ofNatCore_val_eq]; omega
  have hcB : cB.val < 64 := by
    rw [vcB, hhi_val, UScalar.ofNatCore_val_eq]; omega
  obtain ⟨rowA', pA, erowA, epA, cpA1, cpA2, vpA⟩ := tableA_refines rA cA hrA hcA
  obtain ⟨rowB', pB, erowB, epB, cpB1, cpB2, vpB⟩ := tableB_refines rB cB hrB hcB
  rcases pA with ⟨a0, a1⟩
  rcases pB with ⟨b0, b1⟩
  obtain ⟨z, ez, cz1, cz2, vz⟩ := cm31_mul_refines ⟨a0, a1⟩ ⟨b0, b1⟩ cpA1 cpA2 cpB1 cpB2
  have eqA : 64 * rA.val + cA.val = u.val % 2048 := by
    rw [vrA, vcA, hlo_val, UScalar.ofNatCore_val_eq]; omega
  have eqB : 64 * rB.val + cB.val = u.val / 2048 := by
    rw [vrB, vcB, hhi_val, UScalar.ofNatCore_val_eq]; omega
  have tv : ∀ x y : U32, table_value (x, y) = Result.ok { a := x, b := y } := fun _ _ => rfl
  refine ⟨⟨z.a, z.b⟩, ?_, cz1, cz2, ?_⟩
  · simp only [fibre_point, FibreIndex.get, bind_ok, bind_lift,
      erA, ecA, erowA, epA, tv, erB, ecB, erowB, epB, ez]
  · rw [vz, vpA, vpB, eqA, eqB, Domain.factored]

theorem line_node_refines (u : FibreIndex) (i : Line₁) (heq : u.val = (Exchange.line i).val) :
    ∃ x, line_node u = Result.ok x ∧ CanonM31 x ∧ absM31 x = Domain.node i := by
  have hu : u.val < 2097152 := by
    rw [heq]
    exact (Exchange.line i).isLt
  obtain ⟨pt, ept, cpx, _, vpt⟩ := fibre_point_refines u hu
  obtain ⟨sq, dbl, res, esq, edbl, eres, cres, vres⟩ := folded_node pt.x cpx
  refine ⟨res, ?_, cres, ?_⟩
  · simp only [line_node, ept, bind_ok, esq, edbl, eres]
  · have hx : absM31 pt.x = (Domain.factored (Exchange.line i).val).1 := by
      have := congrArg Prod.fst vpt
      simpa [heq] using this
    rw [vres, hx, Domain.node]

#print axioms usize_mask2047
#print axioms usize_shr11
#print axioms usize_div_ok
#print axioms usize_mod_ok
#print axioms fibre_count_val
#print axioms fibre_index_new_ok
#print axioms fibre_point_refines
#print axioms line_node_refines
end
end V2.Refine.OnlineProof
