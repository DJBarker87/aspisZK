import I3ValueRangeModel
import I3LinearsReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] UScalar.cMax

theorem value_reconstruction_polynomial (platform : I1.PlatformWord64)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cx : ∀ q ∈ openings.xor12_z.val, CanonQM31 q)
    (z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ j, j < 16 → (z j).eval x=absQM31 openings.z[j]!)
    (es : ∀ j, j < 16 → (succ j).eval x=absQM31 openings.succ_z[j]!)
    (ex : ∀ j, j < 16 → (xor j).eval x=absQM31 openings.xor12_z[j]!)
    (a b b1 ab c c1 out : aspis_core.field.QM31)
    (ha : aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10 openings.z=ok a)
    (hb : aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10 openings.succ_z=ok b)
    (hb1 : aspis_core.field.QM31.mul_m31 b (U32.wrapping_shl 1#u32 10#u32)=ok b1)
    (hab : aspis_core.field.QM31.add a b1=ok ab)
    (hc : aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10 openings.xor12_z=ok c)
    (hc1 : aspis_core.field.QM31.mul_m31 c (U32.wrapping_shl 1#u32 20#u32)=ok c1)
    (hout : aspis_core.field.QM31.add ab c1=ok out) :
    CanonQM31 out ∧ absQM31 out=(valueReconstructionPolynomial z succ xor).eval x := by
  have vm10 : (U32.wrapping_shl 1#u32 10#u32).val=1024 := by
    change (U32.wrapping_shl 1#u32 10#u32).bv.toNat=1024
    simp only [U32.wrapping_shl_bv_eq,BitVec.toNat_shiftLeft,UScalar.bv_toNat]
    decide
  have vm20 : (U32.wrapping_shl 1#u32 20#u32).val=1048576 := by
    change (U32.wrapping_shl 1#u32 20#u32).bv.toNat=1048576
    simp only [U32.wrapping_shl_bv_eq,BitVec.toNat_shiftLeft,UScalar.bv_toNat]
    decide
  have cm10 : CanonM31 (U32.wrapping_shl 1#u32 10#u32) := by unfold CanonM31; rw [vm10]; decide
  have cm20 : CanonM31 (U32.wrapping_shl 1#u32 20#u32) := by unfold CanonM31; rw [vm20]; decide
  have em10 : baseToQ (absM31 (U32.wrapping_shl 1#u32 10#u32))=(2 : QM31Exact)^10 := by
    rw [baseToQ_word,vm10]
    norm_num
  have em20 : baseToQ (absM31 (U32.wrapping_shl 1#u32 20#u32))=(2 : QM31Exact)^20 := by
    rw [baseToQ_word,vm20]
    norm_num
  obtain ⟨ca,ea⟩ := reconstruct_10_polynomial platform openings.z cz z x ez a ha
  obtain ⟨cb,eb⟩ := reconstruct_10_polynomial platform openings.succ_z cs succ x es b hb
  obtain ⟨cb1,eb1⟩ := qm31_scalar_polynomial b b1 _ cb cm10 (reconstructionPolynomial succ 10) x eb hb1
  rw [em10] at eb1
  obtain ⟨cab,eab⟩ := qm31_add_polynomial a b1 ab ca cb1 (reconstructionPolynomial z 10)
    (reconstructionPolynomial succ 10*C (2^10)) x ea eb1 hab
  obtain ⟨cc,ec⟩ := reconstruct_10_polynomial platform openings.xor12_z cx xor x ex c hc
  obtain ⟨cc1,ec1⟩ := qm31_scalar_polynomial c c1 _ cc cm20 (reconstructionPolynomial xor 10) x ec hc1
  rw [em20] at ec1
  exact qm31_add_polynomial ab c1 out cab cc1
    (reconstructionPolynomial z 10+reconstructionPolynomial succ 10*C (2^10))
    (reconstructionPolynomial xor 10*C (2^20)) x eab ec1 hout

#print axioms value_reconstruction_polynomial
end I3
