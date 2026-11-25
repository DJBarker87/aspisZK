import SourceSparseRowMath

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Sparse generation to the full physical-row functional, including every omitted zero. -/
theorem sparse_eq_weights_dense_inner_product {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (point : Array K 10#usize) (column : Nat → Q)
    (hp : ∀ i, i < 10 → ValueCanonical point.val[i]!)
    (hZero : D aspis_core.field.QM31.ZERO = 0)
    (hOne : D aspis_core.field.QM31.ONE = 1) :
    ∃ out, aspis_statement.constraints_v4.sparse_eq_weights point = ok out ∧
      out.length ≤ 1024 ∧
      (∀ i, i < out.length → out.val[i]!.1.val < 1024 ∧ ValueCanonical out.val[i]!.2) ∧
      (∑ i ∈ Finset.range out.length, D out.val[i]!.2 * column out.val[i]!.1.val) =
        ∑ r ∈ Finset.range 1024, column r * binaryEvaluationWeight 10 (nativeBinaryFactor D point) r := by
  obtain ⟨n,trailing,suffix,out,hgen,hsum,ht,htail,hsval,hlen,hentries⟩ :=
    sparse_eq_weights_generated word64 D mulRef point hp hOne
  have hn : n.val ≤ 10 := by omega
  have hpow : 2^n.val ≤ 1024 := Nat.pow_le_pow_of_le (a := 2) (n := n.val) (m := 10) (by omega) hn
  let idx := UScalar.cast .Usize n
  have hidx : idx.val = n.val := by
    dsimp only [idx]
    rw [PVSourcePort.cast_nat]
    have hb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits,word64]
    rw [hb,Nat.mod_eq_of_lt (by omega)]
  have hsuffix : suffix.val < 2^trailing.val := by
    rw [hsval]
    exact suffix_nat_bound _ _
  have hf : ∀ i, i < trailing.val → ∀ b, b < 2 →
      nativeBinaryFactor D point (n.val+i) b =
        if b = suffix.val/2^(trailing.val-1-i)%2 then 1 else 0 := by
    intro i hi b hb
    rw [hsval]
    exact native_suffix_factor word64 D point n.val trailing.val hsum htail idx hidx hZero hOne i hi b hb
  have hcontract := binary_sparse_contraction (nativeBinaryFactor D point) column
    n.val trailing.val suffix.val hsuffix hf
  refine ⟨out,hgen,by omega,?_,?_⟩
  · intro i hi
    obtain ⟨p,hpi,hrow,hcan,_⟩ := hentries i hi
    refine ⟨?_,hcan⟩
    rw [hrow,sparse_native_row_value word64 n.val trailing p suffix hsum (by omega) hsuffix]
    exact packed_sparse_row_bound n.val trailing.val p.val suffix.val hsum (by omega) hsuffix
  · calc
      (∑ i ∈ Finset.range out.length, D out.val[i]!.2 * column out.val[i]!.1.val) =
          ∑ p ∈ Finset.range (2^n.val), column (2^trailing.val*p+suffix.val) *
            binaryEvaluationWeight n.val (nativeBinaryFactor D point) p := by
        rw [hlen]
        apply Finset.sum_congr rfl
        intro i hi
        have hib : i < 2^n.val := Finset.mem_range.mp hi
        obtain ⟨p,hpi,hrow,hcan,hvalue⟩ := hentries i (by rw [hlen]; exact Finset.mem_range.mp hi)
        rw [hvalue,hrow,sparse_native_row_value word64 n.val trailing p suffix hsum (by omega) hsuffix,hpi]
        rw [mul_comm]
        rfl
      _ = _ := by simpa only [hsum,show 2^10 = 1024 by decide] using hcontract.symm

#print axioms sparse_eq_weights_dense_inner_product
end PVSim.SourceGuard
