import SourceSparseRows
import SourceSparsePrefix

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- The sparse row generator with its prefix-evaluator premise discharged. -/
theorem sparse_rows_evaluation {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (point : Array K 10#usize) (n trailing : U32) (suffix : Usize)
    (hn : n.val ≤ 10) (hp : ∀ i, i < 10 → ValueCanonical point.val[i]!)
    (hOne : D aspis_core.field.QM31.ONE = 1) :
    ∃ out, aspis_statement.constraints_v4.sparse_eq_weight_rows point n trailing suffix = ok out ∧
      out.length = 2^n.val ∧ ∀ i, i < out.length →
        ∃ p : Usize, p.val = i ∧ out.val[i]!.1 = sparseNativeRow p trailing suffix ∧
          ValueCanonical out.val[i]!.2 ∧
          D out.val[i]!.2 = ∏ c ∈ Finset.range n.val,
            D (sparsePrefixFactor point p.val n.val c) := by
  classical
  let prefixValue : Usize → K := fun p =>
    Classical.choose (sparse_prefix_evaluation word64 D mulRef point p n hn hp hOne)
  have hval (p : Usize) :
      aspis_statement.constraints_v4.sparse_eq_prefix_weight point p n = ok (prefixValue p) ∧
      ValueCanonical (prefixValue p) ∧ D (prefixValue p) =
        ∏ c ∈ Finset.range n.val, D (sparsePrefixFactor point p.val n.val c) :=
    Classical.choose_spec (sparse_prefix_evaluation word64 D mulRef point p n hn hp hOne)
  let count := Usize.wrapping_shl 1#usize n
  have hpow : 2^n.val ≤ 1024 :=
    Nat.pow_le_pow_of_le (a := 2) (n := n.val) (m := 10) (by omega) hn
  have hc : count.val = 2^n.val := by
    dsimp only [count]
    unfold Usize.wrapping_shl
    rw [PVSourcePort.wrapping_shl_nat]
    have hb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits,word64]
    have h1 : (1#usize).val = 1 := by scalar_tac
    rw [hb,h1,Nat.mod_eq_of_lt (show n.val < 64 by omega),one_mul,
      Nat.mod_eq_of_lt (show 2^n.val < 2^64 by omega)]
  obtain ⟨out,he,hlen,hentries⟩ := sparse_weight_rows_loop word64 point n trailing suffix count
    (by omega) prefixValue (fun p _ => (hval p).1)
  refine ⟨out,?_,by omega,?_⟩
  · simpa only [aspis_statement.constraints_v4.sparse_eq_weight_rows,lift,bind_ok,
      alloc.vec.Vec.with_capacity] using he
  · intro i hi
    obtain ⟨p,hpidx,hentry⟩ := hentries i (by omega)
    refine ⟨p,hpidx,?_,?_,?_⟩
    · rw [hentry]
    · rw [hentry]
      exact (hval p).2.1
    · rw [hentry]
      exact (hval p).2.2

#print axioms sparse_rows_evaluation
end PVSim.SourceGuard
