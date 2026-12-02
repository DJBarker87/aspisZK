import I3PartialRangeSourceS7
import I3PartialRangeZeroS7Core
import I3ValueMapReadback

/-! Polynomial evaluation bridge for the literal partial31 source return.
No writer-bit property or map implementation law is assumed or discharged. -/
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PartialRangeSourceS7
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

theorem partial_arrayAt_readS7 {T : Type} [Inhabited T] {n : Usize}
    (a : Array T n) (i : Fin n.val) : arrayAt a i = a[i.val]! := by
  have hi : i.val < a.val.length := by rw [a.property]; exact i.isLt
  have he : a.val[i.val]? = some (a.val[i.val]'hi) := List.getElem?_eq_getElem hi
  simpa only [arrayAt,Array.getElem!_Nat_eq] using (List.getElem!_of_getElem? he).symm

theorem partial_bit_evaluationS7
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ j, j<16 → (z j).eval x=absQM31 o.z[j]!)
    (es : ∀ j, j<16 → (succ j).eval x=absQM31 o.succ_z[j]!)
    (ex : ∀ j, j<16 → (xor j).eval x=absQM31 o.xor12_z[j]!)
    (b : Nat) (hb : b<30) :
    (partialBitPolynomial z succ xor b).eval x = feeBit (semOpen o) b := by
  unfold partialBitPolynomial feeBit semOpen
  by_cases h10 : b<10
  · simp only [if_pos h10,dif_pos (show 3+b<16 by omega),partial_arrayAt_readS7]
    exact ez _ (by omega)
  · by_cases h24 : b<24
    · have hi : 2+b-10=b-8 := by omega
      simp only [if_neg h10,if_pos h24,hi,dif_pos (show b-8<16 by omega),partial_arrayAt_readS7]
      exact es _ (by omega)
    · have hi : 10+b-24=b-14 := by omega
      simp only [if_neg h10,if_neg h24,hi,dif_pos (show b-14<16 by omega),partial_arrayAt_readS7]
      exact ex _ (by omega)

theorem partial_sum_evaluationS7 (p q : Nat → QM31Exact)
    (h : ∀ i, i<30 → p i=q i) :
    (∑ i : Fin 30, (2^i.val : QM31Exact)*p i.val) =
      ∑ i ∈ Finset.range 30, q i*2^i := by
  calc
    _ = ∑ i : Fin 30, q i.val*2^i.val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i.val i.isLt,mul_comm]
    _ = _ := Fin.sum_univ_eq_sum_range (fun i : Nat => q i*2^i) 30

theorem partial_range_polynomialS7
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ q ∈ o.z.val, CanonQM31 q) (cs : ∀ q ∈ o.succ_z.val, CanonQM31 q)
    (cx : ∀ q ∈ o.xor12_z.val, CanonQM31 q)
    (z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ j, j<16 → (z j).eval x=absQM31 o.z[j]!)
    (es : ∀ j, j<16 → (succ j).eval x=absQM31 o.succ_z[j]!)
    (ex : ∀ j, j<16 → (xor j).eval x=absQM31 o.xor12_z[j]!)
    (out : Array aspis_core.field.QM31 31#usize)
    (success : aspis_statement.pool_v1.fee_conservation.partial_range o=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j<31 →
      (partialRangePolynomial z succ xor j).eval x=absQM31 out[j]! := by
  have czAt : ∀ j, CanonQM31 (arrayAt o.z j) := by
    intro j
    simp only [partial_arrayAt_readS7,Array.getElem!_Nat_eq]
    exact list_get_preserves CanonQM31 o.z.val cz j.val (by rw [o.z.property]; exact j.isLt)
  have csAt : ∀ j, CanonQM31 (arrayAt o.succ_z j) := by
    intro j
    simp only [partial_arrayAt_readS7,Array.getElem!_Nat_eq]
    exact list_get_preserves CanonQM31 o.succ_z.val cs j.val (by rw [o.succ_z.property]; exact j.isLt)
  have cxAt : ∀ j, CanonQM31 (arrayAt o.xor12_z j) := by
    intro j
    simp only [partial_arrayAt_readS7,Array.getElem!_Nat_eq]
    exact list_get_preserves CanonQM31 o.xor12_z.val cx j.val (by rw [o.xor12_z.property]; exact j.isLt)
  obtain ⟨actual,ha,ca,values⟩ := partial_range_refines o czAt csAt cxAt
  have he : actual=out := Result.ok_injective (ha.symm.trans success)
  subst actual
  simp only [feePartialRange] at values
  have vals := List.ofFn_injective values
  have bits := partial_bit_evaluationS7 o z succ xor x ez es ex
  have sumEq := partial_sum_evaluationS7
    (fun b => (partialBitPolynomial z succ xor b).eval x) (fun b => feeBit (semOpen o) b) bits
  refine ⟨array_all_from_read out CanonQM31 (fun j => by rw [← partial_arrayAt_readS7]; exact ca j),?_⟩
  intro j hj
  rw [← partial_arrayAt_readS7 out ⟨j,hj⟩,congrFun vals ⟨j,hj⟩]
  by_cases h30 : j<30
  · rw [if_pos h30,partialRangePolynomial,if_pos h30,Polynomial.eval_sub,Polynomial.eval_pow,bits j h30]
  · have jeq : j=30 := by omega
    have e2 : (z 2).eval x = (semOpen o).z 2 := by
      have two : (2 : Fin 16).val=2 := by decide
      simpa only [semOpen,partial_arrayAt_readS7,two] using ez 2 (by decide)
    rw [if_neg h30,partialRangePolynomial,if_neg h30,if_pos jeq,
      Polynomial.eval_sub,partial_reconstruction_evalS7,e2,sumEq]

#print axioms partial_arrayAt_readS7
#print axioms partial_bit_evaluationS7
#print axioms partial_sum_evaluationS7
#print axioms partial_range_polynomialS7
end I3
