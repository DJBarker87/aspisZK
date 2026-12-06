import I3BoundedRange
import I3PolynomialOperations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

def highRangePolynomial (high : Nat → Polynomial QM31Exact) (lo count : Nat) : Polynomial QM31Exact :=
  ∑ k ∈ Finset.range count, high (lo+k)

theorem highRangePolynomial_succ (high : Nat → Polynomial QM31Exact) (lo n : Nat) :
    highRangePolynomial high lo (n+1)=highRangePolynomial high lo n+high (lo+n) := Finset.sum_range_succ _ _

theorem highRangePolynomial_degree (high : Nat → Polynomial QM31Exact) (lo n d : Nat)
    (hh : ∀ j, (high j).natDegree ≤ d) : (highRangePolynomial high lo n).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact hh _

theorem sum_high_range_polynomial (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (iter : core.ops.range.Range Usize) (initial : aspis_core.field.QM31)
    (out : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors × aspis_core.field.QM31)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (ci : CanonQM31 initial)
    (hs : iter.start.val ≤ iter.end.val) (he : iter.end.val ≤ 64)
    (high : Nat → Polynomial QM31Exact) (pinit : Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, j < 64 → (high j).eval x=absQM31 selectors.high[j]!)
    (ei : pinit.eval x=absQM31 initial)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0 iter selectors initial=ok out) :
    out.1=selectors ∧ CanonQM31 out.2 ∧ absQM31 out.2=
      (pinit+highRangePolynomial high iter.start.val (iter.end.val-iter.start.val)).eval x := by
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body selectors s.1 s.2)
    (fun s => s.1.end=iter.end ∧ iter.start.val ≤ s.1.start.val ∧ s.1.start.val ≤ iter.end.val ∧ CanonQM31 s.2 ∧
      absQM31 s.2=(pinit+highRangePolynomial high iter.start.val (s.1.start.val-iter.start.val)).eval x)
    (fun out => out.1=selectors ∧ CanonQM31 out.2 ∧ absQM31 out.2=
      (pinit+highRangePolynomial high iter.start.val (iter.end.val-iter.start.val)).eval x)
    ?_ (iter,initial) (by refine ⟨rfl,le_rfl,hs,ci,?_⟩; simpa [highRangePolynomial] using ei.symm) out success
  rintro ⟨it,sum⟩ ⟨ee,hlo,hhi,cs,es⟩ flow hh
  dsimp only at ee hlo hhi cs es
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body at hh
  obtain ⟨next,hn,hh⟩ := I1.bind_returns _ _ _ hh
  rcases next with ⟨o,it1⟩
  cases o with
  | none =>
    have hd := bounded_next_none iter.end.val (by omega) it it1 (congrArg UScalar.val ee) hhi hn
    cases Result.ok_injective hh
    exact ⟨rfl,cs,by simpa only [hd] using es⟩
  | some k =>
    obtain ⟨ek,ek1,ee1,hlt⟩ := bounded_next_some iter.end.val (by omega) it it1 k (congrArg UScalar.val ee) hhi hn
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨sum1,hadd,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have cq := I1.array_index_preserves CanonQM31 selectors.high ch k q hq
    have eq := (congrArg absQM31 (I2.index_read selectors.high k q hq)).trans (eh k.val (by rw [ek]; omega)).symm
    obtain ⟨cs1,es1⟩ := qm31_add_polynomial sum q sum1 cs cq
      (pinit+highRangePolynomial high iter.start.val (it.start.val-iter.start.val)) (high k.val) x es eq hadd
    refine ⟨ee1.trans ee,by rw [ek1]; omega,by rw [ek1]; omega,cs1,?_⟩
    rw [es1,ek1,show it.start.val+1-iter.start.val=(it.start.val-iter.start.val)+1 by omega,highRangePolynomial_succ,
      show iter.start.val+(it.start.val-iter.start.val)=it.start.val by omega,ek,add_assoc]

#print axioms highRangePolynomial_degree
#print axioms sum_high_range_polynomial
end I3
