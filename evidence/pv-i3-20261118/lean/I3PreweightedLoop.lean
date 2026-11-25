import I3PreweightedStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem preweighted_loop_polynomial (platform : I1.PlatformWord64) {N : Usize}
    (values : Array aspis_core.field.QM31 N) (start first last : Usize) (hf : first.val ≤ last.val) (hl : last.val < 24)
    (hsize : start.val+N.val ≤ 96) (before out : Array aspis_core.field.QM31 24#usize)
    (cv : ∀ q ∈ values.val, CanonQM31 q) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (p old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < N.val → (p j).eval x=absQM31 values[j]!)
    (eo : ∀ j, j < 24 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop
      {start:=first,«end»:=last,exhausted:=false} before start values=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (preweightedPrefixPolynomial old p start.val N.val first.val (last.val+1) j).eval x=absQM31 out[j]! := by
  apply I1.loop_return_invariant
    (fun state => aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body start values state.1 state.2)
    (fun state => state.1.end=last ∧ state.1.start.val ≤ last.val ∧
      first.val ≤ inclusivePosition state.1 ∧ inclusivePosition state.1 ≤ last.val+1 ∧
      (state.1.exhausted=true → state.1.start=state.1.end) ∧ (∀ q ∈ state.2.val, CanonQM31 q) ∧
      ∀ j, j < 24 → (preweightedPrefixPolynomial old p start.val N.val first.val (inclusivePosition state.1) j).eval x=absQM31 state.2[j]!)
    (fun result => (∀ q ∈ result.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (preweightedPrefixPolynomial old p start.val N.val first.val (last.val+1) j).eval x=absQM31 result[j]!)
    ?_ ({start:=first,«end»:=last,exhausted:=false},before) (by
      refine ⟨rfl,hf,by simp [inclusivePosition],by simp [inclusivePosition]; omega,by simp,cb,?_⟩
      intro j hj
      have hnot : ¬(first.val ≤ j ∧ j < first.val) := by omega
      simpa only [inclusivePosition,if_false,Bool.false_eq_true,Nat.add_zero,preweightedPrefixPolynomial,if_neg hnot] using eo j hj) out success
  rintro ⟨it,current⟩ ⟨he,hs,hlo,hhi,hdone,cc,ec⟩ flow hh
  dsimp only at he hs hlo hhi hdone cc ec
  have hh0 := hh
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body at hh
  obtain ⟨next,hn,hh⟩ := I1.bind_returns _ _ _ hh
  rcases next with ⟨o,it1⟩
  cases o with
  | none =>
    have hd := inclusive_next_none it it1 (by simpa only [he] using hs) (by rw [he]; omega) hdone hn
    cases Result.ok_injective hh
    refine ⟨cc,?_⟩
    simpa only [hd,he] using ec
  | some group =>
    obtain ⟨eg,active,ee,hs1,eprogress,finished⟩ := inclusive_next_some it it1 group
      (by simpa only [he] using hs) (by rw [he]; omega) hn
    have epos : inclusivePosition it=group.val := by rw [inclusivePosition_active it active,eg]
    have hg : group.val < 24 := by rw [eg]; omega
    obtain ⟨out1,eflow⟩ := preweighted_body_cont values start group current it it1 flow hn hh0
    subst flow
    obtain ⟨co,er⟩ := preweighted_step_polynomial platform values start group hg hsize current out1 cv cc p
      (preweightedPrefixPolynomial old p start.val N.val first.val (inclusivePosition it)) x ep ec it it1 hn hh0
    have progress : inclusivePosition it1=group.val+1 := by rw [eg]; exact eprogress
    refine ⟨ee.trans he,by simpa only [he] using hs1,by rw [progress]; rw [epos] at hlo; omega,
      by rw [progress,eg]; omega,finished,co,?_⟩
    intro j hj
    have erj := er j hj
    rw [epos,preweightedPrefixPolynomial_step old p start.val N.val first.val group.val j (by rw [←epos]; exact hlo)] at erj
    simpa only [progress] using erj

#print axioms preweighted_loop_polynomial
end I3
