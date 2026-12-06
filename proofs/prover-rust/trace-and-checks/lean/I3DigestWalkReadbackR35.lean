import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3DigestAppendReadback
import I3DigestAppendReadbackR35
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem digest_walk_polynomial_r35 (platform : I1.PlatformWord64) (mapRow : MapRows35)
    (source : DigestSource) (opened : SixteenQ)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (cf : ∀ a ∈ source.frontier.val, ∀ q ∈ a.val, CanonM31 q)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ opened.val, CanonQM31 q)
    (high low z old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (ez : ∀ i, i < 16 → (z i).eval x=absQM31 opened[i]!)
    (before out : Array aspis_core.field.QM31 8#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ i, i < 8 → (old i).eval x=absQM31 before[i]!) (sourceOut : DigestSource)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
      {start:=0#usize,«end»:=20#usize} opened selectors before source 0#u32=ok (out,sourceOut)) :
    sourceOut=source ∧ (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ i, i < 8 →
      (digestWalkPolynomial source high low z old 20 i).eval x=absQM31 out[i]! := by
  apply I1.loop_return_invariant
    (fun state => aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop.body
      opened selectors source state.1 state.2.1 state.2.2)
    (fun state => state.1.end.val=20 ∧ state.1.start.val ≤ 20 ∧ state.2.2=digestShiftWord state.1.start.val ∧
      (∀ q ∈ state.2.1.val, CanonQM31 q) ∧ ∀ i, i < 8 →
        (digestWalkPolynomial source high low z old state.1.start.val i).eval x=absQM31 state.2.1[i]!)
    (fun result => result.2=source ∧ (∀ q ∈ result.1.val, CanonQM31 q) ∧ ∀ i, i < 8 →
      (digestWalkPolynomial source high low z old 20 i).eval x=absQM31 result.1[i]!)
    ?_ ({start:=0#usize,«end»:=20#usize},before,0#u32)
    ⟨rfl,by change 0 ≤ 20; decide,rfl,cb,eb⟩ (out,sourceOut) success
  rintro ⟨it,current,shift⟩ ⟨he,hi,esh,cc,ec⟩ flow hh
  dsimp only at he hi esh cc ec
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop.body at hh
  obtain ⟨⟨o,it1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    have hd := small_next_none 20 (by decide) it it1 he hi hn
    cases Result.ok_injective hh
    exact ⟨rfl,cc,by simpa only [hd] using ec⟩
  | some k =>
    obtain ⟨ek,ek1,ee,hlt⟩ := small_next_some 20 (by decide) it it1 k he hi hn
    simp only [lift,bind_ok] at hh
    obtain ⟨out1,hout,hh⟩ := I1.bind_returns _ _ _ hh
    have ekw : k=digestLevelWord it.start.val := by
      apply UScalar.eq_of_val_eq
      rw [ek,digest_level_word platform _ hi]
    have hs : nativeDigestAppend source opened selectors (digestLevelWord it.start.val)
        (digestShiftWord it.start.val) current=ok out1 := by
      simpa only [nativeDigestAppend,ekw,esh,bind_tc_eq] using hout
    obtain ⟨co,eo⟩ := digest_append_polynomial_r35 platform mapRow source opened selectors cf ch cl cz high low z
      (digestWalkPolynomial source high low z old it.start.val) x eh el ez current out1 cc ec it.start.val hs
    cases Result.ok_injective hh
    refine ⟨by rw [ee]; exact he,by rw [ek1]; omega,?_,co,?_⟩
    · rw [ek1,esh,digestShiftWord]
    · simpa only [ek1,digestWalkPolynomial] using eo

#print axioms digest_walk_polynomial_r35
end I3
