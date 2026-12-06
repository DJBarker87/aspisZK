import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3SemanticPackedModel
import I3PublicDigestReadback
import I3MapValueSpecialization
import I3PublicDigestReadbackR35
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Full semantic wrapper; the public-digest readback is discharged on the same inputs. -/
theorem semantic_packed_polynomial_r35 (platform : I1.PlatformWord64) (cloneRow : StdRangeCloneUsize19)
    (mapRow : MapRows35)
    (mapPartial : StdArrayMapPartialScaleS7)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (feeCanon : CanonM31 sp.fee_amount)
    (cpub : DigestPublicCanonical sp)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (out : Array aspis_core.field.QM31 24#usize)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cx : ∀ q ∈ openings.xor12_z.val, CanonQM31 q)
    (high low z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, (low j).eval x=absQM31 selectors.low[j]!)
    (ez : ∀ j, j < 16 → (z j).eval x=absQM31 openings.z[j]!)
    (es : ∀ j, j < 16 → (succ j).eval x=absQM31 openings.succ_z[j]!)
    (ex : ∀ j, j < 16 → (xor j).eval x=absQM31 openings.xor12_z[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed sp openings selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (semanticPackedPolynomial sp high low z succ xor (publicDigestPolynomial sp high low z) j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed at success
  simp only [lift,bind_ok] at success
  obtain ⟨packed1,hpacked1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packed2,hpacked2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packed3,hpacked3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packed4,hpacked4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packed5,hpacked5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨asset_difference,hasset_difference,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨input_asset,hinput_asset,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,hq3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨output_scalar,houtput_scalar,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,hq4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨private_transfer_term,hprivate_transfer_term,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,hq5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q6,hq6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q7,hq7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q8,hq8,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨withdrawal_term,hwithdrawal_term,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨scalars,hscalars,success⟩ := I1.bind_returns _ _ _ success
  have hp : nativeSemanticFourPrefix sp openings selectors=ok packed4 := by
    simp only [nativeSemanticFourPrefix,hpacked1,bind_tc_eq,bind_ok,hpacked2,hpacked3,hpacked4]
  obtain ⟨cp,ep⟩ := semantic_four_prefix_polynomial platform cloneRow (mapRow.valueSelectors) mapPartial sp feeCanon openings selectors packed4 ch cl cz cs cx
    high low z succ xor x eh el ez es ex hp
  obtain ⟨cd,ed⟩ := public_digest_polynomial_r35 platform mapRow sp cpub openings selectors ch cl cz high low z x eh el ez a ha
  obtain ⟨c5,e5⟩ := add_preweighted_polynomial platform packed4 packed5 84#usize a (by decide) (by decide)
    cd cp (publicDigestPolynomial sp high low z) (semanticFourPrefixPolynomial (C (baseToQ (absM31 sp.fee_amount))) sp.variant high low z succ xor) x ed ep hpacked5
  obtain ⟨cscalar,escalar⟩ := semantic_scalar_calls_polynomial sp openings selectors ca cw ch cl cz high low z x eh el ez
    q q1 asset_difference q2 input_asset q3 output_scalar q4 private_transfer_term q5 q6 q7 q8 withdrawal_term scalars
    hq hq1 hasset_difference hq2 hinput_asset hq3 houtput_scalar hq4 hprivate_transfer_term hq5 hq6 hq7 hq8 hwithdrawal_term hscalars
  exact add_preweighted_polynomial platform packed5 out 92#usize scalars (by decide) (by decide) cscalar c5
    (semanticScalarPolynomial sp high low z) (preweightedPolynomial (semanticFourPrefixPolynomial (C (baseToQ (absM31 sp.fee_amount))) sp.variant high low z succ xor) (publicDigestPolynomial sp high low z) 84 8)
    x escalar e5 success

#print axioms semantic_packed_polynomial_r35
end I3
