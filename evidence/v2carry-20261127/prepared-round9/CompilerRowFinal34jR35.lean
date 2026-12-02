import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import CompilerRowEntry34i
import CompilerRowNoFire34g
import CompilerRowHelperSum34
import CompilerRowNoFire34d
import CompilerRowNoFire34eR35
import CompilerRowNoFire34gR35
import CompilerRowFinal34j
import I3FeeBundlesS7
import CompilerRowPartialAgree23S7
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-- The two check-site facts of `sumcheck_nofire34_r35` at a loop state `x`. -/
def NoFireAt34_r35 {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (x : LoopState34 H T1 T2) : Prop :=
    (x.2.2.2.2.2.val < 10 → ∀ (values : Array aspis_core.field.QM31 28#usize) (pointOut : Array aspis_core.field.QM31 10#usize)
      (oracleOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
      (poly : Array aspis_core.field.QM31 28#usize) (q : aspis_core.field.QM31),
      host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.2.2.2.1 x.2.2.2.2.2 (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,oracleOut) →
      host_sumcheck.interpolate values=ok poly →
      aspis_core.state_only_sumcheck.state_only_boundary_sum poly=ok q →
      q=x.2.2.2.2.1 ∧
        core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q x.2.2.2.2.1=ok false ∧
        host_sumcheck.prove_round digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 (columns,self,c,eta,coefficients)=
          nativeProveRoundTail digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.1 x.2.1 pointOut x.2.2.2.2.2 oracleOut poly) ∧
    (¬ x.2.2.2.2.2.val < 10 → ∀ (out : aspis_core.field.QM31) (oracleOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2),
      host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
        (columns,self,c,eta,coefficients) x.2.2.2.1=ok (.Ok out,oracleOut) →
      host_sumcheck.prove_sumcheck_loop.body digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.1 x.2.1 (columns,self,c,eta,coefficients) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2=
        ok (.done (.Ok (x.2.2.2.1,x.2.2.2.2.1),x.1,x.2.1)))


/-- THE COMPILED COROLLARY.  From the antecedents {the client entry's `prove_masked_with_attempt` returned `Ok`
(`hran`), the spend input (`hspend`, which `CompileReturn32` gives), the adopted rows, `PlatformWord64`} (the named
allocation exclusion is not a hypothesis), the SAME execution yields: the build-side facts of the `prove_sumcheck` call
(the coefficients `dc`, the initial-claim equations, the call returning `Ok`), the terminal cube sum zero (item (b)),
and, CONDITIONALLY on the per-execution canonical data of that execution's own objects (`ColumnShape` of the built
columns, canonical `dc`, canonical public digest data, asset id and withdrawal amount) and on the two generic rows of the
empty-root chain, (i) the check sites `Err Boundary round` (0..9) and `Err Terminal` do not fire at any state reachable
by the loop from the emitted initial claim, and (ii) the final point is canonical and the final running sum is the last
round polynomial at the last challenge.  The residual canonical data are NOT derived here. -/
theorem entry_sumcheck_corollary34_r35 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) (contents : StdVecReserveContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trailing : StdU16TrailingZerosAdopted16Nov) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (mapRowG : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (hran : AttemptRan28 dg chk st pub compiled variant hash)
    (hspend : SpendInputPair28 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp) :
    ∃ (built : host_semantic.BuiltSemantics H) (h1p d : Array aspis_core.field.QM31 1024#usize)
      (dc : Array aspis_core.field.QM31 1024#usize) (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
      (tr : r1_wire.SemanticTranscript H) (out : alloc.vec.Vec U8),
      host_semantic.rows_mask_sum built.columns = ok total ∧
      transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant d = ok dc ∧
      host_semantic.side_fold dc 0#usize = ok q0 ∧ aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1 ∧
      aspis_core.field.QM31.add total q1 = ok s1 ∧ host_semantic.side_fold dc 1#usize = ok q2 ∧
      aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3 ∧ aspis_core.field.QM31.add s1 q3 = ok s2 ∧
      (∀ base : Nat → QM31Exact,
        (∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 0) +
        ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 1 = 0) ∧
      (ColumnShape built.columns → (∀ q ∈ dc.val, CanonQM31 q) → DigestPublicCanonicalS7 sp → CanonM31 sp.asset_id →
        CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) →
        (∀ x, Relation.ReflTransGen (Step34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg))
          (tr, out, (built.columns, pub, built.challenges, built.challenges.eta, dc),
            Array.repeat 10#usize aspis_core.field.QM31.ZERO, s2, 0#u32) x →
          NoFireAt34_r35 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns pub built.challenges built.challenges.eta dc x) ∧
        ∃ (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
          (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8),
          host_sumcheck.prove_sumcheck dg
            (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error dg
              (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg))
            tr out s2 (built.columns, pub, built.challenges, built.challenges.eta, dc) = ok (.Ok (pF, rF), tF, oF) ∧
          (∀ q ∈ pF.val, CanonQM31 q) ∧ CanonQM31 rF ∧
          ∃ base : Nat → QM31Exact,
            (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pF[9]!) = absQM31 pF[i]!) ∧
            absQM31 rF = (roundOracleTerm(sp, built.columns, built.challenges, built.challenges.eta, dc, base, 9#u32)).eval
              (absQM31 pF[9]!)) := by
  obtain ⟨built, h1p, d, hag23, hagC, hcz, hlane, hcp, hlam, hchi, hex⟩ :=
    execution_facts34 platform takeRow contents sortRow dedupRow trailing asSlice std mapRow optU32 andT andW anyR pairEq dg chk st pub compiled
      variant hash hran hspend sp hsp
  obtain ⟨cth, cmu, ceta, czc, dc, total, q0, q1, q2, q3, s1, s2, tr, out, pF, rF, tF, oF, hdc, hms, hq0, hq1, hs1, hq2, hq3, hs2, hcall⟩ := hex
  have hterm : ∀ base : Nat → QM31Exact,
      (∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 0) +
        ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 1 = 0 := fun base =>
    terminal_cube_sum_zero_of_rows31 platform sp built.challenges built.columns base hlane
      (fun r hr coord x hp => terminal_row_eval31 platform trailing sp built.challenges built.columns coord x r hr hp
        (hcz r hr coord x hp))
  refine ⟨built, h1p, d, dc, total, q0, q1, q2, q3, s1, s2, tr, out, hms, hdc, hq0, hq1, hs1, hq2, hq3, hs2, hterm, ?_⟩
  intro hcols cd cpub ca cw
  refine ⟨?_, ?_⟩
  · intro x hx
    exact sumcheck_nofire34_r35 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns pub built.challenges built.challenges.eta dc platform
      mapRowG cloneRow sp cpub hsp hcols hlam hchi cth cmu czc ceta cd ca cw tr out total q0 q1 q2 q3 s1 s2 hms hq0 hq1 hs1 hq2
      hq3 hs2 (hterm _) x hx
  · refine ⟨pF, rF, tF, oF, hcall, ?_⟩
    exact prove_sumcheck_corollary34_r35 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns pub built.challenges built.challenges.eta dc platform
      mapRowG cloneRow sp cpub hsp hcols hlam hchi cth cmu czc ceta cd ca cw tr out total q0 q1 q2 q3 s1 s2 hms hq0 hq1 hs1 hq2
      hq3 hs2 (hterm _) pF rF tF oF hcall

#print axioms entry_sumcheck_corollary34_r35
end I3
