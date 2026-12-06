import CompilerRowEntry34i
import CompilerRowNoFire34g
import CompilerRowHelperSum34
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

/-- EXECUTION FACTS from one successful `prove_masked_with_attempt` (via `AttemptRan28`) on a spend input.  The same
`built` carries: the column agreements `hag23` `hagC` (named as in the wrapper theorems), vanishing of the whole
composition (copy, semantic packed with digest lanes, projected Poseidon) at every Boolean row, and, given canonical
mask padding of that execution, the lane-26 sums.  The padding canonicity is the one retained antecedent. -/
theorem execution_facts34 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) (contents : StdVecReserveContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trailing : StdU16TrailingZerosAdopted16Nov) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (hran : AttemptRan28 dg chk st pub compiled variant hash)
    (hspend : SpendInputPair28 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp) :
    ∃ (built : host_semantic.BuiltSemantics H) (h1p d : Array aspis_core.field.QM31 1024#usize),
      ColumnsAgree23 built.columns compiled ∧ ColumnsAgreeCopy27 built.columns compiled ∧
      CompZero31 sp built.challenges built.columns ∧ LaneSums31 built.columns ∧
      (∀ r, r < 1024 → CanonQM31 h1p.val[r]!) ∧ CanonQM31 built.challenges.lambda ∧ CanonQM31 built.challenges.chi ∧
      BuildExtra34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) pub variant d built := by
  obtain ⟨a, ns1, ck1, pa, ns2, ck2, ctx, b, hrun⟩ := hran
  have hbind := spendbound_callerbound28 pub compiled hspend
  obtain ⟨noised_c1, noised, material, applied, c1, d, g, h1p, pv, built, hv, s4, s6, h1, hcl, hap, hfrom, hlen, hlam,
    hchi, hpv, hhelp, hs4, hap2, hh1, hsem, hpad, hextra⟩ :=
    entry_wire34 platform takeRow asSlice dg chk st pub compiled variant hash ctx b a ns1 ck1 ns2 ck2 pa hrun
  have hst := callerbound_storage27 pub compiled hbind
  have hframe := mask_frame_copy27 platform compiled noised_c1 noised material applied hcl hap
  have hl : ∀ i, i < 26 → (c1[i]!).val.length ≤ 1024 := fun i hi => le_of_eq (hlen i hi)
  have hagC := columns_agree_copy27 platform compiled hst dg
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) noised applied.mask_only_c1 c1 h1 g d
    built.columns hfrom hl hsem hframe
  have hag23 := columns_agree24 platform compiled hst dg
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) noised_c1 noised material applied
    applied.mask_only_c1 c1 h1 g d built.columns hfrom hl hsem hcl hap
  have hagP := columns_agree_partial platform compiled hst dg
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) noised
    applied.mask_only_c1 c1 h1 g d built.columns hfrom hl hsem
    (mask_frame24 platform compiled noised_c1 noised material applied hcl hap)
    (mask_frame_partial platform anyR pairEq compiled noised_c1 noised material applied hcl hap)
  have hlift := columns_lift25 platform dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)
    noised applied.mask_only_c1 c1 h1 g d built.columns hfrom hl hsem hframe.1
  have hcan : I1.CanonicalCompilation compiled := by
    rcases hbind with ⟨p,w,ctx,s,t,he,_⟩ | ⟨p,w,ctx,s,t,he,_⟩
    · exact (I1.i1_target platform).1 p w ctx s compiled he
    · exact (I1.i1_target platform).2 p w ctx s compiled he
  have hvar := callerbound_variant27 pub compiled hbind sp hsp
  have hsptr := sp_transition31 pub compiled hspend sp hsp
  have hpvtr := transition_eq31 pub compiled hspend pv hpv
  have hrows : I2.PoseidonRows25 compiled := by
    rcases hbind with ⟨p,w,ctx,s,t,he,_⟩ | ⟨p,w,ctx,s,t,he,_⟩
    · exact I2.poseidon_rows_transfer25 platform p w ctx s compiled he
    · exact I2.poseidon_rows_withdrawal25 platform p w ctx s compiled he
  have hvals : ∀ rows : alloc.vec.Vec CLRow,
      pool_v1_pair_forest_copy_rows_v1 compiled.trace pv.live_snapshot.next_pair_index built.challenges.lambda
        = ok (.Ok rows) → ∀ r ∈ rows.val, RowValuesCanon r := by
    intro rows h
    obtain ⟨R',_,_,hv',_⟩ := copy_rows_vals25 platform 0 compiled.trace pv.live_snapshot.next_pair_index
      built.challenges.lambda hcan.1 hcan.2.1 hlam rows h
    exact hv'
  refine ⟨built, h1p, d, hag23, hagC, ?_, ?_, hpad, hlam, hchi, hextra⟩
  · intro r hr coord x hp
    unfold completeCompositionPolynomial assembledCompositionPolynomial
    apply comp_zero31
    · have key := copy_summand_zero_all26 platform contents sortRow dedupRow trailing compiled
        pv.live_snapshot.next_pair_index built.challenges.lambda built.challenges.chi hcan.1 hcan.2.1 hlam hchi hv hhelp
        (copyVariantModel sp.variant) hvar built.columns hagC s4 (Array.to_slice h1p) s6 hs4 hap2 c1 h1 g d hh1 hsem
        coord (selectedOpeningPolynomial (actualSelectedPolynomial built.columns (fun i : Fin 10 => coord i.val)) 0)
        (actualSelectedPolynomial built.columns (fun i : Fin 10 => coord i.val) 26) x r hr hp
        (fun i hi => hz_lane27 _ _ i hi) (hph_lane27 _ _)
      rw [hsptr, ← hpvtr]
      exact key
    · intro j _
      exact sem_zero31 std mapRow optU32 andT andW platform pub compiled hspend sp hsp built.columns hag23 hagC coord _ _ _ x r hr hp
        (fun i hi => selected_opening_claim26 _ _ 0 (by omega) i hi)
        (fun i hi => selected_opening_claim26 _ _ 1 (by omega) i hi)
        (fun i hi => selected_opening_claim26 _ _ 2 (by omega) i hi) hagP j
    · intro g' hg'
      exact composition_poseidon_summand_zero26 compiled hrows built.columns (columns_agree_poseidon_of_copy27 _ _ hagC)
        hlift coord x r hr hp g' hg'
  · have hcp := hpad
    obtain ⟨rows, R, hrows', hR, hRlen, hlen', hall⟩ :=
      copy_helper_v1_rows platform compiled.trace pv.live_snapshot.next_pair_index built.challenges.lambda
        built.challenges.chi hchi hv hhelp hvals
    have hpaired : RegistryPaired compiled := by
      have hI2 := I2.i2_target_on_registry_success12 std contents mapRow R hR platform
      rcases hbind with ⟨p,w,ctx,s,t,he,_⟩ | ⟨p,w,ctx,s,t,he,_⟩
      · exact hI2.1 p w ctx s compiled he
      · exact hI2.2 p w ctx s compiled he
    have hsum := helper_sum_zero25_of_paired platform compiled hcan hpaired built.challenges.lambda
      built.challenges.chi hlam hchi hv (by rw [← hpvtr]; exact hhelp)
    exact lane_sums31 platform contents sortRow dedupRow compiled.trace pv.live_snapshot.next_pair_index
      built.challenges.lambda built.challenges.chi hchi hv hhelp hvals hsum.2 s4 (Array.to_slice h1p) s6 hs4 hap2 (fun r hr => by first | exact hcp r hr | simpa [Array.to_slice] using hcp r hr)
      c1 h1 g d hh1 built.columns hsem


/-- The two check-site facts of `sumcheck_nofire34` at a loop state `x`. -/
def NoFireAt34 {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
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
theorem entry_sumcheck_corollary34 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) (contents : StdVecReserveContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trailing : StdU16TrailingZerosAdopted16Nov) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (mapRowG : StdArrayMapPointwise19) (cloneRow : StdRangeCloneUsize19)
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
          NoFireAt34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns pub built.challenges built.challenges.eta dc x) ∧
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
    exact sumcheck_nofire34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns pub built.challenges built.challenges.eta dc platform
      mapRowG cloneRow sp cpub hsp hcols hlam hchi cth cmu czc ceta cd ca cw tr out total q0 q1 q2 q3 s1 s2 hms hq0 hq1 hs1 hq2
      hq3 hs2 (hterm _) x hx
  · refine ⟨pF, rF, tF, oF, hcall, ?_⟩
    exact prove_sumcheck_corollary34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns pub built.challenges built.challenges.eta dc platform
      mapRowG cloneRow sp cpub hsp hcols hlam hchi cth cmu czc ceta cd ca cw tr out total q0 q1 q2 q3 s1 s2 hms hq0 hq1 hs1 hq2
      hq3 hs2 (hterm _) pF rF tF oF hcall

#print axioms execution_facts34
#print axioms entry_sumcheck_corollary34
end I3
