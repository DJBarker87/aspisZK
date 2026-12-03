import Sites38j
import CorollaryFinal36
import ColumnShape36j
import PublicFields36e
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


/-- REACHED FORM: the execution facts of `execution_facts36` from the build prefix (the run reached and returned `Ok` from
`build_with_material`), not from the final `Ok` return of the attempt. -/
theorem execution_facts38 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) (contents : StdVecReserveContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trailing : StdU16TrailingZerosAdopted16Nov) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (hspend : SpendInputPair28 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (d g h1p : Array aspis_core.field.QM31 1024#usize) (built : host_semantic.BuiltSemantics H) (commitments be' : prover.Backend H)
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone compiled.semantic_c1 = ok noised_c1)
    (hap : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised))
    (hpad : ∀ r, r < 1024 → CanonQM31 h1p.val[r]!)
    (hbm : host_semantic.build_with_material dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) pub compiled
      noised applied.mask_only_c1 d g h1p commitments hash variant = ok (core.result.Result.Ok built, be')) :
    ColumnsAgree23 built.columns compiled ∧ ColumnsAgreeCopy27 built.columns compiled ∧
      CompZero31 sp built.challenges built.columns ∧ LaneSums31 built.columns ∧
      (∀ r, r < 1024 → CanonQM31 h1p.val[r]!) ∧ CanonQM31 built.challenges.lambda ∧ CanonQM31 built.challenges.chi ∧
      BuildExtra34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) pub variant d built ∧
      ColumnShape built.columns ∧ (∀ q ∈ d.val, CanonQM31 q) := by
  have hbind := spendbound_callerbound28 pub compiled hspend
  obtain ⟨c1, pv, hv, s4, s6, h1, hfrom, hlen, hlam, hchi, hpv, hhelp, hs4, hap2, hh1, hsem, hextra⟩ :=
    material_wire34 platform asSlice dg _ pub compiled noised applied.mask_only_c1 d g h1p _ hash variant built be' hbm
  obtain ⟨c1n, hfromn, hnc⟩ := material_nc36 dg _ pub compiled noised applied.mask_only_c1 d g h1p _ hash variant built be' hbm
  have hce : c1n = c1 := Result.ok_injective (hfromn.symm.trans hfrom)
  rw [hce] at hnc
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
  obtain ⟨hc1c, hdc, hgc⟩ := noncanonical_inputs_canon36 platform c1 d g hnc
  have hcanv := copy_helper_canon26 platform compiled.trace pv.live_snapshot.next_pair_index built.challenges.lambda
    built.challenges.chi hchi hv hhelp hvals
  have hs4c : ∀ r, r < 1024 → CanonQM31 s4.val[r]! := by
    intro r hr; rw [hs4]; exact hcanv r hr
  have hh1r := h1_canon34 platform contents sortRow dedupRow s4 (Array.to_slice h1p) s6 hap2 hs4c
    (fun r hr => by first | exact hpad r hr | simpa [Array.to_slice] using hpad r hr) h1 hh1
  have hh1c : ∀ q ∈ h1.val, CanonQM31 q := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hlen : h1.val.length = 1024 := h1.property
    have := hh1r i (by omega)
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  refine ⟨hag23, hagC, ?_, ?_, hpad, hlam, hchi, hextra, ?_, hdc⟩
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
  · exact column_shape36 c1 h1 g d built.columns hsem hc1c hh1c hgc hdc

#print axioms execution_facts38

/-- REACHED FORM of `entry_sumcheck_corollary36`: antecedents are the prefix equalities and the `Ok` return of
`build_with_material`; the final `Ok` return of the attempt is NOT assumed.  The conclusion includes that the emitted
`prove_sumcheck` returns `Ok` (no `Boundary` or `Terminal` refusal) and no fire at any reachable loop state. -/
theorem entry_sumcheck_corollary38 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) (contents : StdVecReserveContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trailing : StdU16TrailingZerosAdopted16Nov) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (mapRowG : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (hspend : SpendInputPair28 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (d g h1p : Array aspis_core.field.QM31 1024#usize) (built : host_semantic.BuiltSemantics H) (commitments be' : prover.Backend H)
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone compiled.semantic_c1 = ok noised_c1)
    (hap : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised))
    (hpad : ∀ r, r < 1024 → CanonQM31 h1p.val[r]!)
    (hbm : host_semantic.build_with_material dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) pub compiled
      noised applied.mask_only_c1 d g h1p commitments hash variant = ok (core.result.Result.Ok built, be')) :
    ∃ (dc : Array aspis_core.field.QM31 1024#usize) (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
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
      ((∀ tables0, host_sumcheck.Folded.new built.columns = ok tables0 →
          ∀ x, Relation.ReflTransGen
            (Pin3Redo.FoldStep dg (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) built.columns)
            (tr, out, (pub, built.challenges, built.challenges.eta, dc), tables0,
              Array.repeat 10#usize aspis_core.field.QM31.ZERO, s2, 0#u32) x →
            NoFireAt34_r35 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns x) ∧
        ∃ (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
          (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8),
          host_sumcheck.prove_sumcheck_folded dg
            (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg
              (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg))
            tr out s2 built.columns (pub, built.challenges, built.challenges.eta, dc) = ok (.Ok (pF, rF), tF, oF) ∧
          (∀ q ∈ pF.val, CanonQM31 q) ∧ CanonQM31 rF ∧
          ∃ base : Nat → QM31Exact,
            (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pF[9]!) = absQM31 pF[i]!) ∧
            absQM31 rF = (roundOracleTerm(sp, built.columns, built.challenges, built.challenges.eta, dc, base, 9#u32)).eval
              (absQM31 pF[9]!)) := by
  obtain ⟨hag23, hagC, hcz, hlane, hcp, hlam, hchi, hex, hshape, hdn⟩ :=
    execution_facts38 platform takeRow contents sortRow dedupRow trailing asSlice std mapRow optU32 andT andW anyR pairEq dg chk st pub compiled
      variant hash hspend sp hsp noised_c1 noised material applied d g h1p built commitments be' hcl hap hpad hbm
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
  refine ⟨dc, total, q0, q1, q2, q3, s1, s2, tr, out, hms, hdc, hq0, hq1, hs1, hq2, hq3, hs2, hterm, ?_⟩
  have hcols := hshape
  have cd := variant_coefficients_canon36 variant d dc hdn hdc
  obtain ⟨bytes, hbytes⟩ := material_public36 dg _ pub compiled noised applied.mask_only_c1 d g h1p _ hash variant built be' hbm
  obtain ⟨cpub, ca, cw⟩ := public_fields_canon36 pub sp hsp bytes hbytes
  refine ⟨?_, ?_⟩
  · intro tables0 htab0 x hx
    exact Pin3Redo.host_nofire_r35 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns pub built.challenges built.challenges.eta dc platform
      mapRowG cloneRow sp cpub hsp hcols hlam hchi cth cmu czc ceta cd ca cw tr out tables0 htab0 total q0 q1 q2 q3 s1 s2 hms hq0 hq1 hs1 hq2
      hq3 hs2 (hterm _) x hx
  · refine ⟨pF, rF, tF, oF, hcall, ?_⟩
    exact prove_sumcheck_corollary34_r35 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns pub built.challenges built.challenges.eta dc platform
      mapRowG cloneRow sp cpub hsp hcols hlam hchi cth cmu czc ceta cd ca cw tr out total q0 q1 q2 q3 s1 s2 hms hq0 hq1 hs1 hq2
      hq3 hs2 (hterm _) pF rF tF oF hcall

#print axioms entry_sumcheck_corollary38
end I3
