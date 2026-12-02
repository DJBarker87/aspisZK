import ColumnShape36i
import CompilerRowNoFire34g
import CompilerRowHelperSum34
import CompilerRowHelperSum34b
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
theorem execution_facts36 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) (contents : StdVecReserveContents)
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
      BuildExtra34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) pub variant d built ∧
      ColumnShape built.columns ∧ (∀ q ∈ d.val, CanonQM31 q) := by
  obtain ⟨a, ns1, ck1, pa, ns2, ck2, ctx, b, hrun⟩ := hran
  have hbind := spendbound_callerbound28 pub compiled hspend
  obtain ⟨noised_c1, noised, material, applied, c1, d, g, h1p, pv, built, hv, s4, s6, h1, hcl, hap, hfrom, hlen, hlam,
    hchi, hpv, hhelp, hs4, hap2, hh1, hsem, hpad, hextra, hnc⟩ :=
    entry_wire36 platform takeRow asSlice dg chk st pub compiled variant hash ctx b a ns1 ck1 ns2 ck2 pa hrun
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
  refine ⟨built, h1p, d, hag23, hagC, ?_, ?_, hpad, hlam, hchi, hextra, ?_, hdc⟩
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

#print axioms execution_facts36
end I3
