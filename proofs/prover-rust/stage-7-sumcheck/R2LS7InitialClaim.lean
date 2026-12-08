import R2LS7PrefixPayloads
import R2LS7Round0Cube
import CompilerRowTermExec31
import CompilerRowPartialAgree23S7
import CompilerRowHelperSum34

/-!
# Stage 7 Step 1b: Sumcheck Round-0 Hypercube Identity at `dc` (`R2LS7InitialClaim`)

Consumes `Stage5EntryRelation`, `Stage7Entry`, `R2LS7PrefixPayloads`, `R2LS7Round0Cube`,
`I3.CompileReturn32`, `I3.MaskFrame23`, `I3.MaskFrameCopy27`, and `I3.MaskFramePartial`, and proves:
- `stage7_initial_claim_eval_eq`: `Pin3Fold.CanonQM31 initial_claim` and
  `Pin3Fold.absQM31 initial_claim = (Pin3Redo.hostRoundPoly sp columns c eta dc (fun _ => 0) 0).eval 0 +
  (Pin3Redo.hostRoundPoly sp columns c eta dc (fun _ => 0) 0).eval 1` at the real `.S2`
  coefficient array `dc` returned by Stage 6.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis Polynomial
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Glue PTOP.R2L.S57

attribute [local irreducible] I3.assembledCompositionPolynomial I3.completeCompositionPolynomial
  I3.completeTerminalPolynomial I3.selectedMaskPolynomial I3.extraPolynomial
  I3.actualMaskPolynomial I3.actualTerminalPolynomial I3.actualExtraPolynomial I3.extraSidePolynomial
  Pin3Redo.hostEvalCompose

/-- Proves `Pin3Fold.CanonQM31 initial_claim` and the round-0 hypercube sum identity
`Pin3Fold.absQM31 initial_claim = (hostRoundPoly ... 0).eval 0 + (hostRoundPoly ... 0).eval 1`
at the real `.S2` coefficient array `dc` directly from `Stage5EntryRelation`, `Stage7Entry`,
`CompileReturn32`, `MaskFrame23`, `MaskFrameCopy27`, and `MaskFramePartial`. -/
theorem stage7_initial_claim_eval_eq
    (R : GuardLibraryRows2)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    (returned : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    {H : Hash} {a : Nat} {c0 : Coins} {store0 : Store} {hist0 : History}
    {prior : List EEvent} {H_call : Hash} {n_pre : Nat} {helper : Semantic.Helper}
    {c : aspis_core.state_only_prefix.r0.Challenges} {eta : aspis_core.field.QM31}
    {bytes15 : alloc.vec.Vec U8} {backend2 : prover.Backend Hash}
    {tr15 : r1_wire.SemanticTranscript Hash}
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {dc : Array aspis_core.field.QM31 1024#usize}
    {initial_claim : aspis_core.field.QM31}
    {val val10 : Array U8 32#usize} {semSucc : Semantic.Success}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hframe23 : I3.MaskFrame23 noised_c1 compiled)
    (hframeCopy : I3.MaskFrameCopy27 noised_c1 compiled)
    (hframePartial : I3.MaskFramePartial noised_c1 compiled)
    (h7 : Stage7Entry H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad prior H_call n_pre helper
      c eta bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc) :
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    Pin3Fold.CanonQM31 initial_claim ∧
    Pin3Fold.absQM31 initial_claim =
      (Pin3Redo.hostRoundPoly sp columns c eta dc (fun _ => 0) 0).eval 0 +
      (Pin3Redo.hostRoundPoly sp columns c eta dc (fun _ => 0) 0).eval 1 := by
  dsimp only
  have platform : I1.PlatformWord64 := R.toPlatform
  set pub := I3.publicOf32 payment compiled
  set sp := Compile.semanticView pub
  have hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = ok sp :=
    Compile.semantic_payment payment compiled
  have hspend : I3.SpendInputPair28 pub compiled := I3.spendinput32 payment compiled returned
  have hbind := I3.spendbound_callerbound28 pub compiled hspend
  let m4_dummy : Material4 := ⟨Compile.sourcePublic pub, 2, default, ready, semSucc⟩
  obtain ⟨_, _, hlam, hchi, _, _, _, _, hdc_canon, _, hcolsI3, _⟩ :=
    stage7_arith4_columns_and_initial_eq platform hst hEntry h7 m4_dummy rfl
  obtain ⟨c1, hv, s4, s6, h1, hfrom, hhelp, hs4, hap2, hh1, _, _, hsem_cols⟩ := h7.columns_built
  obtain ⟨hc1_len, _⟩ := c1_merged_shape_and_canon hEntry c1 hfrom
  have hl : ∀ i, i < 26 → (c1[i]!).val.length ≤ 1024 := fun i hi => le_of_eq (hc1_len i hi)
  have hagC := I3.columns_agree_copy27 platform compiled hst oracleDigest realBackendCommitments
    noised_c1 mask_only c1 h1 g_arr d_arr columns hfrom hl hsem_cols hframeCopy
  have hag23 := I3.columns_agree23 platform compiled hst oracleDigest realBackendCommitments
    noised_c1 mask_only c1 h1 g_arr d_arr columns hfrom hl hsem_cols hframe23
  have hagP := I3.columns_agree_partial platform compiled hst oracleDigest realBackendCommitments
    noised_c1 mask_only c1 h1 g_arr d_arr columns hfrom hl hsem_cols hframe23 hframePartial
  have hlift := I3.columns_lift25 platform oracleDigest realBackendCommitments
    noised_c1 mask_only c1 h1 g_arr d_arr columns hfrom hl hsem_cols hEntry.noised_c1_len
  have hcan : I1.CanonicalCompilation compiled := by
    rcases hbind with ⟨p, w, ctx, s, t, he, _⟩ | ⟨p, w, ctx, s, t, he, _⟩
    · exact (I1.i1_target platform).1 p w ctx s compiled he
    · exact (I1.i1_target platform).2 p w ctx s compiled he
  have hvar := I3.callerbound_variant27 pub compiled hbind sp hsp
  have hsptr := I3.sp_transition31 pub compiled hspend sp hsp
  have hrows : I2.PoseidonRows25 compiled := by
    rcases hbind with ⟨p, w, ctx, s, t, he, _⟩ | ⟨p, w, ctx, s, t, he, _⟩
    · exact I2.poseidon_rows_transfer25 platform p w ctx s compiled he
    · exact I2.poseidon_rows_withdrawal25 platform p w ctx s compiled he
  have hvals : ∀ rows : alloc.vec.Vec I3.CLRow,
      aspis_statement.pool_v1.pair_forest_trace.pool_v1_pair_forest_copy_rows_v1
        compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda
        = ok (.Ok rows) → ∀ r ∈ rows.val, I3.RowValuesCanon r := by
    intro rows h
    obtain ⟨_, _, _, hv', _⟩ := I3.copy_rows_vals25 platform 0 compiled.trace
      compiled.public_statement.live_snapshot.next_pair_index c.lambda hcan.1 hcan.2.1 hlam rows h
    exact hv'
  have hcz : I3.CompZero31 sp c columns := by
    intro r hr coord x hp
    unfold I3.completeCompositionPolynomial I3.assembledCompositionPolynomial
    apply I3.comp_zero31
    · have key := I3.copy_summand_zero_all26 platform R.toTryReserveContents R.sortRow
        R.dedupRow htz compiled compiled.public_statement.live_snapshot.next_pair_index
        c.lambda c.chi hcan.1 hcan.2.1 hlam hchi hv hhelp
        (I3.copyVariantModel sp.variant) hvar columns hagC s4 (Array.to_slice h1_pad_arr) s6 hs4 hap2
        c1 h1 g_arr d_arr hh1 hsem_cols coord
        (I3.selectedOpeningPolynomial (I3.actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) 0)
        (I3.actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val) 26) x r hr hp
        (fun i hi => I3.hz_lane27 _ _ i hi) (I3.hph_lane27 _ _)
      rw [hsptr]
      exact key
    · intro j _
      exact I3.sem_zero31 platform pub compiled hspend sp hsp columns
        hag23 hagC coord _ _ _ x r hr hp
        (fun i hi => I3.selected_opening_claim26 _ _ 0 (by omega) i hi)
        (fun i hi => I3.selected_opening_claim26 _ _ 1 (by omega) i hi)
        (fun i hi => I3.selected_opening_claim26 _ _ 2 (by omega) i hi) hagP j
    · intro g' hg'
      exact I3.composition_poseidon_summand_zero26 compiled hrows columns
        (I3.columns_agree_poseidon_of_copy27 _ _ hagC) hlift coord x r hr hp g' hg'
  have hlane : I3.LaneSums31 columns := by
    obtain ⟨rows, Rreg, _, hR, _, _, _⟩ :=
      I3.copy_helper_v1_rows platform compiled.trace
        compiled.public_statement.live_snapshot.next_pair_index c.lambda c.chi hchi hv hhelp hvals
    have hpaired : I2.RegistryPaired compiled := by
      have hI2 := I2.i2_target_on_registry_success12 R.toTryReserveContents Rreg hR platform
      rcases hbind with ⟨p, w, ctx, s, t, he, _⟩ | ⟨p, w, ctx, s, t, he, _⟩
      · exact hI2.1 p w ctx s compiled he
      · exact hI2.2 p w ctx s compiled he
    have hsum := I3.helper_sum_zero25_of_paired platform compiled hcan hpaired c.lambda c.chi
      hlam hchi hv hhelp
    have h1024 : (1024#usize).val = 1024 := rfl
    have hcp : ∀ r, r < 1024 → PVQM31.CanonQM31 (Array.to_slice h1_pad_arr).val[r]! := by
      intro r hr
      have hr_len : r < h1_pad_arr.val.length := by rw [h1_pad_arr.property, h1024]; exact hr
      have hc := hEntry.h1_pad_canon r hr
      simp only [Array.to_slice, Slice.from_val, getElem!_def, List.getElem?_eq_getElem hr_len] at hc ⊢
      exact hc
    exact I3.lane_sums31 platform R.toTryReserveContents R.sortRow R.dedupRow
      compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda c.chi
      hchi hv hhelp hvals hsum.2 s4 (Array.to_slice h1_pad_arr) s6 hs4 hap2 hcp
      c1 h1 g_arr d_arr hh1 columns hsem_cols
  let base0 : Nat → AspisV8R15.ExactTowerBase.QM31Exact := fun _ => 0
  have hterm := I3.terminal_cube_sum_zero_of_rows31 platform sp c columns base0 hlane
    (fun r hr coord x hp => I3.terminal_row_eval31 platform htz sp c columns coord x r hr hp
      (hcz r hr coord x hp))
  obtain ⟨total, q0, q1, s1, q2, q3, htot, hq0, hq1, hs1, hq2, hq3, hclaim⟩ := h7.initial_claim_eq
  exact host_initial_claim_eq_s7 platform columns hcolsI3 c eta dc hdc_canon sp base0
    total q0 q1 q2 q3 s1 initial_claim htot hq0 hq1 hs1 hq2 hq3 hclaim hterm

#print axioms stage7_initial_claim_eval_eq

end PTOP.R2L.S7
end
