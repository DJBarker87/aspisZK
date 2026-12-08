import R2LS8ModelValues
import PlatformWord

/-!
# Stage 8 Complete Transcript Payloads Value Agreement (`R2LS8PayloadsProof`)

Discharges `Stage8TranscriptPayloadsEq` (all 5 payloads `y1, a1, c0bytes, payload1, fbytes` =
model `p27..p31`, with lengths `< 2^32`) AND exact values of `inactive`, `root`, `c1bytes`,
`val2`, `val3`, `val4`, and challenges `(gamma, kappa, alpha0, alpha1)` directly from
`Stage7To8Values` + `DomainLevelsValues` + `ZeroizingAsRef32Row` + `NativeAllocationSuccess`.
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Causal PVSim.Round23 PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.Stages PTOP.R2L.X8 PTOP.R2L.S57 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩
local instance : Inhabited WideRow :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array U8 32#usize) := ⟨Array.repeat 32#usize 0#u8⟩
local instance : Inhabited (alloc.vec.Vec (Array U8 32#usize)) := ⟨alloc.vec.Vec.new _⟩

/-- Complete Stage 8 payload, challenge, and folded-tree value equality from `Stage7To8Values`
and `DomainLevelsValues`: discharges `Stage8TranscriptPayloadsEq` with zero extra hypotheses. -/
theorem stage8_transcript_payloads_eq {Ch : Type}
    (platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hRev : ReverseBitsTotal)
    (H : Hash) (x : Public)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues backend.domain domainNode)
    (guardPayload : PTOP.GuardModel.Public Ch)
    (w8 : Stage8PrefixWitness H backend built reserved context) :
    let c := issuedTraceRecord guardPayload built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
    let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c
    Stage8TranscriptPayloadsEq w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 ∧
    wideExactEqE5 w8.gamma mv.gammaModel ∧
    wideExactEqE5 w8.kappa mv.kappaModel ∧
    wideExactEqE5 w8.alpha0 mv.alpha0Model ∧
    wideExactEqE5 w8.alpha1 mv.alpha1Model ∧
    wideExactEqE5 w8.inactive (FieldInstanceVb.ext54.symm mv.inactiveVal) ∧
    w8.c1bytes.val.map sourceByte = mv.c1bytesVal ∧
    w8.root = sourceState mv.foldedRoot ∧
    w8.val2.val.length = 2 ^ 18 ∧
    (∀ i : Fin (2 ^ 18), wideExactEqE5 w8.val2.val[i.val]! (mv.wordModel i)) ∧
    PrivateSaltsMatchesModel w8.val3 mv.foldedInput ∧
    w8.val4.levels.val.length = 19 ∧
    (∀ lv, lv < 19 → (w8.val4.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
    (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
      (w8.val4.levels.val[lv]!).val[j]! =
        sourceState (PModel.foldRow x (foldedHash6 H) mv.foldedInput lv j)) := by
  dsimp only
  let c := issuedTraceRecord guardPayload built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
  have h29v : (29#usize).val = 29 := rfl
  have h32v : (32#usize).val = 32 := rfl
  have hderef_val : ∀ {α : Type} (u : alloc.vec.Vec α), (alloc.vec.Vec.deref u).val = u.val := by
    intro α u; simp [alloc.vec.Vec.deref]
  have hca : ValuePointCanonical built.alpha := valuePointCanonical_of_interface platform hI
  have hcz : EndpointCanonical built.z := endpointCanonical_of_interface platform hI
  -- Semantic transcript state & t0
  have hsem_eq : w8.semStateBytes = sourceState semState := by
    have h := semantic_transcript_state_eq_of_interface hI
    simpa using w8.hsemState.symm.trans h
  let s0 := H (OpeningFrame5.start 2 semState).address
  have ht0_eq : w8.t0 = { state := sourceState s0, hash := H } := by
    have h := (w8.ht0 (fun t => .done (ok t))).2
    rw [hsem_eq] at h
    exact transcript_new_eq_model H semState w8.t0 (by simpa [eval] using h)
  -- 1. p27 (w8.y1) and row 27 -> (gamma, t1)
  let p27 := s8_p27 m5 columnsModel
  have ⟨hy1_len, hy1_map⟩ := w8_y1_eq_model platform H hI w8
  have hy1_map' : w8.y1.val.map sourceByte = p27 := hy1_map
  let g := blockAnswers5 H s0 27 p27
  let gammaModel := gammaSample5 g.squeezed
  have ht1_eval : (eval H (transcriptScalarProgram { state := sourceState s0, hash := H } 27#u8
      (alloc.vec.Vec.deref w8.y1) true (fun p => .done (ok p)))).2 = ok (w8.gamma, w8.t1) := by
    have h1 := (w8.ht1 (fun p => .done (ok p))).2
    rw [ht0_eq] at h1
    simpa [eval] using h1
  obtain ⟨ht1_state, _, hgamma_samp⟩ :=
    transcript_scalar_eq_model platform H s0 27#u8 (alloc.vec.Vec.deref w8.y1) true
      (by rw [hderef_val, hy1_len]; decide) (by decide) w8.gamma w8.t1 ht1_eval
  have ht1_state' : w8.t1 = { state := sourceState g.advanced, hash := H } := by
    simpa [g, hderef_val, hy1_map'] using ht1_state
  have hgamma_w : wideExactEqE5 w8.gamma gammaModel := by
    have hgs : sampler.gamma_sample (sourceState g.squeezed) = ok w8.gamma := by
      simpa [g, hderef_val, hy1_map'] using hgamma_samp
    obtain ⟨w, hw, hwe⟩ := gamma_sample_eq_model platform g.squeezed
    have heq : w = w8.gamma := Result.ok_injective (hw.symm.trans hgs)
    exact heq ▸ hwe
  have hgamma_c : CanonWide w8.gamma := canonWide_of_wideExactEqE5 hgamma_w
  have hgamma_abs : absWide w8.gamma = FieldInstanceVb.ext54 gammaModel :=
    absWide_eq_ext54_of_wideExactEqE5 hgamma_w
  -- 2. coefficients, gp, q, inactive, a1 = p28, row 28 -> (kappa, t2)
  obtain ⟨coeffs', hcoeffs', hclen', hc_entry⟩ :=
    opening_coefficients_spec platform (alloc.vec.Vec.deref backend.messages)
      (by rw [hderef_val]; exact hI.messages_len)
  have hcoeffs_eq : w8.coefficients = coeffs' := by simpa using w8.hcoeffs.symm.trans hcoeffs'
  obtain ⟨gp', hgp', hgp_spec⟩ := weights_powers_spec platform (N := 29#usize) (by omega) w8.gamma hgamma_c
  have hgp_eq : w8.gp = gp' := by simpa using w8.hgp.symm.trans hgp'
  obtain ⟨q', hq', hq'_len, hq'_spec⟩ :=
    opening_batch_spec platform (alloc.vec.Vec.deref w8.coefficients)
      (by rw [hderef_val, hcoeffs_eq]; exact hclen') w8.gp (s8_cVals columnsModel)
      (fun l => (FieldInstanceVb.ext54 gammaModel) ^ l.val)
      (fun l j => by
        rw [hderef_val, hcoeffs_eq, hc_entry l j, hderef_val]
        exact canonWide_of_wideExactEqE5 (hI.messages_eq l (PTOP.ProtocolRecords.s2Row j)))
      (fun l j => by
        rw [hderef_val, hcoeffs_eq, hc_entry l j, hderef_val]
        exact absWide_eq_ext54_of_wideExactEqE5 (hI.messages_eq l (PTOP.ProtocolRecords.s2Row j)))
      (fun l => by rw [hgp_eq]; exact (hgp_spec l.val (by omega)).1)
      (fun l => by rw [hgp_eq, (hgp_spec l.val (by omega)).2, hgamma_abs])
  have hq_eq : w8.q = q' := by simpa using w8.hq.symm.trans hq'
  have hraw7 : ∀ (kind : Fin 7) (j : Fin 1024), ∃ out,
      weights.Weights.raw w8.w
        (Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac))
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok out ∧
      CanonQM31 out ∧ absQ out = rawWeightModel c kind j :=
    fun kind j => weights_raw_all7_spec platform guardPayload built.alpha hca built.z hcz
      w8.w w8.hw (Array.repeat 22#usize 0#u32) hRev kind j
  obtain ⟨inact', hinact', cinact', einact'⟩ :=
    opening_inactive_spec platform (alloc.vec.Vec.deref w8.q) (by rw [hderef_val, hq_eq]; exact hq'_len)
      w8.w (s8_qVals gammaModel columnsModel) (fun j => rawWeightModel c 0 j)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).1)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).2)
      (fun j => by
        obtain ⟨r, hr, cr, er⟩ := hraw7 0 j
        have h0u : Usize.ofNatCore (0 : Fin 7).val (by have := (0 : Fin 7).isLt; scalar_tac) = 0#usize := by
          apply UScalar.eq_of_val_eq
          rw [UScalar.ofNatCore_val_eq]
          exact (show (0#usize).val = 0 from rfl).symm
        rw [h0u] at hr
        exact ⟨r, hr, cr, er⟩)
  have hinact_eq : w8.inactive = inact' := by simpa using w8.hinactive.symm.trans hinact'
  let inactiveVal := s8_inactiveVal c gammaModel columnsModel
  have hinact_w : wideExactEqE5 w8.inactive (FieldInstanceVb.ext54.symm inactiveVal) := by
    apply wideExactEqE5_of_absWide_eq_ext54 (by rw [hinact_eq]; exact cinact')
    rw [hinact_eq, einact', FieldInstanceVb.ext54.apply_symm_apply]
    rfl
  obtain ⟨a1', ha1', ha1_map⟩ := wide_to_le_bytes_eq_encodeE23 platform w8.inactive
    (FieldInstanceVb.ext54.symm inactiveVal) hinact_w
  have ha1_eq : w8.a1 = a1' := by simpa using w8.ha1.symm.trans ha1'
  have ha1_len : w8.a1.val.length = 32 := by rw [w8.a1.property, h32v]
  let p28 := s8_p28 c gammaModel columnsModel
  have ha1_map' : w8.a1.val.map sourceByte = p28 := by rw [ha1_eq]; exact ha1_map
  let k := blockAnswers5 H g.advanced 28 p28
  let kappaModel := ordinarySample5 k.squeezed
  have ht2_eval : (eval H (transcriptScalarProgram { state := sourceState g.advanced, hash := H } 28#u8
      (Array.to_slice w8.a1) false (fun p => .done (ok p)))).2 = ok (w8.kappa, w8.t2) := by
    have h1 := (w8.ht2 (fun p => .done (ok p))).2
    rw [ht1_state'] at h1
    simpa [eval] using h1
  obtain ⟨ht2_state, _, hkappa_samp⟩ :=
    transcript_scalar_eq_model platform H g.advanced 28#u8 (Array.to_slice w8.a1) false
      (by simp [Array.to_slice, ha1_len]) (by decide) w8.kappa w8.t2 ht2_eval
  have ht2_state' : w8.t2 = { state := sourceState k.advanced, hash := H } := by
    simpa [k, Array.to_slice, ha1_map'] using ht2_state
  have hkappa_w : wideExactEqE5 w8.kappa kappaModel := by
    have hks : sampler.ordinary_sample (sourceState k.squeezed) = ok w8.kappa := by
      simpa [k, Array.to_slice, ha1_map'] using hkappa_samp
    obtain ⟨w, hw, hwe⟩ := ordinary_sample_eq_model platform k.squeezed
    have heq : w = w8.kappa := Result.ok_injective (hw.symm.trans hks)
    exact heq ▸ hwe
  have hkappa_c : CanonWide w8.kappa := canonWide_of_wideExactEqE5 hkappa_w
  have hkappa_abs : absWide w8.kappa = FieldInstanceVb.ext54 kappaModel :=
    absWide_eq_ext54_of_wideExactEqE5 hkappa_w
  -- 3. materialize val1, c0, c0bytes = p29, row 29 -> (alpha0, t3)
  have htry_wide : ∀ (n : Usize), n.val ≤ 262144 →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = [] := fun n hn => by
    obtain ⟨out, hout⟩ := havail.tryReserveExact aspis_core.field.wide_exact.WideExact alloc.alloc.Global
      (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n ⟨rfl, Or.inl ⟨rfl, HEq.rfl, hn⟩⟩
    exact ⟨out, hout, by have hv := hres _ _ _ _ _ hout; simpa [alloc.vec.Vec.new] using hv⟩
  obtain ⟨val1', hval1', hval1'_len, hval1'_spec⟩ :=
    weights_materialize_spec platform w8.w w8.kappa hkappa_c (rawWeightModel c) hraw7
      (htry_wide 1024#usize (by rw [show (1024#usize).val = 1024 from rfl]; omega))
  have hval1_eq : w8.val1 = val1' := by simpa using w8.hval1.symm.trans hval1'
  obtain ⟨c0', hc0', hc0'_canon, hc0'_abs⟩ :=
    prover_round_eq_protocol_round platform (m := 256) (by omega)
      (alloc.vec.Vec.deref w8.q) (alloc.vec.Vec.deref w8.val1)
      (by rw [hderef_val, hq_eq]; exact hq'_len)
      (by rw [hderef_val, hval1_eq]; exact hval1'_len)
      (s8_qVals gammaModel columnsModel) (s8_wVals c kappaModel)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).1)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).2)
      (fun j => by rw [hderef_val, hval1_eq]; exact (hval1'_spec j).1)
      (fun j => by rw [hderef_val, hval1_eq, (hval1'_spec j).2, hkappa_abs]; rfl)
  have hc0_eq : w8.c0 = c0' := by simpa using w8.hc0.symm.trans hc0'
  obtain ⟨c0b', hc0b', hc0b'_len, hc0b'_map⟩ :=
    encoded_slice_eq_encodeE23 platform (n := 7) (by omega) (Array.to_slice w8.c0)
      (by simpa [Array.to_slice] using w8.c0.property.trans (show (7#usize).val = 7 from rfl))
      (fun r : Fin 7 => FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.round (n := 256)
        (s8_wVals c kappaModel) (s8_qVals gammaModel columnsModel) r))
      (fun r => by
        have hts : (Array.to_slice c0').val = c0'.val := by simp [Array.to_slice]
        apply wideExactEqE5_of_absWide_eq_ext54
        · rw [hc0_eq, hts]; exact hc0'_canon r
        · rw [hc0_eq, hts, hc0'_abs r, FieldInstanceVb.ext54.apply_symm_apply])
  have hc0b_eq : w8.c0bytes = c0b' := by simpa using w8.hc0bytes.symm.trans hc0b'
  have hc0b_len : w8.c0bytes.val.length = 32 * 7 := by rw [hc0b_eq]; exact hc0b'_len
  let p29 := s8_p29 c gammaModel kappaModel columnsModel
  have hc0b_map : w8.c0bytes.val.map sourceByte = p29 := by rw [hc0b_eq]; exact hc0b'_map
  let b0 := blockAnswers5 H k.advanced 29 p29
  let alpha0Model := ordinarySample5 b0.squeezed
  have ht3_eval : (eval H (transcriptScalarProgram { state := sourceState k.advanced, hash := H } 29#u8
      (alloc.vec.Vec.deref w8.c0bytes) false (fun p => .done (ok p)))).2 = ok (w8.alpha0, w8.t3) := by
    have h1 := (w8.ht3 (fun p => .done (ok p))).2
    rw [ht2_state'] at h1
    simpa [eval] using h1
  obtain ⟨ht3_state, _, halpha0_samp⟩ :=
    transcript_scalar_eq_model platform H k.advanced 29#u8 (alloc.vec.Vec.deref w8.c0bytes) false
      (by rw [hderef_val, hc0b_len]; decide) (by decide) w8.alpha0 w8.t3 ht3_eval
  have ht3_state' : w8.t3 = { state := sourceState b0.advanced, hash := H } := by
    simpa [b0, hderef_val, hc0b_map] using ht3_state
  have halpha0_w : wideExactEqE5 w8.alpha0 alpha0Model := by
    have has : sampler.ordinary_sample (sourceState b0.squeezed) = ok w8.alpha0 := by
      simpa [b0, hderef_val, hc0b_map] using halpha0_samp
    obtain ⟨w, hw, hwe⟩ := ordinary_sample_eq_model platform b0.squeezed
    have heq : w = w8.alpha0 := Result.ok_injective (hw.symm.trans has)
    exact heq ▸ hwe
  have halpha0_c : CanonWide w8.alpha0 := canonWide_of_wideExactEqE5 halpha0_w
  have halpha0_abs : absWide w8.alpha0 = FieldInstanceVb.ext54 alpha0Model :=
    absWide_eq_ext54_of_wideExactEqE5 halpha0_w
  -- 4. fold q1, w1, evaluate val2, folded tree (val3, val4, root), c1, c1bytes, payload1 = p30
  let q1Vals : Fin 256 → FieldInstance54.WideE :=
    PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0Model) (s8_qVals gammaModel columnsModel)
  let w1Vals : Fin 256 → FieldInstance54.WideE :=
    PTOP.ProtocolRecords.dual (n := 256) (FieldInstanceVb.ext54 alpha0Model) (s8_wVals c kappaModel)
  obtain ⟨q1', hq1', hq1'_len, hq1'_spec⟩ :=
    prover_fold_spec platform (m := 256) (by omega)
      (alloc.vec.Vec.deref w8.q) (by rw [hderef_val, hq_eq]; exact hq'_len) (s8_qVals gammaModel columnsModel)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).1)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).2)
      w8.alpha0 halpha0_c false
  have hq1_eq : w8.q1 = q1' := by simpa using w8.hq1.symm.trans hq1'
  obtain ⟨w1', hw1', hw1'_len, hw1'_spec⟩ :=
    prover_fold_spec platform (m := 256) (by omega)
      (alloc.vec.Vec.deref w8.val1) (by rw [hderef_val, hval1_eq]; exact hval1'_len) (s8_wVals c kappaModel)
      (fun j => by rw [hderef_val, hval1_eq]; exact (hval1'_spec j).1)
      (fun j => by rw [hderef_val, hval1_eq, (hval1'_spec j).2, hkappa_abs]; rfl)
      w8.alpha0 halpha0_c true
  have hw1_eq : w8.w1 = w1' := by simpa using w8.hw1.symm.trans hw1'
  obtain ⟨val2', hval2', hval2'_len, hval2'_spec⟩ :=
    encoding_domain_evaluate_spec platform backend.domain domainNode hdom
      (alloc.vec.Vec.deref w8.q1) (by rw [hderef_val, hq1_eq]; exact hq1'_len) q1Vals
      (fun j => by rw [hderef_val, hq1_eq]; exact (hq1'_spec j).1)
      (fun j => by rw [hderef_val, hq1_eq]; simpa [q1Vals, halpha0_abs] using (hq1'_spec j).2)
      htry_wide
  have hval2_eq : w8.val2 = val2' := by simpa using w8.hval2.symm.trans hval2'
  let wordModel := s8_wordModel gammaModel alpha0Model columnsModel domainNode
  have hval2_w : ∀ i : Fin (2 ^ 18), wideExactEqE5 w8.val2.val[i.val]! (wordModel i) := by
    intro i
    apply wideExactEqE5_of_absWide_eq_ext54
    · rw [hval2_eq]; exact (hval2'_spec i).1
    · rw [hval2_eq, (hval2'_spec i).2]
      dsimp only [wordModel, s8_wordModel]
      rw [FieldInstanceVb.ext54.apply_symm_apply]
  let d := s8_foldedInput H ctx saltSeed wordModel
  have hpay_folded : FoldedLeafBytesMatchModel (alloc.vec.Vec.deref w8.val2) d :=
    folded_leaf_bytes_match_of_eval platform (alloc.vec.Vec.deref w8.val2)
      (by rw [hderef_val, hval2_eq]; exact hval2'_len) wordModel
      (fun i => by rw [hderef_val]; exact hval2_w i)
      d (fun i hi => by simp [d, s8_foldedInput, hi])
  have htry_salts : ∃ out : alloc.vec.Vec (Array U8 32#usize),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize =
        ok (core.result.Result.Ok (), out) ∧ out.val = [] := by
    obtain ⟨out, hout⟩ := havail.tryReserveExact (Array U8 32#usize) alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize ⟨rfl, Or.inr ⟨rfl, HEq.rfl, rfl⟩⟩
    exact ⟨out, hout, by have hv := hres _ _ _ _ _ hout; simpa [alloc.vec.Vec.new] using hv⟩
  have hdsalt : ∀ i, i < 2 ^ 18 →
      d.salt i = answer H (saltFrame H ctx saltSeed 0x72 i) := by
    intro i hi
    dsimp only [d, s8_foldedInput]
    unfold answerAt
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  obtain ⟨hsalts_match, htree_len, htree_lvlen, htree_lv, hroot_eq⟩ :=
    w8_folded_tree_all_levels_eq platform hasref H x hI w8 htry_salts d hpay_folded hdsalt
  obtain ⟨c1', hc1', hc1'_canon, hc1'_abs⟩ :=
    prover_round_eq_protocol_round platform (m := 64) (by omega)
      (alloc.vec.Vec.deref w8.q1) (alloc.vec.Vec.deref w8.w1)
      (by rw [hderef_val, hq1_eq]; exact hq1'_len)
      (by rw [hderef_val, hw1_eq]; exact hw1'_len)
      q1Vals w1Vals
      (fun j => by rw [hderef_val, hq1_eq]; exact (hq1'_spec j).1)
      (fun j => by rw [hderef_val, hq1_eq]; simpa [q1Vals, halpha0_abs] using (hq1'_spec j).2)
      (fun j => by rw [hderef_val, hw1_eq]; exact (hw1'_spec j).1)
      (fun j => by rw [hderef_val, hw1_eq]; simpa [w1Vals, halpha0_abs] using (hw1'_spec j).2)
  have hc1_eq : w8.c1 = c1' := by simpa using w8.hc1.symm.trans hc1'
  let c1bytesVal := s8_c1bytes c gammaModel kappaModel alpha0Model columnsModel
  obtain ⟨c1b', hc1b', hc1b'_len, hc1b'_map⟩ :=
    encoded_slice_eq_encodeE23 platform (n := 7) (by omega) (Array.to_slice w8.c1)
      (by simpa [Array.to_slice] using w8.c1.property.trans (show (7#usize).val = 7 from rfl))
      (fun r : Fin 7 => FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.round (n := 64) w1Vals q1Vals r))
      (fun r => by
        have hts : (Array.to_slice c1').val = c1'.val := by simp [Array.to_slice]
        apply wideExactEqE5_of_absWide_eq_ext54
        · rw [hc1_eq, hts]; exact hc1'_canon r
        · rw [hc1_eq, hts, hc1'_abs r, FieldInstanceVb.ext54.apply_symm_apply])
  have hc1b_eq : w8.c1bytes = c1b' := by simpa using w8.hc1bytes.symm.trans hc1b'
  have hc1b_len : w8.c1bytes.val.length = 32 * 7 := by rw [hc1b_eq]; exact hc1b'_len
  have hc1b_map : w8.c1bytes.val.map sourceByte = c1bytesVal := by rw [hc1b_eq]; exact hc1b'_map
  have hpay0_val : w8.payload.val = w8.root.val := by
    have hspec := I2.spec_to_ok29 (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (Array.to_slice w8.root)
      (by intro a _; rfl))
    obtain ⟨v, hv, hvv⟩ := hspec
    have heq : w8.payload = v := Result.ok_injective (w8.hpayload.symm.trans hv)
    have hv1 : v.val = v.slice.val := rfl
    have hv2 : (Array.to_slice w8.root).val = w8.root.val := by simp [Array.to_slice]
    rw [heq, hv1, ← congrArg Slice.val hvv, hv2]
  have hpay1_val : w8.payload1.val = w8.root.val ++ w8.c1bytes.val := by
    have hfit : w8.payload.val.length + (alloc.vec.Vec.deref w8.c1bytes).val.length ≤ Usize.max := by
      have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
      rw [hpay0_val, w8.root.property, h32v, hderef_val, hc1b_len]; omega
    have h1 := w8.hpayload1
    unfold alloc.vec.Vec.extend_from_slice at h1
    have hfit' : w8.payload.length + (alloc.vec.Vec.deref w8.c1bytes).length ≤ Usize.max := hfit
    simp only [hfit', ↓reduceDIte] at h1
    obtain ⟨l, hl, hlv, _⟩ := I2.spec_to_ok29
      (List.clone_spec (l := (alloc.vec.Vec.deref w8.c1bytes).val) (clone := core.clone.CloneU8.clone) (by intro a _; rfl))
    rw [hl, bind_tc_ok] at h1
    have h2 := Result.ok_injective h1
    rw [← h2, alloc.vec.Vec.from_val, hpay0_val, hlv, hderef_val]
  let p30 := bytes (foldedRoot6 x H d 18) ++ c1bytesVal
  have hp30_len : w8.payload1.val.length = 32 + 32 * 7 := by
    rw [hpay1_val, List.length_append, w8.root.property, h32v, hc1b_len]
  have hp30_map : w8.payload1.val.map sourceByte = p30 := by
    rw [hpay1_val, List.map_append, hroot_eq, sourceState_bytes, hc1b_map]
  -- 5. Row 30 -> (alpha1, t4), final_message, fbytes = p31
  let b1 := blockAnswers5 H b0.advanced 30 p30
  let alpha1Model := ordinarySample5 b1.squeezed
  have ht4_eval : (eval H (transcriptScalarProgram { state := sourceState b0.advanced, hash := H } 30#u8
      (alloc.vec.Vec.deref w8.payload1) false (fun p => .done (ok p)))).2 = ok (w8.alpha1, w8.t4) := by
    have h1 := (w8.ht4 (fun p => .done (ok p))).2
    rw [ht3_state'] at h1
    simpa [eval] using h1
  obtain ⟨_, _, halpha1_samp⟩ :=
    transcript_scalar_eq_model platform H b0.advanced 30#u8 (alloc.vec.Vec.deref w8.payload1) false
      (by rw [hderef_val, hp30_len]; decide) (by decide) w8.alpha1 w8.t4 ht4_eval
  have halpha1_w : wideExactEqE5 w8.alpha1 alpha1Model := by
    have has : sampler.ordinary_sample (sourceState b1.squeezed) = ok w8.alpha1 := by
      simpa [b1, hderef_val, hp30_map] using halpha1_samp
    obtain ⟨w, hw, hwe⟩ := ordinary_sample_eq_model platform b1.squeezed
    have heq : w = w8.alpha1 := Result.ok_injective (hw.symm.trans has)
    exact heq ▸ hwe
  have halpha1_c : CanonWide w8.alpha1 := canonWide_of_wideExactEqE5 halpha1_w
  have halpha1_abs : absWide w8.alpha1 = FieldInstanceVb.ext54 alpha1Model :=
    absWide_eq_ext54_of_wideExactEqE5 halpha1_w
  obtain ⟨fm', hfm', hfm'_len, hfm'_spec⟩ :=
    prover_fold_spec platform (m := 64) (by omega)
      (alloc.vec.Vec.deref w8.q1) (by rw [hderef_val, hq1_eq]; exact hq1'_len) q1Vals
      (fun j => by rw [hderef_val, hq1_eq]; exact (hq1'_spec j).1)
      (fun j => by rw [hderef_val, hq1_eq]; simpa [q1Vals, halpha0_abs] using (hq1'_spec j).2)
      w8.alpha1 halpha1_c false
  have hfm_eq : w8.final_message = fm' := by simpa using w8.hfinal.symm.trans hfm'
  let p31 := s8_p31 gammaModel alpha0Model alpha1Model columnsModel
  obtain ⟨fb', hfb', hfb'_len, hfb'_map⟩ :=
    encoded_slice_eq_encodeE23 platform (n := 64) (by omega) (alloc.vec.Vec.deref w8.final_message)
      (by rw [hderef_val, hfm_eq]; exact hfm'_len)
      (fun i : Fin 64 => FieldInstanceVb.ext54.symm
        (PTOP.ProtocolRecords.fold (n := 64) (FieldInstanceVb.ext54 alpha1Model) q1Vals i))
      (fun i => by
        apply wideExactEqE5_of_absWide_eq_ext54
        · rw [hderef_val, hfm_eq]; exact (hfm'_spec i).1
        · rw [hderef_val, hfm_eq, FieldInstanceVb.ext54.apply_symm_apply]
          simpa [halpha1_abs] using (hfm'_spec i).2)
  have hfb_eq : w8.fbytes = fb' := by simpa using w8.hfbytes.symm.trans hfb'
  have hfb_len : w8.fbytes.val.length = 32 * 64 := by rw [hfb_eq]; exact hfb'_len
  have hfb_map : w8.fbytes.val.map sourceByte = p31 := by rw [hfb_eq]; exact hfb'_map
  refine ⟨⟨hy1_map', ha1_map', hc0b_map, hp30_map, hfb_map,
    by omega, by omega, by omega, by omega, by omega⟩,
    hgamma_w, hkappa_w, halpha0_w, halpha1_w,
    hinact_w, hc1b_map, hroot_eq,
    by rw [hval2_eq]; exact hval2'_len, hval2_w,
    hsalts_match, htree_len, htree_lvlen, htree_lv⟩

#print axioms stage8_transcript_payloads_eq

end PTOP.R2L.S8
end
