import PlatformWord
import R2LS57Stage5Exec
import R2LS57Stage6Helper
import R2LS57Stage6Cols
import R2LS57Stage6Wire
import R2LS57Stage6Sum
import R2LS57Stage6Data8
import R2LS57Sampler

/-!
# Stage 6 Forward Execution & Stage 7 Entry Delivery (`R2LS57Stage6Exec`)

Consumes `R2LS57Stage5Exec.stage5_exec_forward` and steps `host_semantic.build_with_material`
forward through all of Stage 6 (rows `0..1`, `closure_1` helper check, padding, length,
helper-sum zero check, `backendCommitC2Program` with all 19 C2 tree levels and all 29 lanes of
`backend2.messages`, rows `2..13`, `semantic_columns`, `dc`, `mask_sum2`, row `14`):
1. `stage6_scalar_step_value`: single semantic row step (`row ≤ 14`) returning exact canonical
   `chal = q4ToQM31 z.value` and exact `framed4` wire bytes.
2. `stage6_c2_commit_step`: steps `backendCommitC2Program` forward, matching `s57EncodeC2` on all
   `2^18` fibres, `s57ColumnsModel` on all `29 × 1024` entries of `backend2.messages`, and all
   19 levels of the C2 Merkle tree.
3. `Stage6ExecOutcome` & `stage56_exec_forward`: for every oracle `H` and prelude `pre`, either:
   - `helperActivePole`: `build_with_material` returns `ok (.Err .ActivePole, backend1)` matching
     `semRun.outcome = .stopped (.helper .activePole)`;
   - `helperPublicError`: `build_with_material` returns `ok (.Err .Public, backend1)` matching
     `semRun.outcome = .stopped (.helper .publicError)`; or
   - `accepted`: `build_with_material` equals the exact Stage 7 continuation right after row 14,
     and ALL value properties of `Stage7Entry` hold for the concrete objects returned in THIS run.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_forest_semantic_oracle
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8

attribute [local irreducible] treeCode Semantic.tree semanticCode Semantic.rows
  PModel.foldRow Semantic.root

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩

private theorem m31_getElem!_inst_eq
    {I1 I2 : Inhabited aspis_core.field.M31}
    (l : List aspis_core.field.M31) (r : Nat) (hr : r < l.length) :
    @getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I1 l r =
    @getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I2 l r := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

private theorem qm31_getElem!_inst_eq (_platform : I1.PlatformWord64)
    {I1 I2 : Inhabited aspis_core.field.QM31}
    (arr : Array aspis_core.field.QM31 1024#usize) (r : Nat) (hr : r < 1024) :
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I1 arr.val r =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I2 arr.val r := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlt : r < arr.val.length := by have := arr.property; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem canon_qm31_arr_transfer (platform : I1.PlatformWord64)
    {I1 I2 : Inhabited aspis_core.field.QM31}
    (arr : Array aspis_core.field.QM31 1024#usize)
    (h : ∀ r, r < 1024 → PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat
      aspis_core.field.QM31 (fun l i => i < l.length) List.instGetElem?NatLtLength I1 arr.val r)) :
    ∀ r, r < 1024 → PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat
      aspis_core.field.QM31 (fun l i => i < l.length) List.instGetElem?NatLtLength I2 arr.val r) := by
  intro r hr
  rw [← qm31_getElem!_inst_eq platform (I1 := I1) (I2 := I2) arr r hr]
  exact h r hr

/-! ## 1. Single Semantic Row Step Returning Exact `q4ToQM31` Value -/

theorem stage6_scalar_step_value (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (s : State) (row : U8) (hrow : row.val ≤ 14) (p : Bytes)
    (bytes : alloc.vec.Vec U8) (payload : Slice U8) (commitments : prover.Backend Hash)
    (hlen : payload.val.length = (semanticRowSizeUsize row.val).val)
    (hpay : payload.val.map sourceByte = p)
    (h14 : row.val = 14 →
      ∃ (q : aspis_core.field.QM31) (bs : Array U8 32#usize),
        PVQM31.CanonQM31 q ∧
        aspis_core.field.wide_exact.WideExact.to_le_bytes
          { c0 := q, c1 := aspis_core.field.QM31.ZERO } = ok bs ∧
        payload.val = bs.val)
    (hfit : bytes.val.length + (5 + payload.val.length) ≤ Usize.max) :
    let tag := semanticRowTag row.val
    let z := Semantic.step x H s row.val tag p
    ∃ (chal : aspis_core.field.QM31) (bytes1 : alloc.vec.Vec U8),
      PVQM31.CanonQM31 chal ∧
      chal = q4ToQM31 z.value ∧
      bytes1.val.length = bytes.val.length + (5 + payload.val.length) ∧
      bytes1.val.map sourceByte = bytes.val.map sourceByte ++ framed4 tag p ∧
      ∀ {A : Type}
        (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
          Program Bytes State (Result A))
        (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        let tr1 : r1_wire.SemanticTranscript Hash :=
          { state := sourceState z.state, hash := H, next_row := U8.wrapping_add row 1#u8 }
        (eval H (semanticScalarStepProgram bytes
          { state := sourceState s, hash := H, next_row := row } row payload commitments cont next)).1 =
          (eval H (stepCode3 x s row.val tag p)).1 ++ (eval H (cont chal bytes1 tr1)).1 ∧
        (eval H (semanticScalarStepProgram bytes
          { state := sourceState s, hash := H, next_row := row } row payload commitments cont next)).2 =
          (eval H (cont chal bytes1 tr1)).2 := by
  dsimp only
  let tag := semanticRowTag row.val
  let z := Semantic.step x H s row.val tag p
  obtain ⟨rec, hrec, hparsed, hrec_bytes, hrec_len⟩ :=
    r1_wire_record_and_parse_le14 platform row hrow payload hlen h14
  have hframed : (alloc.vec.Vec.deref rec).val.map sourceByte = framed4 tag p := by
    rw [hrec_bytes, hpay]
  obtain ⟨chal, hchal, cchal, hchal_q4⟩ :=
    qm31_sample_eq_model (rowAnswers4 x H s row.val tag p).squeezed
  have hchal_eq : chal = q4ToQM31 z.value :=
    (q4ToQM31_of_qm31EqQ4 cchal hchal_q4).symm
  obtain ⟨bytes1, hext, hbytes1⟩ :=
    Pin3Con.vec_extend_u8_total bytes (alloc.vec.Vec.deref rec)
      (by simpa [alloc.vec.Vec.deref, hrec_len] using hfit)
  have hb1_val : bytes1.val = bytes.val ++ rec.val := by
    simpa [alloc.vec.Vec.deref] using hbytes1
  have hb1_len : bytes1.val.length = bytes.val.length + (5 + payload.val.length) := by
    rw [hb1_val, List.length_append, hrec_len]
  have hb1_map : bytes1.val.map sourceByte = bytes.val.map sourceByte ++ framed4 tag p := by
    rw [hb1_val, List.map_append]
    congr 1
    simpa [alloc.vec.Vec.deref] using hframed
  have hrow24 : ¬(row > 24#u8) := by
    change ¬(row.val > (24#u8).val)
    have : (24#u8).val = 24 := rfl
    omega
  refine ⟨chal, bytes1, cchal, hchal_eq, hb1_len, hb1_map, ?_⟩
  intro A cont next
  exact semantic_scalar_step_cps_eq H x s row hrow24 tag p bytes payload commitments rec
    hrec hparsed hframed chal hchal bytes1 hext cont next

private theorem stage6_scalar_step_nat (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (s : State) (row : U8) (rNat : Nat) (tagNat : Fin 256)
    (hr : row.val = rNat) (hrow : rNat ≤ 14) (htag : semanticRowTag rNat = tagNat)
    (p : Bytes) (bytes : alloc.vec.Vec U8) (payload : Slice U8) (commitments : prover.Backend Hash)
    (hlen : payload.val.length = (semanticRowSizeUsize rNat).val)
    (hpay : payload.val.map sourceByte = p)
    (h14 : rNat = 14 →
      ∃ (q : aspis_core.field.QM31) (bs : Array U8 32#usize),
        PVQM31.CanonQM31 q ∧
        aspis_core.field.wide_exact.WideExact.to_le_bytes
          { c0 := q, c1 := aspis_core.field.QM31.ZERO } = ok bs ∧
        payload.val = bs.val)
    (hfit : bytes.val.length + (5 + payload.val.length) ≤ Usize.max) :
    let z := Semantic.step x H s rNat tagNat p
    ∃ (chal : aspis_core.field.QM31) (bytes1 : alloc.vec.Vec U8),
      PVQM31.CanonQM31 chal ∧
      chal = q4ToQM31 z.value ∧
      bytes1.val.length = bytes.val.length + (5 + payload.val.length) ∧
      bytes1.val.map sourceByte = bytes.val.map sourceByte ++ framed4 tagNat p ∧
      ∀ {A : Type}
        (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
          Program Bytes State (Result A))
        (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        let tr1 : r1_wire.SemanticTranscript Hash :=
          { state := sourceState z.state, hash := H, next_row := U8.wrapping_add row 1#u8 }
        (eval H (semanticScalarStepProgram bytes
          { state := sourceState s, hash := H, next_row := row } row payload commitments cont next)).2 =
          (eval H (cont chal bytes1 tr1)).2 := by
  subst hr; subst htag
  obtain ⟨chal, bytes1, hc, heq, hl, hm, hcps⟩ :=
    stage6_scalar_step_value platform H x s row hrow p bytes payload commitments hlen hpay h14 hfit
  exact ⟨chal, bytes1, hc, heq, hl, hm, fun cont next => (hcps cont next).2⟩

/-! ## 2. Stage 6 C2 Commitment Forward Execution (`stage6_c2_commit_step`) -/

private theorem vec_index_mut_29_ok (v : alloc.vec.Vec WideLane) (hv : v.val.length = 29)
    (idx : Usize) (hidx : idx.val < 29) :
    ∃ (a : WideLane) (back : WideLane → alloc.vec.Vec WideLane),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice WideLane) v idx = ok (a, back) ∧
      ∀ w : WideLane,
        (back w).val.length = 29 ∧
        ∀ i, i < 29 → (back w).val[i]! = if i = idx.val then w else v.val[i]! := by
  have hlt : idx.val < v.slice.val.length := by change idx.val < v.val.length; omega
  have hmut : Slice.index_mut_usize v.slice idx = ok (v.val[idx.val]!, Slice.set v.slice idx) := by
    have h1 : v.slice.val[idx.val]? = some (v.slice.val[idx.val]'hlt) := List.getElem?_eq_getElem hlt
    have h2 : v.val[idx.val]! = v.slice.val[idx.val]'hlt := getElem!_pos v.val idx.val (by omega)
    simp [Slice.index_mut_usize, Slice.index_usize, h1, h2, bind_tc_eq, bind_ok]
  refine ⟨v.val[idx.val]!, fun w => { slice := Slice.set v.slice idx w }, ?_, ?_⟩
  · unfold alloc.vec.Vec.index_mut
    dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref_mut]
    unfold core.slice.index.Usize.index_mut
    rw [hmut]
    simp only [bind_tc_eq, bind_ok]
    rfl
  · intro w
    have hset_val : (Slice.set v.slice idx w).val = v.val.set idx.val w := by
      simp only [Slice.set, Slice.setAtNat, Slice.from_val]
      rfl
    have hslen : (Slice.set v.slice idx w).val.length = 29 := by
      rw [hset_val, List.length_set, hv]
    refine ⟨hslen, fun i hi => ?_⟩
    have hi_s : i < (Slice.set v.slice idx w).val.length := by omega
    have hi_v : i < v.val.length := by omega
    change (Slice.set v.slice idx w).val[i]! = _
    rw [getElem!_pos _ i hi_s]
    simp only [hset_val]
    by_cases heq : i = idx.val
    · subst heq
      simp only [List.getElem_set_self, ↓reduceIte]
    · simp only [List.getElem_set_ne (Ne.symm heq), heq, ↓reduceIte]
      exact (getElem!_pos v.val i hi_v).symm

private theorem wideExact_c2_clean (q : aspis_core.field.QM31) :
    ExtWideClean (wideExactOfQM31 q) := by
  simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
    aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]

private theorem s57EncodeC2_eq_fibre (guard2 : GuardLibraryRows2)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane) (hmsg0 : messages0.val.length = 29)
    (h1 g_arr : Array aspis_core.field.QM31 1024#usize)
    (hh1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!)
    (hg_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 g_arr.val[r]!)
    (v1_e : alloc.vec.Vec WideLane) (hv1_e_len : v1_e.val.length = 29)
    (hv1_26 : v1_e.val[26]! = wideLaneOfQM31 h1)
    (hv1_27 : v1_e.val[27]! = wideLaneOfQM31 g_arr)
    (lanes2 : alloc.vec.Vec Usize) (hlanes2_ok : host_commitment.commitment_lanes .C2 = ok (.Ok lanes2))
    (hlanes2_val : lanes2.val = c2Lanes)
    (words2 : alloc.vec.Vec host_commitment.Word) (saved2 : alloc.vec.Vec WideLane)
    (henc2_e : host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1_e) .S2
      (alloc.vec.Vec.deref lanes2) (alloc.vec.Vec.new host_commitment.Word)
      (alloc.vec.Vec.new WideLane) = ok (.Ok (), words2, saved2))
    (rr : Ready) (u : Nat) :
    fibreModelBytes (alloc.vec.Vec.deref words2) (alloc.vec.Vec.deref lanes2) u =
      s57EncodeC2 domain messages0 g_arr rr (qm31ListToQ4 h1.val) u := by
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have hq4_rt : q4ListToArray1024 (qm31ListToQ4 h1.val) = h1 :=
    q4ListToArray1024_qm31ListToQ4 (fun r hr => by
      have hc := hh1_canon r hr
      have h1024 : (1024#usize).val = 1024 := rfl
      have hlen : h1.val.length = 1024 := by simpa [h1024] using h1.property
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < h1.val.length),
        Option.getD_some] at hc ⊢
      exact hc)
  obtain ⟨a0, b0, hm0, hb0⟩ := vec_index_mut_29_ok messages0 hmsg0 26#usize (by omega)
  have hw0 : prover.write_extension a0 h1 = ok (wideLaneOfQM31 h1) :=
    write_extension_eq guard2.platform a0 h1 (canon_qm31_arr_transfer guard2.platform h1 hh1_canon)
  let m1 := b0 (wideLaneOfQM31 h1)
  have hm1_len : m1.val.length = 29 := (hb0 (wideLaneOfQM31 h1)).1
  obtain ⟨a1, b1, hm1, hb1⟩ := vec_index_mut_29_ok m1 hm1_len 27#usize (by omega)
  have hw1 : prover.write_extension a1 g_arr = ok (wideLaneOfQM31 g_arr) :=
    write_extension_eq guard2.platform a1 g_arr (canon_qm31_arr_transfer guard2.platform g_arr hg_canon)
  let v1_m := b1 (wideLaneOfQM31 g_arr)
  have hv1_m_len : v1_m.val.length = 29 := (hb1 (wideLaneOfQM31 g_arr)).1
  have hv1_m_26 : v1_m.val[26]! = wideLaneOfQM31 h1 := by
    have h1' := (hb1 (wideLaneOfQM31 g_arr)).2 26 (by omega)
    rw [h27v] at h1'; simp only [show (26 : Nat) ≠ 27 by omega, ↓reduceIte] at h1'
    have h0' := (hb0 (wideLaneOfQM31 h1)).2 26 (by omega)
    rw [h26v] at h0'; simp only [↓reduceIte] at h0'
    exact h1'.trans h0'
  have hv1_m_27 : v1_m.val[27]! = wideLaneOfQM31 g_arr := by
    have h1' := (hb1 (wideLaneOfQM31 g_arr)).2 27 (by omega)
    rw [h27v] at h1'; simp only [↓reduceIte] at h1'
    exact h1'
  have hlanes2_len_u : alloc.vec.Vec.len lanes2 = 2#usize := by
    apply UScalar.eq_of_val_eq
    change lanes2.val.length = (2#usize).val
    rw [hlanes2_val, h2v]; rfl
  have hreq_w : Stage57AllocationRequirements.tryReserveExact host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes2) := by
    rw [hlanes2_len_u]
    exact ⟨rfl, Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩)⟩
  obtain ⟨w0, hw0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_w
  have hw0_eq : w0 = alloc.vec.Vec.new host_commitment.Word := by
    have hval := guard2.tryReserveContents host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) w0 (alloc.vec.Vec.len lanes2) (.Ok ()) hw0_ok
    cases w0; congr 1; apply Slice.ext; exact hval
  subst hw0_eq
  have hreq_s : Stage57AllocationRequirements.tryReserveExact WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) (alloc.vec.Vec.len lanes2) := by
    rw [hlanes2_len_u]
    exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩))⟩
  obtain ⟨s0, hs0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_s
  have hs0_eq : s0 = alloc.vec.Vec.new WideLane := by
    have hval := guard2.tryReserveContents WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) s0 (alloc.vec.Vec.len lanes2) (.Ok ()) hs0_ok
    cases s0; congr 1; apply Slice.ext; exact hval
  subst hs0_eq
  have hdv_m : (alloc.vec.Vec.deref v1_m).val = v1_m.val := by simp [alloc.vec.Vec.deref]
  have hdv_e : (alloc.vec.Vec.deref v1_e).val = v1_e.val := by simp [alloc.vec.Vec.deref]
  have h26_eq : Slice.index_usize (alloc.vec.Vec.deref v1_m) 26#usize =
      Slice.index_usize (alloc.vec.Vec.deref v1_e) 26#usize := by
    have hlt_m : 26 < v1_m.val.length := by omega
    have hlt_e : 26 < v1_e.val.length := by omega
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hdv_m, hdv_e, h26v,
      List.getElem?_eq_getElem hlt_m, List.getElem?_eq_getElem hlt_e]
    congr 1
    rw [← getElem!_pos v1_m.val 26 hlt_m, ← getElem!_pos v1_e.val 26 hlt_e, hv1_m_26, hv1_26]
  have h27_eq : Slice.index_usize (alloc.vec.Vec.deref v1_m) 27#usize =
      Slice.index_usize (alloc.vec.Vec.deref v1_e) 27#usize := by
    have hlt_m : 27 < v1_m.val.length := by omega
    have hlt_e : 27 < v1_e.val.length := by omega
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hdv_m, hdv_e, h27v,
      List.getElem?_eq_getElem hlt_m, List.getElem?_eq_getElem hlt_e]
    congr 1
    rw [← getElem!_pos v1_m.val 27 hlt_m, ← getElem!_pos v1_e.val 27 hlt_e, hv1_m_27, hv1_27]
  have henc_agree := encode_lanes_c2_eq_of_lane_agree guard2.platform domain .S2
    (alloc.vec.Vec.deref v1_m) (alloc.vec.Vec.deref v1_e) (alloc.vec.Vec.deref lanes2)
    (by simp [alloc.vec.Vec.deref, hlanes2_val, c2Lanes]) h26_eq h27_eq
    (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.new WideLane)
  have henc2_m : host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1_m) .S2
      (alloc.vec.Vec.deref lanes2) (alloc.vec.Vec.new host_commitment.Word)
      (alloc.vec.Vec.new WideLane) = ok (.Ok (), words2, saved2) :=
    henc_agree.trans henc2_e
  unfold s57EncodeC2
  rw [hq4_rt]
  let r : Result Bytes := do
    let p0 ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      messages0 26#usize
    let a2 ← prover.write_extension p0.1 h1
    let p1 ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (p0.2 a2) 27#usize
    let a5 ← prover.write_extension p1.1 g_arr
    let v1 := p1.2 a5
    let rlanes ← host_commitment.commitment_lanes .C2
    match rlanes with
    | .Err _ => fail .panic
    | .Ok lanes =>
      let r1 ← alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes)
      let r2 ← alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
        (alloc.vec.Vec.len lanes)
      let p3 ← host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1) .S2
        (alloc.vec.Vec.deref lanes) r1.2 r2.2
      match p3.1 with
      | .Err _ => fail .panic
      | .Ok () => ok (fibreModelBytes (alloc.vec.Vec.deref p3.2.1) (alloc.vec.Vec.deref lanes) u)
  have hcomp : r = ok (fibreModelBytes (alloc.vec.Vec.deref words2) (alloc.vec.Vec.deref lanes2) u) := by
    dsimp only [r]
    rw [hm0]; simp only [bind_tc_eq, bind_ok]
    rw [hw0]; simp only [bind_tc_eq, bind_ok]
    have hm1_def : b0 (wideLaneOfQM31 h1) = m1 := rfl
    rw [hm1_def, hm1]; simp only [bind_tc_eq, bind_ok]
    rw [hw1]; simp only [bind_tc_eq, bind_ok]
    have hv1m_def : b1 (wideLaneOfQM31 g_arr) = v1_m := rfl
    rw [hv1m_def, hlanes2_ok]; simp only [bind_tc_eq, bind_ok]
    rw [hw0_ok]; simp only [bind_tc_eq, bind_ok]
    rw [hs0_ok]; simp only [bind_tc_eq, bind_ok]
    rw [henc2_m]; simp only [bind_tc_eq, bind_ok]
  have hex : ∃ bs, r = ok bs := ⟨_, hcomp⟩
  classical
  change fibreModelBytes (alloc.vec.Vec.deref words2) (alloc.vec.Vec.deref lanes2) u =
    if h : ∃ bs, r = ok bs then Classical.choose h else []
  rw [dite_eq_left hex]
  exact Result.ok_injective (hcomp.symm.trans (Classical.choose_spec hex))

theorem stage6_c2_commit_step
    (guard2 : GuardLibraryRows2)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec WideLane}
    {ready : Ready} {pad : Semantic.Padding}
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (H : Hash) (a : Nat)
    (backend1 : prover.Backend Hash)
    (hb1_hash : backend1.hash = H)
    (hb1_dom : backend1.domain = domain)
    (hb1_var : backend1.variant = .S2)
    (hb1_c2salts : backend1.c2_salts = some c2_salts)
    (hb1_mlen : backend1.messages.val.length = 29)
    (hb1_015 : ∀ i, i < 16 → ∀ r, r < 1024 →
      (backend1.messages.val[i]!).val[r]! = wideExactOfM31 ((noised_c1.c1[i]!).val[r]!))
    (hb1_1625 : ∀ j, j < 10 → ∀ r, r < 1024 →
      (backend1.messages.val[16 + j]!).val[r]! = wideExactOfM31 ((mask_only[j]!).val[r]!))
    (hb1_28 : ∀ r, r < 1024 →
      (backend1.messages.val[28]!).val[r]! = wideExactOfQM31 (d_arr.val[r]!))
    (h1 : Array aspis_core.field.QM31 1024#usize)
    (hh1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!) :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let hs := qm31ListToQ4 h1.val
    let d2 := Semantic.c2Input a ready hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready))
    let c2Root := Semantic.root x H d2 18
    ∃ (comm2 : host_commitment.Commitment) (backend2 : prover.Backend Hash),
      backend2.hash = H ∧
      backend2.domain = domain ∧
      backend2.variant = .S2 ∧
      backend2.c1 = backend1.c1 ∧
      backend2.c2 = some comm2 ∧
      backend2.messages.val.length = 29 ∧
      (∀ (l : Fin 29) (j : Fin 1024),
        wideExactEqE5 ((backend2.messages.val[l.val]!).val[j.val]!)
          (s57ColumnsModel noised_c1 mask_only d_arr g_arr hs l j)) ∧
      comm2.lanes.val = c2Lanes ∧
      comm2.words.val.length = 2 ∧
      (∀ w ∈ comm2.words.val,
        match w with
        | host_commitment.Word.Base v => v.val.length = 2 ^ 20
        | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) ∧
      (∀ u, u < 2 ^ 18 →
        fibreModelBytes (alloc.vec.Vec.deref comm2.words) (alloc.vec.Vec.deref comm2.lanes) u =
          d2.payload u) ∧
      comm2.private_salts = some c2_salts ∧
      comm2.tree.levels.val.length = 19 ∧
      (∀ lv, lv < 19 → (comm2.tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
      (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (comm2.tree.levels.val[lv]!).val[j]! =
          sourceState (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv j)) ∧
      ∀ {A : Type}
        (cont : (core.result.Result (Array U8 32#usize) r1_wire.Error) × prover.Backend Hash →
          Program Bytes State (Result A)),
        (eval H (backendCommitC2Program backend1 (Array.make 2#usize [h1, g_arr]) cont)).2 =
          (eval H (cont (.Ok (sourceState c2Root), backend2))).2 := by
  intro x hs d2 c2Root
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  have h29v : (29#usize).val = 29 := rfl
  have h1024v : (1024#usize).val = 1024 := rfl
  have hcols0 : Array.index_usize (Array.make 2#usize [h1, g_arr]) 0#usize = ok h1 := by
    simp [Array.index_usize, h0v]
  have hcols1 : Array.index_usize (Array.make 2#usize [h1, g_arr]) 1#usize = ok g_arr := by
    simp [Array.index_usize, h1v]
  obtain ⟨a0, b0, hmut0, hb0⟩ := vec_index_mut_29_ok backend1.messages hb1_mlen 26#usize (by omega)
  have hw0 : prover.write_extension a0 h1 = ok (wideLaneOfQM31 h1) :=
    write_extension_eq guard2.platform a0 h1 (canon_qm31_arr_transfer guard2.platform h1 hh1_canon)
  let m1 := b0 (wideLaneOfQM31 h1)
  have hm1_len : m1.val.length = 29 := (hb0 (wideLaneOfQM31 h1)).1
  obtain ⟨a1, b1, hmut1, hb1⟩ := vec_index_mut_29_ok m1 hm1_len 27#usize (by omega)
  have hw1 : prover.write_extension a1 g_arr = ok (wideLaneOfQM31 g_arr) :=
    write_extension_eq guard2.platform a1 g_arr (canon_qm31_arr_transfer guard2.platform g_arr hEntry.g_canon)
  let v1 := b1 (wideLaneOfQM31 g_arr)
  have hv1_len : v1.val.length = 29 := (hb1 (wideLaneOfQM31 g_arr)).1
  have hv1_dval : (alloc.vec.Vec.deref v1).val = v1.val := by simp [alloc.vec.Vec.deref]
  have hv1_dlen : (alloc.vec.Vec.deref v1).val.length = 29 := by rw [hv1_dval]; exact hv1_len
  have hv1_get : ∀ i, i < 29 →
      v1.val[i]! = if i = 27 then wideLaneOfQM31 g_arr
                   else if i = 26 then wideLaneOfQM31 h1
                   else backend1.messages.val[i]! := by
    intro i hi
    have h1' := (hb1 (wideLaneOfQM31 g_arr)).2 i hi
    rw [h27v] at h1'
    by_cases h27 : i = 27
    · subst h27; simpa using h1'
    · rw [ite_eq_right h27] at h1' ⊢
      have h0' := (hb0 (wideLaneOfQM31 h1)).2 i hi
      rw [h26v] at h0'
      exact h1'.trans h0'
  have hv1_26 : v1.val[26]! = wideLaneOfQM31 h1 := by simpa using hv1_get 26 (by omega)
  have hv1_27 : v1.val[27]! = wideLaneOfQM31 g_arr := by simpa using hv1_get 27 (by omega)
  have hlanes_ne : (Slice.len (alloc.vec.Vec.deref v1) != aspis_core.r0.opening.LANES) = false := by
    have : Slice.len (alloc.vec.Vec.deref v1) = aspis_core.r0.opening.LANES := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, aspis_core.r0.opening.LANES, hv1_dlen, h29v]
    simp [this]
  have hsalts_len : host_commitment.PrivateSalts.len c2_salts = ok 262144#usize := by
    unfold host_commitment.PrivateSalts.len
    congr 1; apply UScalar.eq_of_val_eq
    change c2_salts.val.length = (262144#usize).val
    have h262 : (262144#usize).val = 2 ^ 18 := by decide
    rw [hEntry.c2_salts_len, h262]
  have hfibre := fibre_count_eq guard2.platform
  obtain ⟨lanes2, hlanes2_ok, hlanes2_val⟩ := commitment_lanes_c2_ok guard2 hAlloc
  have hlanes2_len_u : alloc.vec.Vec.len lanes2 = 2#usize := by
    apply UScalar.eq_of_val_eq
    change lanes2.val.length = (2#usize).val
    rw [hlanes2_val, h2v]; rfl
  have hreq_w : Stage57AllocationRequirements.tryReserveExact host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes2) := by
    rw [hlanes2_len_u]; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩)⟩
  obtain ⟨w0, hw0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_w
  have hw0_eq : w0 = alloc.vec.Vec.new host_commitment.Word := by
    have hval := guard2.tryReserveContents host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) w0 (alloc.vec.Vec.len lanes2) (.Ok ()) hw0_ok
    cases w0; congr 1; apply Slice.ext; exact hval
  subst hw0_eq
  have hreq_s : Stage57AllocationRequirements.tryReserveExact WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) (alloc.vec.Vec.len lanes2) := by
    rw [hlanes2_len_u]; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩))⟩
  obtain ⟨saved0, hsaved0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_s
  have hsaved0_eq : saved0 = alloc.vec.Vec.new WideLane := by
    have hval := guard2.tryReserveContents WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) saved0 (alloc.vec.Vec.len lanes2) (.Ok ()) hsaved0_ok
    cases saved0; congr 1; apply Slice.ext; exact hval
  subst hsaved0_eq
  have hlanes2_dlen : (alloc.vec.Vec.deref lanes2).val.length = 2 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes2_val]; rfl
  have hlanes2_lt : ∀ j, j < (alloc.vec.Vec.deref lanes2).val.length →
      (alloc.vec.Vec.deref lanes2).val[j]!.val < 29 := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes2).val = c2Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes2_val]
    rw [hv] at hj ⊢
    match j with
    | 0 => simp [c2Lanes, h26v]
    | 1 => simp [c2Lanes, h27v]
    | n + 2 => simp [c2Lanes] at hj
  have hclean2 : ∀ j, j < (alloc.vec.Vec.deref lanes2).val.length →
      let l := ((alloc.vec.Vec.deref lanes2).val[j]!).val
      let arr := (alloc.vec.Vec.deref v1).val[l]!
      (l < 26 → ∀ r, r < 1024 → BaseWideClean arr.val[r]!) ∧
      (26 ≤ l → ∀ r, r < 1024 → ExtWideClean arr.val[r]!) := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes2).val = c2Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes2_val]
    have hdv1 : (alloc.vec.Vec.deref v1).val = v1.val := hv1_dval
    dsimp only; rw [hv, hdv1]
    rw [hlanes2_dlen] at hj
    match j with
    | 0 =>
      constructor
      · intro hlt; exfalso; simp [c2Lanes, h26v] at hlt
      · intro _ r hr
        have hl : (c2Lanes[0]!).val = 26 := by simp [c2Lanes, h26v]
        rw [hl, hv1_26, wideLaneOfQM31_getElem! h1 hr]
        exact wideExact_c2_clean _
    | 1 =>
      constructor
      · intro hlt; exfalso; simp [c2Lanes, h27v] at hlt
      · intro _ r hr
        have hl : (c2Lanes[1]!).val = 27 := by simp [c2Lanes, h27v]
        rw [hl, hv1_27, wideLaneOfQM31_getElem! g_arr hr]
        exact wideExact_c2_clean _
    | n + 2 => omega
  obtain ⟨words2, saved2, henc2_ok, hwords2_len, _, hwords2_shape⟩ :=
    encode_lanes_total guard2 hAlloc domain hEntry.domain_ok hdom_xy
      (alloc.vec.Vec.deref v1) hv1_dlen (alloc.vec.Vec.deref lanes2) (by omega) hlanes2_lt hclean2
      (alloc.vec.Vec.new host_commitment.Word) rfl (alloc.vec.Vec.new WideLane) rfl
  have hpay2 : ∀ u, u < 2 ^ 18 →
      fibreModelBytes (alloc.vec.Vec.deref words2) (alloc.vec.Vec.deref lanes2) u = d2.payload u :=
    fun u _ => s57EncodeC2_eq_fibre guard2 hAlloc domain hEntry.domain_ok hdom_xy messages0
      hEntry.messages0_len h1 g_arr hh1_canon hEntry.g_canon v1 hv1_len hv1_26 hv1_27
      lanes2 hlanes2_ok hlanes2_val words2 saved2 henc2_ok (restrictReady ready) u
  have hsalts2 := c2_salts_matches_model a hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready)) hEntry
  obtain ⟨initLeaves, hfilled_ok, hinit_len⟩ := heap_filled_32bytes_ok guard2.platform hAlloc
  have hwords2_dlen : 2 ≤ (alloc.vec.Vec.deref words2).val.length := by
    have h1' := hwords2_len
    simp only [alloc.vec.Vec.deref, Slice.from_val] at h1' ⊢
    rw [h1', hlanes2_val]; decide
  have hsec_lane : ∀ j, j < 2 → 26 ≤ (alloc.vec.Vec.deref lanes2).val[j]!.val := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes2).val = c2Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes2_val]
    rw [hv]
    match j with
    | 0 => simp [c2Lanes, h26v]
    | 1 => simp [c2Lanes, h27v]
    | n + 2 => omega
  have hsec_word : ∀ j, j < 2 → ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      (alloc.vec.Vec.deref words2).val[j]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length := by
    intro j hj
    obtain ⟨v, hv_eq, hv_len⟩ := (hwords2_shape j (by rw [hlanes2_dlen]; omega)).2 (hsec_lane j hj)
    exact ⟨v, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hv_eq, by omega⟩
  obtain ⟨tree2, htree2_len, htree2_llen, htree2_node, htree2_18, htree2_cps⟩ :=
    stage6_c2_tree_all_levels_cps_eq guard2.platform H x
      (alloc.vec.Vec.deref lanes2) (alloc.vec.Vec.deref words2)
      hlanes2_dlen hwords2_dlen hsec_lane hsec_word
      c2_salts d2 hpay2 hsalts2 initLeaves hinit_len
  let comm2 : host_commitment.Commitment := {
    time := .C2, lanes := lanes2, messages := saved2, words := words2,
    tree := tree2, private_salts := some c2_salts
  }
  have hroot2 : host_commitment.Commitment.root comm2 = ok (sourceState c2Root) :=
    commitment_root_of_level18 guard2.platform comm2 (sourceState c2Root) htree2_len htree2_18
  let backend2 : prover.Backend Hash := {
    backend1 with messages := v1, c2 := some comm2, c2_salts := none
  }
  have hmsg_e5 : ∀ (l : Fin 29) (j : Fin 1024),
      wideExactEqE5 ((backend2.messages.val[l.val]!).val[j.val]!)
        (s57ColumnsModel noised_c1 mask_only d_arr g_arr hs l j) := by
    intro l j
    change wideExactEqE5 ((v1.val[l.val]!).val[j.val]!) _
    rw [hv1_get l.val l.isLt]
    unfold s57ColumnsModel
    by_cases hl16 : l.val < 16
    · simp only [show l.val ≠ 27 by omega, show l.val ≠ 26 by omega, ↓reduceIte, hl16, ↓reduceDIte]
      rw [hb1_015 l.val hl16 j.val j.isLt]
      have hlen_l : (noised_c1.c1[l.val]!).val.length = 1024 := hEntry.noised_c1_len l.val hl16
      have hcn : (noised_c1.c1[l.val]!).val[j.val]!.val < 2147483647 := hEntry.noised_c1_canon l.val hl16 j.val j.isLt
      have heq := wideExactEqE5_of_m31 hcn
      rw [m31_getElem!_inst_eq (noised_c1.c1[l.val]!).val j.val (by omega)] at heq ⊢
      exact heq
    · by_cases hl26 : l.val < 26
      · simp only [show l.val ≠ 27 by omega, show l.val ≠ 26 by omega, ↓reduceIte, hl16, hl26, ↓reduceDIte]
        have h16eq : 16 + (l.val - 16) = l.val := by omega
        have hb' := hb1_1625 (l.val - 16) (by omega) j.val j.isLt
        rw [h16eq] at hb'
        rw [hb']
        have hlen_m : (mask_only[l.val - 16]!).val.length = 1024 := hEntry.mask_only_len (l.val - 16) (by omega)
        have hcm : (mask_only[l.val - 16]!).val[j.val]!.val < 2147483647 :=
          hEntry.mask_only_canon (l.val - 16) (by omega) j.val j.isLt
        have heq := wideExactEqE5_of_m31 hcm
        rw [m31_getElem!_inst_eq (mask_only[l.val - 16]!).val j.val (by omega)] at heq ⊢
        exact heq
      · by_cases h26 : l.val = 26
        · simp only [h26, show (26 : Nat) ≠ 27 by decide, show ¬ (26 : Nat) < 16 by decide,
            show ¬ (26 : Nat) < 26 by decide, ↓reduceIte, ↓reduceDIte]
          rw [wideLaneOfQM31_getElem! h1 j.isLt]
          have hget : hs.getD j.val Semantic.zero = qm31ToQ4 (h1.val[j.val]!) := by
            have hh1_len : h1.val.length = 1024 := by simpa [h1024v] using h1.property
            have hlt : j.val < (qm31ListToQ4 h1.val).length := by simp [qm31ListToQ4, hh1_len, j.isLt]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            simp only [Option.getD_some, qm31ListToQ4, List.getElem_map]
            congr 1
            exact (getElem!_pos h1.val j.val (by omega)).symm
          rw [hget, q4ToE5_qm31ToQ4]
          rw [qm31_getElem!_inst_eq guard2.platform h1 j.val j.isLt]
          exact wideExactEqE5_of_qm31 (hh1_canon j.val j.isLt)
        · by_cases h27 : l.val = 27
          · simp only [h27, ↓reduceIte, show ¬ (27 : Nat) < 16 by decide,
              show ¬ (27 : Nat) < 26 by decide, show (27 : Nat) ≠ 26 by decide, ↓reduceDIte]
            rw [wideLaneOfQM31_getElem! g_arr j.isLt]
            rw [qm31_getElem!_inst_eq guard2.platform g_arr j.val j.isLt]
            exact wideExactEqE5_of_qm31 (hEntry.g_canon j.val j.isLt)
          · have h28 : l.val = 28 := by omega
            simp only [h28, ↓reduceIte, show (28 : Nat) ≠ 27 by decide, show (28 : Nat) ≠ 26 by decide,
              show ¬ (28 : Nat) < 16 by decide, show ¬ (28 : Nat) < 26 by decide, ↓reduceDIte]
            rw [hb1_28 j.val j.isLt]
            have heq := wideExactEqE5_of_qm31 (hEntry.d_canon j.val j.isLt)
            rw [qm31_getElem!_inst_eq guard2.platform d_arr j.val j.isLt] at heq ⊢
            exact heq
  have hcomm2_words_ok : ∀ w ∈ comm2.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20 := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hj2 : j < 2 := by
      have hl : comm2.words.val.length = 2 := by rw [hwords2_len, hlanes2_dlen]
      omega
    have hpos : words2.val[j]! = comm2.words.val[j]'hj := by
      simp [comm2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    obtain ⟨v, hv_eq, hv_len⟩ := (hwords2_shape j (by rw [hlanes2_dlen]; omega)).2 (hsec_lane j hj2)
    rw [← hpos, hv_eq]; exact hv_len
  refine ⟨comm2, backend2, hb1_hash, hb1_dom, hb1_var, rfl, rfl, hv1_len, hmsg_e5,
    hlanes2_val, by rw [hwords2_len, hlanes2_dlen], hcomm2_words_ok, hpay2, rfl, htree2_len, htree2_llen, htree2_node, ?_⟩
  intro A cont
  unfold backendCommitC2Program
  rw [hmut0, result_program_ok]; dsimp only
  rw [hcols0, result_program_ok, hw0, result_program_ok]
  have hm1_def : b0 (wideLaneOfQM31 h1) = m1 := rfl
  rw [hm1_def, hmut1, result_program_ok]; dsimp only
  rw [hcols1, result_program_ok, hw1, result_program_ok]
  have hv1_def : b1 (wideLaneOfQM31 g_arr) = v1 := rfl
  rw [hv1_def, hb1_c2salts, hb1_dom, hb1_var]
  simp only [core.option.Option.take, some_or_some_eq, result_program_ok]
  unfold commitmentNewSaltedProgram
  rw [hlanes_ne]
  simp only [Bool.false_eq_true, ↓reduceIte, hsalts_len, hfibre, hlanes2_ok, hw0_ok, hsaved0_ok,
    henc2_ok, hfilled_ok, core.result.Result.map_err, result_program_ok]
  have htag_c2 : aspis_core.r0.merkle.C2_TAG = 241#u8 := by
    unfold aspis_core.r0.merkle.C2_TAG; rfl
  rw [htag_c2]
  rw [(htree2_cps _).2]
  simp only [some_or_some_eq, core.result.Result.map_err, result_program_ok]
  rw [hroot2, result_program_ok]
  simp only [backend2, comm2, hb1_dom, hb1_var]

/-! ## 3. Model-Side `semanticCode` & 13-Row Unfold Helpers (Kernel-Safe) -/

private theorem lastState3_treeCode_eq (x : Public) (H : Hash) (d1 : PModel.Input) :
    lastState3 (eval H (treeCode x d1 18)).2 =
      H (frameAddress x (.start (PModel.foldRow x H d1 18 0))) := by
  rw [treeCode_eval, lastState3_run]

private theorem semanticCode_stopped_helper (x : Public) (H : Hash) (a : Nat) (c0 : Coins)
    (store0 : Store) (ready : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (why : Semantic.HelperError)
    (hhelp : helper (Semantic.step x H semStart 0 0 []).value
      (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value = .error why) :
    (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.outcome =
      .stopped (.helper why) := by
  rw [semanticCode_eval]
  unfold semanticFrom3
  dsimp only
  rw [hhelp]

private theorem semanticCode_accepted_outcome (x : Public) (H : Hash) (a : Nat) (c0 : Coins)
    (store0 : Store) (ready : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (raw hs : List Semantic.Q)
    (hhelp : helper (Semantic.step x H semStart 0 0 []).value
      (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value = .ok raw)
    (hpad : pad raw = .ok hs) (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    let z0 := Semantic.step x H semStart 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    let d2 := Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))
    let c2Root := Semantic.root x H d2 18
    let zRows := Semantic.rows x H (Semantic.payloads c2Root (mask (restrictReady ready) hs)) 2 13 z1.state
    (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.outcome =
      .success ⟨z0.value, z1.value, zRows.values, hs, c2Root, zRows.state, zRows.nextRow⟩ := by
  rw [semanticCode_eval]
  unfold semanticFrom3
  dsimp only
  rw [hhelp]; dsimp only
  rw [hpad]; dsimp only
  rw [if_neg (not_not.mpr hlen), if_neg (not_not.mpr hsum)]

private theorem semantic_rows_step_unfold (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes)
    (row n : Nat) (s : State) :
    let z := Semantic.step x H s row (p row).1 (p row).2
    let tail := Semantic.rows x H p (row + 1) n z.state
    (Semantic.rows x H p row (n + 1) s).values = z.value :: tail.values ∧
    (Semantic.rows x H p row (n + 1) s).state = tail.state := by
  constructor
  · conv_lhs => unfold Semantic.rows
  · conv_lhs => unfold Semantic.rows

private theorem semantic_rows_zero_unfold (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes)
    (row : Nat) (s : State) :
    (Semantic.rows x H p row 0 s).values = [] ∧
    (Semantic.rows x H p row 0 s).state = s := by
  unfold Semantic.rows
  exact ⟨rfl, rfl⟩

private theorem semantic_rows_13_unfold (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes)
    (s2 : State) :
    let z2  := Semantic.step x H s2       2  (p 2).1  (p 2).2
    let z3  := Semantic.step x H z2.state 3  (p 3).1  (p 3).2
    let z4  := Semantic.step x H z3.state 4  (p 4).1  (p 4).2
    let z5  := Semantic.step x H z4.state 5  (p 5).1  (p 5).2
    let z6  := Semantic.step x H z5.state 6  (p 6).1  (p 6).2
    let z7  := Semantic.step x H z6.state 7  (p 7).1  (p 7).2
    let z8  := Semantic.step x H z7.state 8  (p 8).1  (p 8).2
    let z9  := Semantic.step x H z8.state 9  (p 9).1  (p 9).2
    let z10 := Semantic.step x H z9.state 10 (p 10).1 (p 10).2
    let z11 := Semantic.step x H z10.state 11 (p 11).1 (p 11).2
    let z12 := Semantic.step x H z11.state 12 (p 12).1 (p 12).2
    let z13 := Semantic.step x H z12.state 13 (p 13).1 (p 13).2
    let z14 := Semantic.step x H z13.state 14 (p 14).1 (p 14).2
    let r := Semantic.rows x H p 2 13 s2
    r.values = [z2.value, z3.value, z4.value, z5.value, z6.value, z7.value, z8.value,
      z9.value, z10.value, z11.value, z12.value, z13.value, z14.value] ∧
    r.state = z14.state := by
  intro z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 r
  have h2  := semantic_rows_step_unfold x H p 2  12 s2
  have h3  := semantic_rows_step_unfold x H p 3  11 z2.state
  have h4  := semantic_rows_step_unfold x H p 4  10 z3.state
  have h5  := semantic_rows_step_unfold x H p 5  9  z4.state
  have h6  := semantic_rows_step_unfold x H p 6  8  z5.state
  have h7  := semantic_rows_step_unfold x H p 7  7  z6.state
  have h8  := semantic_rows_step_unfold x H p 8  6  z7.state
  have h9  := semantic_rows_step_unfold x H p 9  5  z8.state
  have h10 := semantic_rows_step_unfold x H p 10 4  z9.state
  have h11 := semantic_rows_step_unfold x H p 11 3  z10.state
  have h12 := semantic_rows_step_unfold x H p 12 2  z11.state
  have h13 := semantic_rows_step_unfold x H p 13 1  z12.state
  have h14 := semantic_rows_step_unfold x H p 14 0  z13.state
  have h15 := semantic_rows_zero_unfold x H p 15 z14.state
  dsimp only [z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, r] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
  constructor
  · rw [h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1, h15.1]
  · rw [h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2, h10.2, h11.2, h12.2, h13.2, h14.2, h15.2]

private theorem s57_stage7_cont_eval_eq (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (backend2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (tr15 : r1_wire.SemanticTranscript Hash) (htr15 : tr15.hash = H)
    (bytes15 : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31) :
    let c : aspis_core.state_only_prefix.r0.Challenges :=
      { lambda := val4, chi := val6, theta := val12
        zc := Array.make 10#usize
          [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]
        mu := val34, eta := eta }
    (eval H (proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns (pub, c, eta, dc)
      fun p =>
        match p.1 with
        | .Err e => .done (ok (.Err e, backend2))
        | .Ok val38 =>
          buildHelperTailProgram columns .S2 backend2
            val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
            val val10 p.2.1 p.2.2 val38 (fun out => .done (ok out)))).2 =
    (do
      let (r25, val37, bytes16) ←
        host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
          tr15 bytes15 initial_claim columns (pub, c, eta, dc)
      let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
      match cf22 with
      | core.ops.control_flow.ControlFlow.Continue val38 =>
        buildHelperTail columns .S2 backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 val37 bytes16 val38
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
        ok (r26, backend2)) := by
  intro c
  have h0 :
      Aeneas.Std.bind
        (do
          let (r25, val37, bytes16) ←
            host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
              tr15 bytes15 initial_claim columns (pub, c, eta, dc)
          let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
          match cf22 with
          | core.ops.control_flow.ControlFlow.Continue val38 =>
            buildHelperTail columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              val val10 val37 bytes16 val38
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
            ok (r26, backend2))
        (fun out => (eval H (.done (ok out))).2) =
      (eval H (proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns (pub, c, eta, dc)
        fun p =>
          match p.1 with
          | .Err e => .done (ok (.Err e, backend2))
          | .Ok val38 =>
            buildHelperTailProgram columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              val val10 p.2.1 p.2.2 val38 (fun out => .done (ok out)))).2 := by
    refine (Std.bind_assoc _ _ _).trans ?_
    refine Eq.trans ?_
      (prove_sumcheck_source_program H realComposeInst tr15 htr15 bytes15 initial_claim columns
        (pub, c, eta, dc) _)
    apply effect_bind_returned_congr; rintro ⟨r25, val37, bytes16⟩ hsc
    have h37 : val37.hash = H :=
      prove_sumcheck_hash H realComposeInst tr15 htr15 bytes15 initial_claim columns
        (pub, c, eta, dc) (r25, val37, bytes16) hsc
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r25 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val38 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact build_helper_tail_source_program H columns .S2 backend2 val4 val6 val12 val14 val16
        val18 val20 val22 val24 val26 val28 val30 val32 val34 eta val val10 val37 h37 bytes16
        val38 (fun out => .done (ok out))
  have h1 : ∀ r : Aeneas.Std.Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash), Aeneas.Std.bind r (fun out => (eval H (.done (ok out))).2) = r := by
    intro r
    exact Std.bind_pure r
  rw [h1] at h0
  exact h0.symm

/-- Stage 6 → 8 balance boundary: lane 26 of `columns` is a vector `v1` whose copy-helper sum
is `some ZERO`, so the emitted `prover.is_some_zero` check of `prove_masked_with_attempt` passes. -/
def ColumnsH1Balanced (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) : Prop :=
  ∃ v1, Array.index_usize columns 26#usize = ok v1 ∧
    (do
      let o ← aspis_statement.state_only_semantic.state_only_copy_helper_sum
        (alloc.vec.Vec.deref v1)
      prover.is_some_zero o) = ok true

theorem columnsH1Balanced_of (_platform : I1.PlatformWord64)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : host_semantic.semantic_columns c1 h1 g d = ok columns)
    (hsum : aspis_statement.state_only_semantic.state_only_copy_helper_sum (Array.to_slice h1) =
      ok (some aspis_core.field.QM31.ZERO)) :
    ColumnsH1Balanced columns := by
  have hv : (columns[26]!).val = h1.val := I3.semantic_columns_h1_26 c1 h1 g d columns hcols
  have h26 : (26#usize).val = 26 := rfl
  have hlen : (26#usize).val < columns.val.length := by
    rw [columns.property, h26]; decide
  refine ⟨columns[26]!, ?_, ?_⟩
  · simp [Array.index_usize, List.getElem?_eq_getElem hlen, h26,
      getElem!_pos columns.val 26 (by simpa [h26] using hlen)]
  · have hdref : alloc.vec.Vec.deref (columns[26]!) = Array.to_slice h1 :=
      by apply Slice.ext; simpa [Array.val_to_slice, alloc.vec.Vec.deref] using hv
    rw [hdref, hsum]
    simp only [bind_tc_eq, bind_ok]
    unfold prover.is_some_zero
    simp only [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
      aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
      aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO,
      bind_tc_eq, bind_ok, beq_self_eq_true, decide_true, ↓reduceIte]

/-! ## 4. Stage 5–6 Forward Execution Outcome & Master Theorem (`stage56_exec_forward`) -/

/-- Exact 3-way outcome of Stages 5 and 6 of `host_semantic.build_with_material` relative to
the model's Stage 6 run `semRun` and joint call `jcall`:
1. `helperActivePole`: emitted helper stops with `r1_wire.Error.ActivePole`
   (`verifier.Error.Rejected`), matching `semRun.outcome = .stopped (.helper .activePole)`.
2. `helperPublicError`: emitted helper stops with `r1_wire.Error.Public`
   (`verifier.Error.Semantic`), matching `semRun.outcome = .stopped (.helper .publicError)`.
3. `accepted`: rows `0..14` succeed, `build_with_material` equals the exact Stage 7 emitted
   continuation, and ALL value properties of `Stage7Entry` hold for the concrete values returned
   in THIS run. -/
inductive Stage6ExecOutcome
    (H : Hash)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (ready : Ready)
    (semRun : Semantic.Run)
    (jcall : JointCall SRun) : Prop where
  | helperActivePole (backend1 : prover.Backend Hash) :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Err r1_wire.Error.ActivePole, backend1) →
      semRun.outcome = .stopped (.helper .activePole) →
      prover.semantic_error r1_wire.Error.ActivePole = ok verifier.Error.Rejected →
      Stage6ExecOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 ready semRun jcall
  | helperPublicError (backend1 : prover.Backend Hash) :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Err r1_wire.Error.Public, backend1) →
      semRun.outcome = .stopped (.helper .publicError) →
      prover.semantic_error r1_wire.Error.Public = ok verifier.Error.Semantic →
      Stage6ExecOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 ready semRun jcall
  | accepted
      (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
        aspis_core.field.QM31)
      (bytes15 : alloc.vec.Vec U8)
      (backend2 : prover.Backend Hash)
      (tr15 : r1_wire.SemanticTranscript Hash)
      (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
      (dc : Array aspis_core.field.QM31 1024#usize)
      (initial_claim : aspis_core.field.QM31)
      (val val10 : Array U8 32#usize)
      (semSucc : Semantic.Success) :
      (let c : aspis_core.state_only_prefix.r0.Challenges :=
         { lambda := val4, chi := val6, theta := val12
           zc := Array.make 10#usize
             [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]
           mu := val34, eta := eta }
       host_semantic.build_with_material oracleDigest realBackendCommitments
         (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
         (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
         (do
           let (r25, val37, bytes16) ←
             host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
               tr15 bytes15 initial_claim columns (I3.publicOf32 payment compiled, c, eta, dc)
           let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
           match cf22 with
           | core.ops.control_flow.ControlFlow.Continue val38 =>
             buildHelperTail columns .S2 backend2
               val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
               val val10 val37 bytes16 val38
           | core.ops.control_flow.ControlFlow.Break residual =>
             let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
               (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
             ok (r26, backend2))) →
      semRun.outcome = .success semSucc →
      (val4 = q4ToQM31 semSucc.lambda ∧
        val6 = q4ToQM31 semSucc.chi ∧
        val12 = q4ToQM31 (semSucc.later.getD 0 Semantic.zero) ∧
        (Array.make 10#usize
          [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]).val =
          ((List.range 10).map fun i => q4ToQM31 (semSucc.later.getD (i + 1) Semantic.zero)) ∧
        val34 = q4ToQM31 (semSucc.later.getD 11 Semantic.zero) ∧
        eta = q4ToQM31 (semSucc.later.getD 12 Semantic.zero)) →
      tr15 = { state := sourceState semSucc.state, hash := H, next_row := 15#u8 } →
      (let c1Root := rootData8 jcall.privateRun.events .C1
       let c2Root := rootData8 jcall.privateRun.events .C2
       let maskSum := s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) semSucc.helper
       bytes15.val.map sourceByte =
         bytes c1Root ++
         framed4 0 [] ++ framed4 0 [] ++
         ((List.range 13).flatMap fun i =>
           framed4 (semanticRowTag (2 + i)) (Semantic.payloads c2Root maskSum (2 + i)).2)) →
      (let c1Root := rootData8 jcall.privateRun.events .C1
       let c2Root := rootData8 jcall.privateRun.events .C2
       val = sourceState c1Root ∧ val10 = sourceState c2Root ∧ c2Root = semSucc.c2) →
      (∃ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
         (hv : alloc.vec.Vec aspis_core.field.QM31)
         (s4 s6 : Slice aspis_core.field.QM31)
         (h1 : Array aspis_core.field.QM31 1024#usize),
        core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest realBackendCommitments)
          (noised_c1, mask_only) = ok c1 ∧
        build_pool_v1_pair_forest_copy_helper_v1
          compiled.trace compiled.public_statement.live_snapshot.next_pair_index
          val4 val6 = ok (.Ok hv) ∧
        s4.val = hv.val ∧
        apply_pool_v1_pair_forest_h1_padding_mask_v1
          s4 (Array.to_slice h1_pad_arr) = ok (.Ok (), s6) ∧
        h1.val = s6.val ∧
        (∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!) ∧
        qm31ListToQ4 h1.val = semSucc.helper ∧
        host_semantic.semantic_columns c1 h1 g_arr d_arr = ok columns) →
      transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr = ok dc →
      (∃ (total q0 q1 s1 q2 q3 : aspis_core.field.QM31),
        host_semantic.rows_mask_sum columns = ok total ∧
        host_semantic.side_fold dc 0#usize = ok q0 ∧
        aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1 ∧
        aspis_core.field.QM31.add total q1 = ok s1 ∧
        host_semantic.side_fold dc 1#usize = ok q2 ∧
        aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3 ∧
        aspis_core.field.QM31.add s1 q3 = ok initial_claim) →
      backend2.domain = domain →
      (backend2.messages.val.length = 29 ∧
        ∀ (l : Fin 29) (j : Fin 1024),
          wideExactEqE5 ((backend2.messages.val[l.val]!).val[j.val]!)
            (s57ColumnsModel noised_c1 mask_only d_arr g_arr semSucc.helper l j)) →
      (∃ cc1, backend2.c1 = some cc1 ∧
        CommitmentValuesMatch cc1 jcall.privateRun.events .C1 c1Lanes ∧
        ∀ w ∈ cc1.words.val,
          match w with
          | host_commitment.Word.Base v => v.val.length = 2 ^ 20
          | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) →
      (∃ cc2, backend2.c2 = some cc2 ∧
        CommitmentValuesMatch cc2 jcall.privateRun.events .C2 c2Lanes ∧
        ∀ w ∈ cc2.words.val,
          match w with
          | host_commitment.Word.Base v => v.val.length = 2 ^ 20
          | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) →
      ColumnsH1Balanced columns →
      Stage6ExecOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 ready semRun jcall

/-- Kernel-safe symbolic inner proof of `stage56_exec_forward`: `c1Root`, `semStart`, `semRun`,
and `jcall` are opaque variables so the kernel never unfolds height-18 `treeCode` or `Semantic.tree`. -/
private theorem stage56_exec_forward_sym
    (guard2 : GuardLibraryRows2)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane)
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hpad_active : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet))
    (H : Hash) (a : Nat)
    (c1Root semStart : State) (semRun : Semantic.Run) (jcall : JointCall SRun)
    (hsemStart_eq : semStart = H (frameAddress (Compile.sourcePublic (I3.publicOf32 payment compiled)) (.start c1Root)))
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (comm1 : host_commitment.Commitment)
    (backend1 : prover.Backend Hash)
    (bytes0 : alloc.vec.Vec U8)
    (hc1_from : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest realBackendCommitments) (noised_c1, mask_only) = ok c1)
    (hb1_hash : backend1.hash = H)
    (hb1_dom : backend1.domain = domain)
    (hb1_var : backend1.variant = .S2)
    (hb1_c1 : backend1.c1 = some comm1)
    (hb1_c2salts : backend1.c2_salts = some c2_salts)
    (hb1_mlen : backend1.messages.val.length = 29)
    (hb1_015 : ∀ i, i < 16 → ∀ r, r < 1024 →
      (backend1.messages.val[i]!).val[r]! = wideExactOfM31 ((noised_c1.c1[i]!).val[r]!))
    (hb1_1625 : ∀ j, j < 10 → ∀ r, r < 1024 →
      (backend1.messages.val[16 + j]!).val[r]! = wideExactOfM31 ((mask_only[j]!).val[r]!))
    (hb1_28 : ∀ r, r < 1024 →
      (backend1.messages.val[28]!).val[r]! = wideExactOfQM31 (d_arr.val[r]!))
    (hcomm1_lanes : comm1.lanes.val = c1Lanes)
    (hcomm1_wlen : comm1.words.val.length = 27)
    (hcomm1_wok : ∀ w ∈ comm1.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20)
    (hcomm1_pay : ∀ u, u < 2 ^ 18 →
      fibreModelBytes (alloc.vec.Vec.deref comm1.words) (alloc.vec.Vec.deref comm1.lanes) u =
        ready.payload u)
    (hcomm1_salts : comm1.private_salts = some c1_salts)
    (hcomm1_tlen : comm1.tree.levels.val.length = 19)
    (hcomm1_tllen : ∀ lv, lv < 19 → (comm1.tree.levels.val[lv]!).val.length = 2 ^ (18 - lv))
    (hcomm1_tnode : ∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
      (comm1.tree.levels.val[lv]!).val[j]! =
        sourceState (PModel.foldRow (Compile.sourcePublic (I3.publicOf32 payment compiled)) H
          (PVSim.PreludeJoin.input a ready) lv j))
    (hbytes0_val : bytes0.val = (sourceState c1Root).val)
    (hbuild_eq :
      let fnOnceInst :=
        host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
      (eval H
        (semanticScalarStepProgram bytes0
          { state := sourceState (H (frameAddress (Compile.sourcePublic (I3.publicOf32 payment compiled)) (.start c1Root))),
            hash := H, next_row := 0#u8 } 0#u8
          (Array.to_slice (Std.Array.empty Std.U8)) backend1
          (fun val4 bytes1 val3 =>
            semanticScalarStepProgram bytes1 val3 1#u8
              (Array.to_slice (Std.Array.empty Std.U8)) backend1
              (fun val6 bytes2 val5 =>
                resultProgram (fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (val4, val6))
                  fun r6 =>
                match r6 with
                | .Err e => .done (ok (.Err e, backend1))
                | .Ok val7 =>
                  let dm := alloc.vec.Vec.deref_mut val7
                  resultProgram
                    (apply_pool_v1_pair_forest_h1_padding_mask_v1 dm.1 (Array.to_slice h1_pad_arr)) fun p7 =>
                  resultProgram
                    (core.result.Result.map_err
                      (host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                        oracleDigest fnOnceInst realBackendCommitments) p7.1 ()) fun r8 =>
                  match r8 with
                  | .Err e => .done (ok (.Err e, backend1))
                  | .Ok _ =>
                    let h1_slice := alloc.vec.Vec.deref (dm.2 p7.2)
                    resultProgram
                      (core.array.TryFromSharedArraySlice.try_from 1024#usize h1_slice :
                        Result (core.result.Result (Array aspis_core.field.QM31 1024#usize)
                          core.array.TryFromSliceError)) fun r9 =>
                    resultProgram
                      (core.result.Result.map_err
                        (host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                          oracleDigest fnOnceInst realBackendCommitments) r9 ())
                      fun (r10 : core.result.Result (Array aspis_core.field.QM31 1024#usize) r1_wire.Error) =>
                    core.result.Result.casesOn r10
                      (fun val9 =>
                      resultProgram
                        (aspis_statement.state_only_semantic.state_only_copy_helper_sum
                          (Array.to_slice val9)) fun o =>
                      resultProgram
                        (match o with
                        | none => ok false
                        | some sum =>
                          aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum
                            aspis_core.field.QM31.ZERO) fun h1_zero =>
                      if h1_zero then
                        backendCommitC2Program backend1 (Array.make 2#usize [val9, g_arr]) fun pc2 =>
                        match pc2.1 with
                        | .Err e => .done (ok (.Err e, pc2.2))
                        | .Ok val10 =>
                          buildHelperScalarsProgram fnOnceInst (I3.publicOf32 payment compiled) c1 d_arr
                            g_arr .S2 pc2.2 val4 val6 (sourceState c1Root) val10 val9 bytes2 val5
                            (fun out => .done (ok out))
                      else .done (ok (.Err r1_wire.Error.Public, backend1)))
                      (fun e => .done (ok (.Err e, backend1))))
              (fun out => .done (ok out)))
          (fun out => .done (ok out)))).2)
    (hsem_stopped : ∀ why,
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let z0 := Semantic.step x H semStart 0 0 []
      let z1 := Semantic.step x H z0.state 1 0 []
      s57HelperExact payment compiled z0.value z1.value = .error why →
      semRun.outcome = .stopped (.helper why))
    (hsem_acc : ∀ raw hs,
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let z0 := Semantic.step x H semStart 0 0 []
      let z1 := Semantic.step x H z0.state 1 0 []
      let d2 := Semantic.c2Input a ready hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready))
      let c2Root := Semantic.root x H d2 18
      let zRows := Semantic.rows x H
        (Semantic.payloads c2Root (s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) hs))
        2 13 z1.state
      s57HelperExact payment compiled z0.value z1.value = .ok raw →
      Semantic.applyPadding pad raw = .ok hs →
      hs.length = 1024 →
      Semantic.sum hs = Semantic.zero →
      semRun.outcome = .success ⟨z0.value, z1.value, zRows.values, hs, c2Root, zRows.state, zRows.nextRow⟩)
    (hdata8 : ∀ raw hs,
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let d1 := PVSim.PreludeJoin.input a ready
      let z0 := Semantic.step x H semStart 0 0 []
      let z1 := Semantic.step x H z0.state 1 0 []
      let d2 := Semantic.c2Input a ready hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready))
      let c2Root := Semantic.root x H d2 18
      s57HelperExact payment compiled z0.value z1.value = .ok raw →
      Semantic.applyPadding pad raw = .ok hs →
      hs.length = 1024 →
      Semantic.sum hs = Semantic.zero →
      (∀ u, u < 2 ^ 18 →
        leafData8 jcall.privateRun.events .C1 u =
          some (OpenedLeaf8.mk 0x71 (d1.payload u) (d1.salt u) (PModel.leafWord x H d1 u))) ∧
      (∀ lv, lv < 19 → ∀ i, i < 2 ^ (18 - lv) →
        nodeData8 jcall.privateRun.events .C1 lv i =
          some (iterNodeRow x H (PModel.leafWord x H d1) lv i)) ∧
      rootData8 jcall.privateRun.events .C1 = c1Root ∧
      (∀ u, u < 2 ^ 18 →
        leafData8 jcall.privateRun.events .C2 u =
          some (OpenedLeaf8.mk 0xf1 (d2.payload u) (d2.salt u) (PModel.leafWord x (Semantic.c2Hash H) d2 u))) ∧
      (∀ lv, lv < 19 → ∀ i, i < 2 ^ (18 - lv) →
        nodeData8 jcall.privateRun.events .C2 lv i =
          some (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv i)) ∧
      rootData8 jcall.privateRun.events .C2 = c2Root) :
    Stage6ExecOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready semRun jcall := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let d1 := PVSim.PreludeJoin.input a ready
  have hbytes0_len : bytes0.val.length = 32 := by
    rw [hbytes0_val]
    have h32 : (32#usize).val = 32 := rfl
    simpa [h32] using (sourceState c1Root).property
  have hbytes0_map : bytes0.val.map sourceByte = bytes c1Root := by
    rw [hbytes0_val]; exact sourceState_bytes c1Root
  -- Step 1: Rows 0 and 1
  have hempty_len : (Array.to_slice (Std.Array.empty Std.U8)).val.length = 0 := rfl
  have hempty_map : (Array.to_slice (Std.Array.empty Std.U8)).val.map sourceByte = [] := rfl
  let z0 := Semantic.step x H semStart 0 0 []
  let z1 := Semantic.step x H z0.state 1 0 []
  obtain ⟨val4, bytes1, hval4_c, hval4_eq, hb1_len, hb1_map, hrow0_cps⟩ :=
    stage6_scalar_step_nat guard2.platform H x semStart 0#u8 0 0 rfl (by decide) rfl [] bytes0
      (Array.to_slice (Std.Array.empty Std.U8)) backend1
      (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
      (fun h => by cases h) (by rw [hbytes0_len, hempty_len]; omega)
  obtain ⟨val6, bytes2, hval6_c, hval6_eq, hb2_len, hb2_map, hrow1_cps⟩ :=
    stage6_scalar_step_nat guard2.platform H x z0.state 1#u8 1 0 rfl (by decide) rfl [] bytes1
      (Array.to_slice (Std.Array.empty Std.U8)) backend1
      (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
      (fun h => by cases h) (by rw [hb1_len, hbytes0_len, hempty_len]; omega)
  have hbuild_row2 :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
      (eval H (resultProgram
        ((host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once (compiled, I3.publicOf32 payment compiled) (val4, val6))
        fun r6 =>
        match r6 with
        | .Err e => .done (ok (.Err e, backend1))
        | .Ok val7 =>
          let dm := alloc.vec.Vec.deref_mut val7
          resultProgram
            (apply_pool_v1_pair_forest_h1_padding_mask_v1 dm.1 (Array.to_slice h1_pad_arr)) fun p7 =>
          resultProgram
            (core.result.Result.map_err
              (host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                oracleDigest
                (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
                  oracleDigest realBackendCommitments)
                realBackendCommitments) p7.1 ()) fun r8 =>
          match r8 with
          | .Err e => .done (ok (.Err e, backend1))
          | .Ok _ =>
            let h1_slice := alloc.vec.Vec.deref (dm.2 p7.2)
            resultProgram
              (core.array.TryFromSharedArraySlice.try_from 1024#usize h1_slice :
                Result (core.result.Result (Array aspis_core.field.QM31 1024#usize)
                  core.array.TryFromSliceError)) fun r9 =>
            resultProgram
              (core.result.Result.map_err
                (host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                  oracleDigest
                  (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
                    oracleDigest realBackendCommitments)
                  realBackendCommitments) r9 ())
              fun (r10 : core.result.Result (Array aspis_core.field.QM31 1024#usize) r1_wire.Error) =>
            core.result.Result.casesOn r10
              (fun val9 =>
              resultProgram
                (aspis_statement.state_only_semantic.state_only_copy_helper_sum (Array.to_slice val9)) fun o =>
              resultProgram
                (match o with
                | none => ok false
                | some sum =>
                  aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum
                    aspis_core.field.QM31.ZERO) fun h1_zero =>
              if h1_zero then
                backendCommitC2Program backend1 (Array.make 2#usize [val9, g_arr]) fun pc2 =>
                match pc2.1 with
                | .Err e => .done (ok (.Err e, pc2.2))
                | .Ok val10 =>
                  buildHelperScalarsProgram
                    (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
                      oracleDigest realBackendCommitments)
                    (I3.publicOf32 payment compiled) c1 d_arr g_arr .S2 pc2.2 val4 val6
                    (sourceState c1Root) val10 val9 bytes2
                    { state := sourceState z1.state, hash := H, next_row := 2#u8 }
                    (fun out => .done (ok out))
              else .done (ok (.Err r1_wire.Error.Public, backend1)))
              (fun e => .done (ok (.Err e, backend1))))).2 := by
    rw [hbuild_eq]
    dsimp only
    rw [← hsemStart_eq, hrow0_cps]
    have h01 : U8.wrapping_add 0#u8 1#u8 = 1#u8 := by decide
    have h12 : U8.wrapping_add 1#u8 1#u8 = 2#u8 := by decide
    rw [h01, hrow1_cps, h12]
  -- Step 2: Helper closure call
  obtain ⟨r6, hr6_ok, hr6_acc, hr6_err⟩ :=
    closure_1_call_once_total guard2.platform guard2.toTryReserveContents reserve72
      sortTotal guard2.sortRow dedupTotal guard2.dedupRow
      payment compiled hcomp val4 val6 hval4_c hval6_c
  have hq4_val4 : qm31ToQ4 val4 = z0.value := by rw [hval4_eq, qm31ToQ4_q4ToQM31]
  have hq4_val6 : qm31ToQ4 val6 = z1.value := by rw [hval6_eq, qm31ToQ4_q4ToQM31]
  rw [hr6_ok, result_program_ok] at hbuild_row2
  cases r6 with
  | Err e =>
    rcases hr6_err e rfl with ⟨rfl, hmod_err⟩ | ⟨rfl, hmod_err⟩
    · rw [hq4_val4, hq4_val6] at hmod_err
      exact Stage6ExecOutcome.helperActivePole backend1 hbuild_row2
        (hsem_stopped .activePole hmod_err) semantic_error_active_pole
    · rw [hq4_val4, hq4_val6] at hmod_err
      exact Stage6ExecOutcome.helperPublicError backend1 hbuild_row2
        (hsem_stopped .publicError hmod_err) semantic_error_public
  | Ok val7 =>
    obtain ⟨hhelp_ok, hmod_help⟩ := hr6_acc val7 rfl
    rw [hq4_val4, hq4_val6] at hmod_help
    obtain ⟨hval7_len, hval7_canon⟩ :=
      helper_len_and_canon_of_build guard2.platform payment compiled hcomp val4 val6
        hval4_c hval6_c val7 hhelp_ok
    -- Step 3: Padding + deref + try_from 1024 + helper_sum == ZERO
    let dm := alloc.vec.Vec.deref_mut val7
    have hdm1_val : dm.1.val = val7.val := rfl
    obtain ⟨s6, hs6_ok, hs6_len, hs6_canon, hpad_eq⟩ :=
      apply_h1_padding_mask_total_and_eq guard2.platform guard2.toTryReserveContents reserve72
        sortTotal guard2.sortRow dedupTotal guard2.dedupRow
        hEntry hpad_active dm.1 (by rw [hdm1_val]; exact hval7_len)
        (by rw [hdm1_val]; exact hval7_canon)
    let h1_slice := alloc.vec.Vec.deref (dm.2 s6)
    have hs7_eq_s6 : h1_slice.val = s6.val := by
      simp only [h1_slice, dm, alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut, Slice.from_val]
      try rfl
    obtain ⟨val9, hval9_ok, hval9_val⟩ := try_from_slice_1024_ok guard2.platform h1_slice
      (by rw [hs7_eq_s6]; exact hs6_len)
    have hval9_eq_s6 : val9.val = s6.val := hval9_val.trans hs7_eq_s6
    have hval9_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 val9.val[r]! := by
      intro r hr; rw [hval9_eq_s6]; exact hs6_canon r hr
    obtain ⟨hc1_len, _⟩ := c1_merged_shape_and_canon hEntry c1 hc1_from
    obtain ⟨columns, hcols_ok⟩ := semantic_columns_total guard2.platform c1 hc1_len val9 g_arr d_arr
    obtain ⟨_, hhelper_sum_ok, hzero_true⟩ := stage6_lane_sums_and_helper_sum_ok guard2.platform
      guard2.toTryReserveContents guard2.sortRow guard2.dedupRow hcomp
      val4 val6 hval4_c hval6_c val7 hhelp_ok dm.1 hdm1_val h1_pad_arr hEntry.h1_pad_canon
      s6 hs6_ok val9 hval9_eq_s6 hval9_canon c1 g_arr d_arr columns hcols_ok
    have hsum_zero : Semantic.sum (qm31ListToQ4 val9.val) = Semantic.zero :=
      semantic_sum_zero_of_helper_sum guard2.platform val9 hval9_canon hhelper_sum_ok
    have hhs_len : (qm31ListToQ4 val9.val).length = 1024 := by
      simp [qm31ListToQ4, hval9_eq_s6, hs6_len]
    have hpad_val9 : Semantic.applyPadding pad (qm31ListToQ4 val7.val) =
        .ok (qm31ListToQ4 val9.val) := by
      rw [hval9_eq_s6]; simpa [hdm1_val] using hpad_eq
    -- Step 4: C2 commitment
    obtain ⟨comm2, backend2, hb2_hash, hb2_dom, hb2_var, hb2_c1, hb2_c2, hb2_mlen, hb2_msgs,
      hcomm2_lanes, hcomm2_wlen, hcomm2_wok, hcomm2_pay, hcomm2_salts, hcomm2_tlen, hcomm2_tllen, hcomm2_tnode,
      hc2_cps⟩ :=
      stage6_c2_commit_step guard2 hAlloc hdom_xy hEntry H a backend1 hb1_hash hb1_dom hb1_var
        hb1_c2salts hb1_mlen hb1_015 hb1_1625 hb1_28 val9 hval9_canon
    let hs := qm31ListToQ4 val9.val
    let d2 := Semantic.c2Input a ready hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready))
    let c2Root := Semantic.root x H d2 18
    -- Step 5: Columns shape, dc, mask_sum2, WideExact bytes
    obtain ⟨_, _, _, _, _, hcol_shape, hcol_canon, _⟩ :=
      stage5_columns_all_29_eq guard2.platform hst hEntry c1 val9 hval9_canon columns hc1_from hcols_ok
    have hi3_shape : I3.ColumnShape columns :=
      i3ColumnShape_of_stage5 guard2.platform columns hcol_shape hcol_canon
    obtain ⟨dc, hdc_ok, hdc_canon⟩ :=
      variant_s2_coefficients_canon guard2.platform d_arr
        (canon_qm31_arr_transfer guard2.platform d_arr hEntry.d_canon)
    obtain ⟨total, htotal⟩ := rows_mask_sum_total_ok guard2.platform columns hi3_shape
    obtain ⟨q0, hf0⟩ := side_fold_total_ok guard2.platform dc 0#usize (by decide)
    obtain ⟨q1, hm0⟩ := qm31_mul_m31_total_any q0 512#u32
    obtain ⟨s1, ha0⟩ := qm31_add_total_any total q1
    obtain ⟨q2, hf1⟩ := side_fold_total_ok guard2.platform dc 1#usize (by decide)
    obtain ⟨q3, hm1⟩ := qm31_mul_m31_total_any q2 512#u32
    obtain ⟨mask_sum2, ha1⟩ := qm31_add_total_any s1 q3
    have hms_canon : PVQM31.CanonQM31 mask_sum2 :=
      mask_sum2_canon guard2.platform columns hi3_shape dc hdc_canon
        total q0 q1 s1 q2 q3 mask_sum2 htotal hf0 hm0 ha0 hf1 hm1 ha1
    have hms_eq : qm31ToQ4 mask_sum2 = s57MaskSumOfHs noised_c1 mask_only d_arr g_arr hs :=
      stage6_mask_sum_eq_model guard2.platform noised_c1 mask_only c1 hc1_from val9 g_arr d_arr
        hval9_canon columns hcols_ok dc hdc_ok total q0 q1 s1 q2 q3 mask_sum2
        htotal hf0 hm0 ha0 hf1 hm1 ha1
    have hwe_ok : aspis_core.field.wide_exact.WideExact.from_qm31 mask_sum2 =
        ok { c0 := mask_sum2, c1 := aspis_core.field.QM31.ZERO } :=
      Pin3Con.wide_exact_from_qm31_canon mask_sum2 hms_canon
    let maskSum := s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) hs
    have hms_eq' : qm31ToQ4 mask_sum2 = maskSum := hms_eq
    have hms_c0 : mask_sum2.c0.a.val = (maskSum 0).val := by
      rw [← hms_eq']; simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hms_canon.1.1]
    have hms_c1 : mask_sum2.c0.b.val = (maskSum 1).val := by
      rw [← hms_eq']; simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hms_canon.1.2]
    have hms_c2 : mask_sum2.c1.a.val = (maskSum 2).val := by
      rw [← hms_eq']; simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hms_canon.2.1]
    have hms_c3 : mask_sum2.c1.b.val = (maskSum 3).val := by
      rw [← hms_eq']; simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hms_canon.2.2]
    obtain ⟨weBytes, hwe_bytes_ok, hwe_bytes_map⟩ :=
      wide_exact_to_le_bytes_qm31 guard2.platform
        { c0 := mask_sum2, c1 := aspis_core.field.QM31.ZERO } maskSum
        hms_c0 hms_c1 hms_c2 hms_c3 rfl
    -- Step 6: Semantic rows 2..14
    let payFn := Semantic.payloads c2Root maskSum
    let z2  := Semantic.step x H z1.state  2  (payFn 2).1  (payFn 2).2
    let z3  := Semantic.step x H z2.state  3  (payFn 3).1  (payFn 3).2
    let z4  := Semantic.step x H z3.state  4  (payFn 4).1  (payFn 4).2
    let z5  := Semantic.step x H z4.state  5  (payFn 5).1  (payFn 5).2
    let z6  := Semantic.step x H z5.state  6  (payFn 6).1  (payFn 6).2
    let z7  := Semantic.step x H z6.state  7  (payFn 7).1  (payFn 7).2
    let z8  := Semantic.step x H z7.state  8  (payFn 8).1  (payFn 8).2
    let z9  := Semantic.step x H z8.state  9  (payFn 9).1  (payFn 9).2
    let z10 := Semantic.step x H z9.state  10 (payFn 10).1 (payFn 10).2
    let z11 := Semantic.step x H z10.state 11 (payFn 11).1 (payFn 11).2
    let z12 := Semantic.step x H z11.state 12 (payFn 12).1 (payFn 12).2
    let z13 := Semantic.step x H z12.state 13 (payFn 13).1 (payFn 13).2
    let z14 := Semantic.step x H z13.state 14 (payFn 14).1 (payFn 14).2
    have hsc2_len : (Array.to_slice (sourceState c2Root)).val.length = 32 := by
      have h32 : (32#usize).val = 32 := rfl
      simpa [Array.to_slice, h32] using (sourceState c2Root).property
    have hsc2_map : (Array.to_slice (sourceState c2Root)).val.map sourceByte = bytes c2Root := by
      simpa [Array.to_slice] using sourceState_bytes c2Root
    have hwe_len : (Array.to_slice weBytes).val.length = 32 := by
      have h32 : (32#usize).val = 32 := rfl
      simpa [Array.to_slice, h32] using weBytes.property
    have hwe_map : (Array.to_slice weBytes).val.map sourceByte = Semantic.wide maskSum := by
      simpa [Array.to_slice] using hwe_bytes_map
    obtain ⟨val12, bytes3, _, hv12_eq, hb3_len, hb3_map, hrow2_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z1.state 2#u8 2 (payFn 2).1 rfl (by decide) rfl (payFn 2).2 bytes2
        (Array.to_slice (sourceState c2Root)) backend2
        (by simp [hsc2_len, semanticRowSizeUsize, show (32#usize).val = 32 from rfl]) hsc2_map
        (fun h => by cases h) (by rw [hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val14, bytes4, _, hv14_eq, hb4_len, hb4_map, hrow3_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z2.state 3#u8 3 (payFn 3).1 rfl (by decide) rfl (payFn 3).2 bytes3
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val16, bytes5, _, hv16_eq, hb5_len, hb5_map, hrow4_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z3.state 4#u8 4 (payFn 4).1 rfl (by decide) rfl (payFn 4).2 bytes4
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val18, bytes6, _, hv18_eq, hb6_len, hb6_map, hrow5_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z4.state 5#u8 5 (payFn 5).1 rfl (by decide) rfl (payFn 5).2 bytes5
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val20, bytes7, _, hv20_eq, hb7_len, hb7_map, hrow6_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z5.state 6#u8 6 (payFn 6).1 rfl (by decide) rfl (payFn 6).2 bytes6
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val22, bytes8, _, hv22_eq, hb8_len, hb8_map, hrow7_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z6.state 7#u8 7 (payFn 7).1 rfl (by decide) rfl (payFn 7).2 bytes7
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val24, bytes9, _, hv24_eq, hb9_len, hb9_map, hrow8_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z7.state 8#u8 8 (payFn 8).1 rfl (by decide) rfl (payFn 8).2 bytes8
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val26, bytes10, _, hv26_eq, hb10_len, hb10_map, hrow9_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z8.state 9#u8 9 (payFn 9).1 rfl (by decide) rfl (payFn 9).2 bytes9
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val28, bytes11, _, hv28_eq, hb11_len, hb11_map, hrow10_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z9.state 10#u8 10 (payFn 10).1 rfl (by decide) rfl (payFn 10).2 bytes10
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val30, bytes12, _, hv30_eq, hb12_len, hb12_map, hrow11_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z10.state 11#u8 11 (payFn 11).1 rfl (by decide) rfl (payFn 11).2 bytes11
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb11_len, hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val32, bytes13, _, hv32_eq, hb13_len, hb13_map, hrow12_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z11.state 12#u8 12 (payFn 12).1 rfl (by decide) rfl (payFn 12).2 bytes12
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb12_len, hb11_len, hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val34, bytes14, _, hv34_eq, hb14_len, hb14_map, hrow13_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z12.state 13#u8 13 (payFn 13).1 rfl (by decide) rfl (payFn 13).2 bytes13
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb13_len, hb12_len, hb11_len, hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨eta, bytes15, _, heta_eq, _, hb15_map, hrow14_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z13.state 14#u8 14 (payFn 14).1 rfl (by decide) rfl (payFn 14).2 bytes14
        (Array.to_slice weBytes) backend2
        (by simp [hwe_len, semanticRowSizeUsize, show (32#usize).val = 32 from rfl]) hwe_map
        (fun _ => ⟨mask_sum2, weBytes, hms_canon, hwe_bytes_ok, by simp [Array.to_slice]⟩)
        (by rw [hb14_len, hb13_len, hb12_len, hb11_len, hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len, hwe_len]; omega)
    -- Step 7: Lower `hbuild_row2` to Stage 7 continuation
    let tr15 : r1_wire.SemanticTranscript Hash :=
      { state := sourceState z14.state, hash := H, next_row := 15#u8 }
    have hbuild_s7 :
        host_semantic.build_with_material oracleDigest realBackendCommitments
          (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
          (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        (do
          let c : aspis_core.state_only_prefix.r0.Challenges :=
            { lambda := val4, chi := val6, theta := val12
              zc := Array.make 10#usize
                [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]
              mu := val34, eta := eta }
          let (r25, val37, bytes16) ←
            host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
              tr15 bytes15 mask_sum2 columns (I3.publicOf32 payment compiled, c, eta, dc)
          let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
          match cf22 with
          | core.ops.control_flow.ControlFlow.Continue val38 =>
            buildHelperTail columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              (sourceState c1Root) (sourceState c2Root) val37 bytes16 val38
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
            ok (r26, backend2)) := by
      rw [hbuild_row2]
      dsimp only
      rw [hs6_ok, result_program_ok]
      simp only [core.result.Result.map_err, result_program_ok]
      rw [hval9_ok, result_program_ok]
      simp only [core.result.Result.map_err, result_program_ok]
      rw [hhelper_sum_ok, result_program_ok]
      dsimp only
      rw [hzero_true, result_program_ok]
      simp only [↓reduceIte]
      rw [hc2_cps]
      dsimp only
      unfold buildHelperScalarsProgram
      have ha23 : U8.wrapping_add 2#u8 1#u8 = 3#u8 := by decide
      have ha34 : U8.wrapping_add 3#u8 1#u8 = 4#u8 := by decide
      have ha45 : U8.wrapping_add 4#u8 1#u8 = 5#u8 := by decide
      have ha56 : U8.wrapping_add 5#u8 1#u8 = 6#u8 := by decide
      have ha67 : U8.wrapping_add 6#u8 1#u8 = 7#u8 := by decide
      have ha78 : U8.wrapping_add 7#u8 1#u8 = 8#u8 := by decide
      have ha89 : U8.wrapping_add 8#u8 1#u8 = 9#u8 := by decide
      have ha910 : U8.wrapping_add 9#u8 1#u8 = 10#u8 := by decide
      have ha1011 : U8.wrapping_add 10#u8 1#u8 = 11#u8 := by decide
      have ha1112 : U8.wrapping_add 11#u8 1#u8 = 12#u8 := by decide
      have ha1213 : U8.wrapping_add 12#u8 1#u8 = 13#u8 := by decide
      have ha1314 : U8.wrapping_add 13#u8 1#u8 = 14#u8 := by decide
      have ha1415 : U8.wrapping_add 14#u8 1#u8 = 15#u8 := by decide
      rw [hrow2_cps, ha23, hrow3_cps, ha34, hrow4_cps, ha45, hrow5_cps, ha56,
          hrow6_cps, ha67, hrow7_cps, ha78, hrow8_cps, ha89, hrow9_cps, ha910,
          hrow10_cps, ha1011, hrow11_cps, ha1112, hrow12_cps, ha1213, hrow13_cps, ha1314]
      unfold buildHelperSumcheckProgram
      rw [hcols_ok, result_program_ok, hdc_ok, result_program_ok, htotal, result_program_ok,
          hf0, result_program_ok, hm0, result_program_ok, ha0, result_program_ok,
          hf1, result_program_ok, hm1, result_program_ok, ha1, result_program_ok,
          hwe_ok, result_program_ok, hwe_bytes_ok, result_program_ok,
          hrow14_cps, ha1415]
      exact s57_stage7_cont_eval_eq H (I3.publicOf32 payment compiled) columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        (sourceState c1Root) (sourceState c2Root) tr15 rfl bytes15 mask_sum2
    -- Step 8: Model outcome, `jcall` C1/C2 data8 readback, and `Stage7Entry` fields
    let zRows := Semantic.rows x H payFn 2 13 z1.state
    let semSucc : Semantic.Success :=
      ⟨z0.value, z1.value, zRows.values, hs, c2Root, zRows.state, zRows.nextRow⟩
    have hsem_ok : semRun.outcome = .success semSucc :=
      hsem_acc (qm31ListToQ4 val7.val) hs hmod_help hpad_val9 hhs_len hsum_zero
    have hrows13 := semantic_rows_13_unfold x H payFn z1.state
    have hchal_all :
        val4 = q4ToQM31 semSucc.lambda ∧
        val6 = q4ToQM31 semSucc.chi ∧
        val12 = q4ToQM31 (semSucc.later.getD 0 Semantic.zero) ∧
        (Array.make 10#usize [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]).val =
          ((List.range 10).map fun i => q4ToQM31 (semSucc.later.getD (i + 1) Semantic.zero)) ∧
        val34 = q4ToQM31 (semSucc.later.getD 11 Semantic.zero) ∧
        eta = q4ToQM31 (semSucc.later.getD 12 Semantic.zero) := by
      have hlat : semSucc.later = [z2.value, z3.value, z4.value, z5.value, z6.value, z7.value,
          z8.value, z9.value, z10.value, z11.value, z12.value, z13.value, z14.value] := hrows13.1
      refine ⟨hval4_eq, hval6_eq, ?_, ?_, ?_, ?_⟩
      · rw [hlat]; exact hv12_eq
      · rw [hlat]
        change [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32] = _
        have hr10 : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
        rw [hr10]
        simp only [List.map_cons, List.map_nil, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hv14_eq, hv16_eq, hv18_eq, hv20_eq, hv22_eq, hv24_eq, hv26_eq, hv28_eq, hv30_eq, hv32_eq]
      · rw [hlat]; exact hv34_eq
      · rw [hlat]; exact heta_eq
    have htr15_eq : tr15 = { state := sourceState semSucc.state, hash := H, next_row := 15#u8 } := by
      show ({ state := sourceState z14.state, hash := H, next_row := 15#u8 } :
        r1_wire.SemanticTranscript Hash) = _
      have hst_eq : semSucc.state = z14.state := hrows13.2
      rw [hst_eq]
    obtain ⟨hleaf1_d8, hnode1_d8, hroot1_d8, hleaf2_d8, hnode2_d8, hroot2_d8⟩ :=
      hdata8 (qm31ListToQ4 val7.val) hs hmod_help hpad_val9 hhs_len hsum_zero
    have hbytes15_eq :
        bytes15.val.map sourceByte =
          bytes c1Root ++
          framed4 0 [] ++ framed4 0 [] ++
          ((List.range 13).flatMap fun i =>
            framed4 (semanticRowTag (2 + i)) (Semantic.payloads c2Root maskSum (2 + i)).2) := by
      have hr13 : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
      rw [hr13]
      rw [hb15_map, hb14_map, hb13_map, hb12_map, hb11_map, hb10_map, hb9_map, hb8_map,
          hb7_map, hb6_map, hb5_map, hb4_map, hb3_map, hb2_map, hb1_map, hbytes0_map]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
        payFn, semanticRowTag, Semantic.payloads, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false]
    have hc1_match : CommitmentValuesMatch comm1 jcall.privateRun.events .C1 c1Lanes :=
      commitment_values_match_of_all_levels comm1 jcall.privateRun.events .C1 c1Lanes c1_salts
        (fun lv j => PModel.foldRow x H d1 lv j)
        hcomm1_lanes (by simpa [c1Lanes] using hcomm1_wlen)
        (fun u hu => by rw [hcomm1_pay u hu, hleaf1_d8 u hu]; rfl)
        hcomm1_salts hEntry.c1_salts_len
        (fun u hu => by rw [hleaf1_d8 u hu]; exact hEntry.c1_salts_eq u hu)
        hcomm1_tlen hcomm1_tllen hcomm1_tnode
        (fun lv hlv i hi => by
          rw [hnode1_d8 lv hlv i hi]
          exact (foldRow_eq_iterNodeRow_c1 x H d1 lv i).symm)
    have hc2_match : CommitmentValuesMatch comm2 jcall.privateRun.events .C2 c2Lanes :=
      commitment_values_match_of_all_levels comm2 jcall.privateRun.events .C2 c2Lanes c2_salts
        (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2))
        hcomm2_lanes (by simpa [c2Lanes] using hcomm2_wlen)
        (fun u hu => by rw [hcomm2_pay u hu, hleaf2_d8 u hu]; rfl)
        hcomm2_salts hEntry.c2_salts_len
        (fun u hu => by rw [hleaf2_d8 u hu]; exact hEntry.c2_salts_eq u hu)
        hcomm2_tlen hcomm2_tllen hcomm2_tnode
        (fun lv hlv i hi => by rw [hnode2_d8 lv hlv i hi]; rfl)
    refine Stage6ExecOutcome.accepted
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      bytes15 backend2 tr15 columns dc mask_sum2 (sourceState c1Root) (sourceState c2Root) semSucc
      hbuild_s7 hsem_ok hchal_all htr15_eq ?_ ?_ ?_ hdc_ok ?_ hb2_dom ⟨hb2_mlen, hb2_msgs⟩
      ⟨comm1, by rw [hb2_c1, hb1_c1], hc1_match, hcomm1_wok⟩
      ⟨comm2, hb2_c2, hc2_match, hcomm2_wok⟩
      (columnsH1Balanced_of guard2.platform c1 val9 g_arr d_arr columns hcols_ok hhelper_sum_ok)
    · dsimp only; rw [hroot1_d8, hroot2_d8]; exact hbytes15_eq
    · dsimp only; rw [hroot1_d8, hroot2_d8]; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨c1, val7, dm.1, s6, val9, hc1_from, hhelp_ok, hdm1_val, hs6_ok, hval9_eq_s6,
        hval9_canon, rfl, hcols_ok⟩
    · exact ⟨total, q0, q1, s1, q2, q3, htotal, hf0, hm0, ha0, hf1, hm1, ha1⟩

attribute [local irreducible] eval call3 lastState3 semanticScalarStepProgram
  buildHelperScalarsProgram backendCommitC2Program s57HelperExact s57EncodeC2 s57MaskSum in
/-- Master Stages 5–6 forward execution theorem: from `Stage5EntryRelation`, library rows,
`NativeAllocationSuccess Stage57AllocationRequirements`, `CompileReturn32`, and `CompilationStorage`,
runs `host_semantic.build_with_material` forward through all of Stage 5 and Stage 6 and delivers
either a matched Stage 6 helper refusal or the complete accepted Stage 6 → Stage 7 value handoff. -/
theorem stage56_exec_forward
    -- [Class 1: Adopted 64-bit Rust stdlib rows]
    (guard2 : GuardLibraryRows2)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    -- [Class 2: Monomorphic Rust stdlib rows]
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    -- [Class 3: Finite Stage 5–6 allocation requirements]
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    -- [Class 4: Payment compilation]
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    -- [Class 5: Stage 4 → 5 values & partner-proved facts]
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane)
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hpad_active : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet))
    (H H_call : Hash) (a : Nat) (c0 : Coins) (store0 : Store) (hist0 : History)
    (pre : List ExtraFrame) :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let prior := pre.map EEvent.read ++
      tree1.events.map (fun e => .structured (relocate pre.length e))
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        (s57HelperExact payment compiled) (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    let jcall := call3 x hist0 H_call pre.length semRun
    Stage6ExecOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready semRun jcall := by
  dsimp only
  obtain ⟨c1, comm1, backend1, bytes0, hc1_from, hb1_hash, hb1_dom, hb1_var, hb1_c1, _,
    hb1_c2salts, hb1_mlen, hb1_015, hb1_1625, hb1_28, hcomm1_lanes, hcomm1_wlen, hcomm1_wok, hcomm1_pay,
    hcomm1_salts, hcomm1_tlen, hcomm1_tllen, hcomm1_tnode, hbytes0_val, hbuild_eq⟩ :=
    stage5_exec_forward guard2.platform guard2 hAlloc payment compiled hcomp
      noised_c1 mask_only d_arr g_arr h1_pad_arr c1_salts c2_salts domain hdom_xy messages0
      ready pad hEntry H a
  dsimp only at hcomm1_tnode hbytes0_val hbuild_eq
  exact stage56_exec_forward_sym guard2 reserve72 sortTotal dedupTotal
    hAlloc payment compiled hcomp hst noised_c1 mask_only d_arr g_arr h1_pad_arr c1_salts c2_salts
    domain hdom_xy messages0 ready pad hEntry hpad_active H a
    (PModel.foldRow (Compile.sourcePublic (I3.publicOf32 payment compiled)) H (PVSim.PreludeJoin.input a ready) 18 0)
    (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
    (eval H (semanticCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) a c0 store0 ready
      (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      (s57HelperExact payment compiled) (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr)
      (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    (call3 (Compile.sourcePublic (I3.publicOf32 payment compiled)) hist0 H_call pre.length
      (eval H (semanticCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) a c0 store0 ready
        (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
        (pre.map EEvent.read ++ (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2.events.map
          (fun e => .structured (relocate pre.length e)))
        (s57HelperExact payment compiled) (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2)
    (lastState3_treeCode_eq (Compile.sourcePublic (I3.publicOf32 payment compiled)) H (PVSim.PreludeJoin.input a ready))
    c1 comm1 backend1 bytes0 hc1_from hb1_hash hb1_dom hb1_var hb1_c1 hb1_c2salts hb1_mlen
    hb1_015 hb1_1625 hb1_28 hcomm1_lanes hcomm1_wlen hcomm1_wok hcomm1_pay hcomm1_salts hcomm1_tlen
    hcomm1_tllen hcomm1_tnode hbytes0_val hbuild_eq
    (fun why h => semanticCode_stopped_helper (Compile.sourcePublic (I3.publicOf32 payment compiled)) H a c0 store0 ready
      (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      (s57HelperExact payment compiled) (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr) (s57MaskSum noised_c1 mask_only d_arr g_arr) why h)
    (fun raw hs h1 h2 h3 h4 => semanticCode_accepted_outcome (Compile.sourcePublic (I3.publicOf32 payment compiled)) H a c0 store0 ready
      (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      (s57HelperExact payment compiled) (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr) (s57MaskSum noised_c1 mask_only d_arr g_arr)
      raw hs h1 h2 h3 h4)
    (fun raw hs h1 h2 h3 h4 => jcall_c1_c2_data8_gen (Compile.sourcePublic (I3.publicOf32 payment compiled)) H H_call a c0 store0 hist0 ready pre
      (s57HelperExact payment compiled) (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr) (s57MaskSum noised_c1 mask_only d_arr g_arr)
      raw hs h1 h2 h3 h4)

#print axioms stage6_scalar_step_value
#print axioms stage6_c2_commit_step
#print axioms stage56_exec_forward

end PTOP.R2L.S57
end
