import R2LS8BatchFold
import R2LGuardsRaw
import PlatformWord

/-!
# Stage 8 `opening_coefficients`, `eval_message`, and `opening_claim_bytes` (`R2LS8OpeningCoeffs`)

Proves exact value-level equalities for Stage 8's opening prefix (`p27`):
1. `opening_coefficients_spec`: `prover.opening_coefficients .S2 messages` permutes each lane
   by `PTOP.ProtocolRecords.s2Row` (matching `g.order` / `coefficient g.order`).
2. `basis_values_wide_spec`: `aspis_core.r0.basis.values 512 ... x` computes
   `PTOP.ProtocolRecords.lineBasis i (absWide x)` for every `i < 512`.
3. `eval_message_wide_spec`: `aspis_core.r0.encoder.eval_message ... coeffs z1` computes
   `PTOP.ProtocolRecords.circleEval (absWide ∘ coeffs) (absWide z1.x) (absWide z1.y)`.
4. `opening_claim_bytes_spec`: `prover.opening_claim_bytes coeffs z1` equals `encodeE23 y1Model`
   (`p27`).
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.X8 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited WideRow :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. `prover.opening_coefficients` Exact Value Specification -/

private theorem variant_s2_coefficients_spec (platform : I1.PlatformWord64)
    (rows : WideRow) :
    ∃ res : WideRow,
      transport.Variant.coefficients
        aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy .S2 rows = ok res ∧
      ∀ j : Fin 1024, res.val[j.val]! = rows.val[(PTOP.ProtocolRecords.s2Row j).val]! := by
  have h1024 : (1024#usize).val = 1024 := rfl
  unfold transport.Variant.coefficients
  have hspec := core.array.from_fn.spec 1024#usize
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy)
    (rows, transport.Variant.S2)
    (fun _ g => g = (rows, transport.Variant.S2))
    (fun i v => ∀ hi : i < 1024, v = rows.val[(PTOP.ProtocolRecords.s2Row ⟨i, hi⟩).val]!)
    rfl
    (by
      intro i g hi hg
      subst hg
      have hi1024 : i.val < 1024 := by simpa [h1024] using hi
      obtain ⟨row, hrow, rowEq⟩ := PVSim.SourceGuard.source_row platform i
      have hrow_lt : row.val < 1024 := by rw [rowEq]; exact PVSim.SourceGuard.rowPerm_bound _
      have hlen : row.val < rows.val.length := by rw [rows.property, h1024]; exact hrow_lt
      obtain ⟨v, hv, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec rows row (by simpa [Array.length] using hlen))
      show WP.spec (do
        let r' ← transport.Variant.row transport.Variant.S2 i
        let v' ← rows.index_usize r'
        ok (v', (rows, transport.Variant.S2))) _
      simp only [hrow, hv, bind_tc_eq, bind_ok]
      refine (WP.spec_ok _).mpr ⟨fun hi' => ?_, rfl⟩
      rw [hval, ← getElem!_pos rows.val row.val hlen]
      have hs2 : row.val = (PTOP.ProtocolRecords.s2Row ⟨i.val, hi'⟩).val := by
        simpa [PTOP.ProtocolRecords.s2Row, PVSim.SourceGuard.rowPerm, Nat.mul_comm] using rowEq
      rw [hs2])
  obtain ⟨arr, harr, hpred⟩ := wp_ok_of_spec_x8 hspec
  refine ⟨arr, harr, fun j => ?_⟩
  have hlen : j.val < arr.val.length := by
    have hp : arr.val.length = (1024#usize).val := arr.property
    omega
  rw [getElem!_pos arr.val j.val hlen]
  exact hpred j.val hlen j.isLt

private theorem opening_coefficients_loop_spec (platform : I1.PlatformWord64)
    (messages : Slice WideRow) (hmsg : messages.val.length = 29) :
    ∀ (k : Nat) (coeffs : alloc.vec.Vec WideRow) (lane : Usize),
      lane.val + k = 29 →
      coeffs.val.length = lane.val →
      (∀ (l : Fin 29) (j : Fin 1024), l.val < lane.val →
        (coeffs.val[l.val]!).val[j.val]! =
          (messages.val[l.val]!).val[(PTOP.ProtocolRecords.s2Row j).val]!) →
      ∃ out, prover.opening_coefficients_loop .S2 messages coeffs lane = ok out ∧
        out.val.length = 29 ∧
        (∀ (l : Fin 29) (j : Fin 1024),
          (out.val[l.val]!).val[j.val]! =
            (messages.val[l.val]!).val[(PTOP.ProtocolRecords.s2Row j).val]!) := by
  intro k
  induction k with
  | zero =>
    intro coeffs lane hlk hlen hinv
    unfold prover.opening_coefficients_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (lane < Slice.len messages) := by
      intro h; change lane.val < messages.val.length at h; omega
    have hbody : prover.opening_coefficients_loop.body .S2 messages coeffs lane = ok (.done coeffs) := by
      unfold prover.opening_coefficients_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    exact ⟨coeffs, rfl, by omega, fun l j => hinv l j (by omega)⟩
  | succ k ih =>
    intro coeffs lane hlk hlen hinv
    have hl_lt : lane.val < 29 := by omega
    have hlt : lane < Slice.len messages := by change lane.val < messages.val.length; omega
    have hidx : Slice.index_usize messages lane = ok messages.val[lane.val]! := by
      have hl : lane.val < messages.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec messages lane hl)
      rw [hx, hval, ← getElem!_pos messages.val lane.val hl]
    obtain ⟨c, hc, hc_eq⟩ := variant_s2_coefficients_spec platform messages.val[lane.val]!
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
    have hpush_sp := alloc.vec.Vec.push_spec coeffs c
      (by change coeffs.val.length < Usize.max; omega)
    obtain ⟨coeffs1, hcoeffs1, hcoeffs1_val⟩ := I2.spec_to_ok29 hpush_sp
    have hl1v : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_one_x8 platform lane (by omega)
    have hbody : prover.opening_coefficients_loop.body .S2 messages coeffs lane =
        ok (.cont (coeffs1, Usize.wrapping_add lane 1#usize)) := by
      unfold prover.opening_coefficients_loop.body
      simp only [hlt, ↓reduceIte, hidx, hc, hcoeffs1, lift, bind_tc_eq, bind_ok]
    unfold prover.opening_coefficients_loop
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih coeffs1 (Usize.wrapping_add lane 1#usize) (by omega)
      (by rw [hcoeffs1_val, List.length_append]; simp [hlen, hl1v])
    intro l j hl
    rw [hl1v] at hl
    by_cases hle : l.val = lane.val
    · have hget : coeffs1.val[l.val]! = c := by
        rw [hcoeffs1_val, hle, getElem!_pos _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
        simp [hlen]
      rw [hget, hc_eq j, hle]
    · have hllt : l.val < lane.val := by omega
      have hget : coeffs1.val[l.val]! = coeffs.val[l.val]! := by
        rw [hcoeffs1_val, getElem!_pos _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left (by omega), ← getElem!_pos coeffs.val l.val (by omega)]
      rw [hget]; exact hinv l j hllt

theorem opening_coefficients_spec (platform : I1.PlatformWord64)
    (messages : Slice WideRow) (hmsg : messages.val.length = 29) :
    ∃ out, prover.opening_coefficients .S2 messages = ok out ∧
      out.val.length = 29 ∧
      (∀ (l : Fin 29) (j : Fin 1024),
        (out.val[l.val]!).val[j.val]! =
          (messages.val[l.val]!).val[(PTOP.ProtocolRecords.s2Row j).val]!) := by
  unfold prover.opening_coefficients
  have h0v : (0#usize).val = 0 := rfl
  exact opening_coefficients_loop_spec platform messages hmsg 29
    (alloc.vec.Vec.with_capacity WideRow (Slice.len messages)) 0#usize
    (by omega) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])
    (fun _ _ h => by omega)

/-! ## 2. `aspis_core.r0.basis.values` Exact Value Specification (`lineBasis`) -/

private theorem basis_double_wide_spec (x : aspis_core.field.wide_exact.WideExact)
    (hx : CanonWide x) :
    ∃ y, aspis_core.r0.basis.double
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField x = ok y ∧
      CanonWide y ∧ absWide y = 2 * absWide x * absWide x - 1 := by
  obtain ⟨sq, hsq, csq, esq⟩ := wide_mul_spec x x hx hx
  obtain ⟨dbl, hdbl, cdbl, edbl⟩ := wide_add_spec sq sq csq csq
  obtain ⟨res, hres, cres, eres⟩ := wide_sub_spec dbl aspis_core.field.wide_exact.WideExact.ONE cdbl canonWide_one
  refine ⟨res, ?_, cres, ?_⟩
  · unfold aspis_core.r0.basis.double
    simp only [aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul,
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.add,
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.sub,
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ONE,
      hsq, hdbl, hres, bind_tc_eq, bind_ok]
  · rw [eres, edbl, esq, absWide_one]; ring

private theorem circleDouble_step (b : Nat) (x : FieldInstance54.WideE) :
    2 * PTOP.R2L.C.circleDouble b x * PTOP.R2L.C.circleDouble b x - 1 =
      PTOP.R2L.C.circleDouble b (2 * x * x - 1) := by
  have h1 : PTOP.R2L.C.circleDouble (b + 1) x =
      2 * PTOP.R2L.C.circleDouble b x * PTOP.R2L.C.circleDouble b x - 1 := by
    rw [PTOP.R2L.C.circleDouble_add, PTOP.R2L.C.circleDouble_one]
  have h2 : PTOP.R2L.C.circleDouble (1 + b) x =
      PTOP.R2L.C.circleDouble b (2 * x * x - 1) := by
    rw [PTOP.R2L.C.circleDouble_add, PTOP.R2L.C.circleDouble_one]
  rw [← h1, ← h2, Nat.add_comm]

private theorem lineBasis_add_pow2 (b : Nat) :
    ∀ (j : Nat) (_ : j < 2 ^ b) (x : FieldInstance54.WideE),
      PTOP.ProtocolRecords.lineBasis (j + 2 ^ b) x =
        PTOP.ProtocolRecords.lineBasis j x * PTOP.R2L.C.circleDouble b x := by
  induction b with
  | zero =>
    intro j hj x
    have hj0 : j = 0 := by omega
    subst hj0
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    simp only [Nat.zero_add, pow_zero, one_ne_zero, ↓reduceIte, Nat.one_mod, Nat.div_eq_of_lt (by omega : 1 < 2)]
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    conv_rhs => unfold PTOP.ProtocolRecords.lineBasis
    simp [PTOP.R2L.C.circleDouble]
  | succ b ih =>
    intro j hj x
    have hpos : j + 2 ^ (b + 1) ≠ 0 := by positivity
    have hmod : (j + 2 ^ (b + 1)) % 2 = j % 2 := by rw [pow_succ]; omega
    have hdiv : (j + 2 ^ (b + 1)) / 2 = j / 2 + 2 ^ b := by rw [pow_succ]; omega
    have hjdiv : j / 2 < 2 ^ b := by rw [pow_succ] at hj; omega
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    rw [if_neg hpos, hmod, hdiv, ih (j / 2) hjdiv (2 * x * x - 1)]
    have hcd : PTOP.R2L.C.circleDouble (b + 1) x =
        PTOP.R2L.C.circleDouble b (2 * x * x - 1) := by
      rw [Nat.add_comm, PTOP.R2L.C.circleDouble_add, PTOP.R2L.C.circleDouble_one]
    rw [hcd]
    by_cases hj0 : j = 0
    · subst hj0
      conv_rhs => unfold PTOP.ProtocolRecords.lineBasis
      simp [PTOP.ProtocolRecords.lineBasis]
    · conv_rhs => unfold PTOP.ProtocolRecords.lineBasis
      rw [if_neg hj0, ← mul_assoc]

abbrev BasisArr := Array aspis_core.field.wide_exact.WideExact 512#usize

private theorem basis_values_inner_spec (platform : I1.PlatformWord64)
    (x0 : FieldInstance54.WideE) (b : Nat) (hb : b < 9)
    (width : Usize) (hw : width.val = 2 ^ b)
    (factor : aspis_core.field.wide_exact.WideExact)
    (hf_c : CanonWide factor) (hf_e : absWide factor = PTOP.R2L.C.circleDouble b x0) :
    ∀ (k : Nat) (s : Usize) (out : BasisArr),
      s.val + k = 2 ^ b →
      (∀ i : Nat, i < 2 ^ b + s.val →
        CanonWide out.val[i]! ∧ absWide out.val[i]! = PTOP.ProtocolRecords.lineBasis i x0) →
      ∃ out', aspis_core.r0.basis.values_loop0_loop0
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        { start := s, «end» := width } out width factor = ok out' ∧
        (∀ i : Nat, i < 2 ^ (b + 1) →
          CanonWide out'.val[i]! ∧ absWide out'.val[i]! = PTOP.ProtocolRecords.lineBasis i x0) := by
  intro k
  induction k with
  | zero =>
    intro s out hsk hinv
    unfold aspis_core.r0.basis.values_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 s width (by omega)
    have hbody : aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        width factor { start := s, «end» := width } out = ok (.done out) := by
      unfold aspis_core.r0.basis.values_loop0_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody, bind_ok]
    exact ⟨out, rfl, fun i hi => hinv i (by rw [pow_succ] at hi; omega)⟩
  | succ k ih =>
    intro s out hsk hinv
    have h512 : (512#usize).val = 512 := rfl
    have hpow_le : 2 ^ b ≤ 256 := by
      have : 2 ^ b ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hs_lt : s.val < 2 ^ b := by omega
    have hnext := range_next_usize_stage8 platform s width (by omega)
    have ht : Array.index_usize out s = ok out.val[s.val]! := by
      have hl : s.val < out.val.length := by rw [out.property, h512]; omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec out s (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos out.val s.val hl]
    have hinv_s := hinv s.val (by omega)
    obtain ⟨t1, ht1, ct1, et1⟩ := wide_mul_spec out.val[s.val]! factor hinv_s.1 hf_c
    have hi_val : (Usize.wrapping_add width s).val = 2 ^ b + s.val := by
      rw [PlatformWord.usize_wrapping_add_val width s (by omega), hw]
    have ha_upd : Array.update out (Usize.wrapping_add width s) t1 =
        ok (out.set (Usize.wrapping_add width s) t1) := by
      have hl : (Usize.wrapping_add width s).val < out.val.length := by rw [out.property, h512, hi_val]; omega
      obtain ⟨a, ha, ha_eq⟩ := I2.spec_to_ok29
        (Array.update_spec out (Usize.wrapping_add width s) t1 (by simpa [Array.length] using hl))
      rw [ha, ha_eq]
    let out1 := out.set (Usize.wrapping_add width s) t1
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hbody : aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        width factor { start := s, «end» := width } out =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := width }, out1)) := by
      unfold aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul
      simp only [hnext, lift, bind_ok]
      show (do let t ← out.index_usize s; let t1' ← t.mul factor; let a ← out.update (width.wrapping_add s) t1'
               ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := width } : core.ops.range.Range Usize), a))) = _
      simp only [ht, ht1, ha_upd, bind_tc_eq, bind_ok]
      rfl
    unfold aspis_core.r0.basis.values_loop0_loop0
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    have hout1_val : out1.val = out.val.set (2 ^ b + s.val) t1 := by
      simpa [out1, hi_val] using Array.set_val_eq out (Usize.wrapping_add width s) t1
    have hout_len : out.val.length = 512 := by rw [out.property, h512]
    have hout1_len : (out.val.set (2 ^ b + s.val) t1).length = 512 := by rw [List.length_set, hout_len]
    apply ih (Usize.wrapping_add s 1#usize) out1 (by omega)
    intro i hi
    rw [hs1v] at hi
    by_cases hie : i = 2 ^ b + s.val
    · subst hie
      have hget : out1.val[2 ^ b + s.val]! = t1 := by
        rw [hout1_val, getElem!_pos _ _ (by omega), List.getElem_set_self (by omega)]
      rw [hget]
      refine ⟨ct1, ?_⟩
      rw [et1, hinv_s.2, hf_e, Nat.add_comm (2 ^ b) s.val]
      exact (lineBasis_add_pow2 b s.val hs_lt x0).symm
    · have hne : 2 ^ b + s.val ≠ i := fun h => hie h.symm
      have hget : out1.val[i]! = out.val[i]! := by
        rw [hout1_val, getElem!_pos _ _ (by omega), List.getElem_set_ne hne (by omega),
            ← getElem!_pos out.val i (by omega)]
      rw [hget]; exact hinv i (by omega)

private theorem basis_values_outer_spec (platform : I1.PlatformWord64)
    (x0 : FieldInstance54.WideE) :
    ∀ (rem_b b : Nat) (out : BasisArr) (width : Usize)
      (factor : aspis_core.field.wide_exact.WideExact),
      b + rem_b = 9 →
      width.val = 2 ^ b →
      CanonWide factor →
      absWide factor = PTOP.R2L.C.circleDouble b x0 →
      (∀ i : Nat, i < 2 ^ b →
        CanonWide out.val[i]! ∧ absWide out.val[i]! = PTOP.ProtocolRecords.lineBasis i x0) →
      ∃ out', aspis_core.r0.basis.values_loop0
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        out width factor = ok out' ∧
        (∀ i : Fin 512,
          CanonWide out'.val[i.val]! ∧ absWide out'.val[i.val]! = PTOP.ProtocolRecords.lineBasis i.val x0) := by
  intro rem_b
  induction rem_b with
  | zero =>
    intro b out width factor hbr hw _ _ hinv
    have hb9 : b = 9 := by omega
    have hw512 : width.val = 512 := by rw [hw, hb9]; decide
    have h512 : (512#usize).val = 512 := rfl
    unfold aspis_core.r0.basis.values_loop0
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (width < 512#usize) := by intro h; change width.val < (512#usize).val at h; omega
    have hbody : aspis_core.r0.basis.values_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        out width factor = ok (.done out) := by
      unfold aspis_core.r0.basis.values_loop0.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    exact ⟨out, rfl, fun i => hinv i.val (by rw [hb9]; exact i.isLt)⟩
  | succ rem_b ih =>
    intro b out width factor hbr hw hf_c hf_e hinv
    have h512 : (512#usize).val = 512 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h0v : (0#usize).val = 0 := rfl
    have hb_lt : b < 9 := by omega
    have hpow_le : 2 ^ b ≤ 256 := by
      have : 2 ^ b ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlt : width < 512#usize := by change width.val < (512#usize).val; omega
    have hrem_val : (Usize.wrapping_sub 512#usize width).val = 512 - width.val := by
      rw [PlatformWord.usize_wrapping_sub_val 512#usize width (by rw [h512]; omega), h512]
    have hmin : core.cmp.impls.OrdUsize.min width (Usize.wrapping_sub 512#usize width) = width := by
      unfold core.cmp.impls.OrdUsize.min
      have hnot_lt : ¬ (Usize.wrapping_sub 512#usize width < width) := by
        intro h; change (Usize.wrapping_sub 512#usize width).val < width.val at h; omega
      simp [hnot_lt]
    obtain ⟨out1, hout1, hinv1⟩ :=
      basis_values_inner_spec platform x0 b hb_lt width hw factor hf_c hf_e (2 ^ b) 0#usize out
        (by omega) (fun i hi => hinv i (by omega))
    obtain ⟨factor1, hfactor1, cf1, ef1⟩ := basis_double_wide_spec factor hf_c
    have hw2 : (Usize.wrapping_mul width 2#usize).val = 2 ^ (b + 1) := by
      rw [PlatformWord.usize_wrapping_mul_val width 2#usize (by rw [h2v]; omega), h2v, hw, pow_succ]
    have hbody : aspis_core.r0.basis.values_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        out width factor = ok (.cont (out1, Usize.wrapping_mul width 2#usize, factor1)) := by
      unfold aspis_core.r0.basis.values_loop0.body
      simp only [hlt, ↓reduceIte, hmin, hout1, hfactor1, lift, bind_ok]
    unfold aspis_core.r0.basis.values_loop0
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih (b + 1) out1 (Usize.wrapping_mul width 2#usize) factor1 (by omega) hw2 cf1
    · rw [ef1, hf_e, ← PTOP.R2L.C.circleDouble_one, ← PTOP.R2L.C.circleDouble_add]
    · exact hinv1

private theorem array_repeat_get_eq' {α : Type} [Inhabited α] (n : Usize) (a : α)
    (i : Nat) (hi : i < n.val) :
    (Array.repeat n a).val[i]! = a := by
  have hval : (Array.repeat n a).val = List.replicate n.val a := by simp [Array.repeat]
  rw [hval, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi), List.getElem_replicate]

theorem basis_values_wide_spec (platform : I1.PlatformWord64)
    (x : aspis_core.field.wide_exact.WideExact) (hx : CanonWide x) :
    ∃ basis : BasisArr,
      aspis_core.r0.basis.values 512#usize
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField x = ok basis ∧
      ∀ i : Fin 512,
        CanonWide basis.val[i.val]! ∧
        absWide basis.val[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absWide x) := by
  have h512 : (512#usize).val = 512 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h0v : (0#usize).val = 0 := rfl
  unfold aspis_core.r0.basis.values
  simp only [aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ONE, bind_ok]
  exact basis_values_outer_spec platform (absWide x) 9 0
    (Array.repeat 512#usize aspis_core.field.wide_exact.WideExact.ONE) 1#usize x (by omega)
    (by simp [h1v]) hx (by simp [PTOP.R2L.C.circleDouble])
    (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rw [array_repeat_get_eq' 512#usize aspis_core.field.wide_exact.WideExact.ONE 0 (by rw [h512]; omega)]
      exact ⟨canonWide_one, by rw [absWide_one]; unfold PTOP.ProtocolRecords.lineBasis; simp⟩)

#print axioms opening_coefficients_spec
#print axioms basis_values_wide_spec

end PTOP.R2L.S8
end
