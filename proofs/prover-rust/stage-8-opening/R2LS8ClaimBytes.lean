import R2LS8EvalMessage
import R2LS8GuardsBridge
import PlatformWord

/-!
# Stage 8 `prover.opening_claim_bytes` Exact Value Spec (`R2LS8ClaimBytes`)

Proves:
1. `opening_claim_bytes_spec`: `prover.opening_claim_bytes coefficients z1` returns `928` bytes
   equal to `PTOP.ComposeArithmetic23P.encodeE23` of the 29 `circleEval` claims.
2. `w8_y1_eq_model`: from `Stage7To8Values`, `w8.y1` equals `encodeE23` of the 29 model
   `circleEval` claims on `(columnsModel l (s2Row ·))` at `m5.z1`, with length `< 2^32`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.Causal PVSim.Round23 PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8 PTOP.QuickPin3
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
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩

private theorem vec_extend_u8_ok (out : alloc.vec.Vec U8) (s : Slice U8)
    (hfit : out.val.length + s.val.length ≤ Usize.max) :
    ∃ out1 : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s = ok out1 ∧
      out1.val = out.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice
  have hfit' : out.length + s.length ≤ Usize.max := hfit
  simp only [hfit', ↓reduceDIte]
  obtain ⟨l, hl, hv, _⟩ := I2.spec_to_ok29
    (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone) (by intro x _; rfl))
  rw [hl, bind_tc_ok]
  exact ⟨_, rfl, by simp [hv]⟩

private theorem opening_claim_bytes_loop_spec (platform : I1.PlatformWord64)
    (coeffs : Slice WideRow) (hlen : coeffs.val.length = 29)
    (cVals : Fin 29 → Fin (4 * 256) → FieldInstance54.WideE)
    (hc_c : ∀ (l : Fin 29) (j : Fin 1024), CanonWide (coeffs.val[l.val]!).val[j.val]!)
    (hc_e : ∀ (l : Fin 29) (j : Fin 1024), absWide (coeffs.val[l.val]!).val[j.val]! = cVals l j)
    (pt : aspis_core.r0.domain.Point aspis_core.field.wide_exact.WideExact)
    (hx_c : CanonWide pt.x) (hy_c : CanonWide pt.y) :
    let v : Vector5 29 := fun l =>
      FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.circleEval (n := 256) (cVals l) (absWide pt.x) (absWide pt.y))
    ∀ (k : Nat) (bytes : alloc.vec.Vec U8) (lane : Usize),
      lane.val + k = 29 →
      bytes.val.length = 32 * lane.val →
      bytes.val.map sourceByte =
        ((List.finRange 29).take lane.val).flatMap (fun l =>
          (List.finRange 8).flatMap (fun m => PVSim.Prelude.le (v l m).val 4)) →
      ∃ out, prover.opening_claim_bytes_loop coeffs pt bytes lane = ok out ∧
        out.val.length = 32 * 29 ∧
        out.val.map sourceByte = (PTOP.ComposeArithmetic23P.encodeE23 v).1 := by
  intro v k
  induction k with
  | zero =>
    intro bytes lane hlk hblen hbmap
    have hnot : ¬ (lane < Slice.len coeffs) := by
      intro h; change lane.val < coeffs.val.length at h; omega
    have hbody : prover.opening_claim_bytes_loop.body coeffs pt bytes lane = ok (.done bytes) := by
      unfold prover.opening_claim_bytes_loop.body; simp only [hnot, ↓reduceIte]
    unfold prover.opening_claim_bytes_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    refine ⟨bytes, rfl, by omega, ?_⟩
    rw [hbmap, show lane.val = 29 by omega,
        List.take_of_length_le (by simp)]
    rfl
  | succ k ih =>
    intro bytes lane hlk hblen hbmap
    have hlt_nat : lane.val < 29 := by omega
    have hlt : lane < Slice.len coeffs := by
      change lane.val < coeffs.val.length; omega
    let lFin : Fin 29 := ⟨lane.val, hlt_nat⟩
    have ha : Slice.index_usize coeffs lane = ok coeffs.val[lane.val]! := by
      have hl : lane.val < coeffs.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec coeffs lane (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos coeffs.val lane.val hl]
    obtain ⟨val, hval, cval, eval⟩ :=
      eval_message_wide_spec platform coeffs.val[lane.val]! (cVals lFin)
        (hc_c lFin) (hc_e lFin) pt hx_c hy_c
    have hw_eq : wideExactEqE5 val (v lFin) := by
      apply wideExactEqE5_of_absWide_eq_ext54 cval
      dsimp only [v]
      rw [eval, FieldInstanceVb.ext54.apply_symm_apply]
    obtain ⟨a1, ha1, ha1_map⟩ := wide_to_le_bytes_eq_encodeE23 platform val (v lFin) hw_eq
    have h32 : (Array.to_slice a1).val.length = 32 := by
      simpa [Array.to_slice] using a1.property.trans (show (32#usize).val = 32 from rfl)
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
    have hext_cap : bytes.val.length + (Array.to_slice a1).val.length ≤ Usize.max := by
      rw [h32]; omega
    obtain ⟨bytes1, hbytes1, hbytes1_val⟩ := vec_extend_u8_ok bytes (Array.to_slice a1) hext_cap
    have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_one_x8 platform lane (by omega)
    have htake_succ : (List.finRange 29).take (lane.val + 1) =
        (List.finRange 29).take lane.val ++ [lFin] := by
      rw [List.take_succ_eq_append_getElem (by simp [hlt_nat])]
      simp [List.getElem_finRange, lFin]
    have hb1_map : bytes1.val.map sourceByte =
        ((List.finRange 29).take (Usize.wrapping_add lane 1#usize).val).flatMap (fun l =>
          (List.finRange 8).flatMap (fun m => PVSim.Prelude.le (v l m).val 4)) := by
      rw [hlane1, htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ← hbmap, hbytes1_val, List.map_append]
      congr 1
      have h1 : (PTOP.ComposeArithmetic23P.encodeE23 (fun _ : Fin 1 => v lFin)).1 =
          (List.finRange 8).flatMap (fun m => PVSim.Prelude.le (v lFin m).val 4) := by
        simp only [PTOP.ComposeArithmetic23P.encodeE23, show List.finRange 1 = [0] from rfl,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simpa [Array.to_slice, h1] using ha1_map
    have hbody : prover.opening_claim_bytes_loop.body coeffs pt bytes lane =
        ok (.cont (bytes1, Usize.wrapping_add lane 1#usize)) := by
      unfold prover.opening_claim_bytes_loop.body
      simp only [hlt, ↓reduceIte, ha, hval, ha1, hbytes1, lift, bind_tc_eq, bind_ok]
    unfold prover.opening_claim_bytes_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact ih bytes1 (Usize.wrapping_add lane 1#usize) (by omega)
      (by rw [hbytes1_val, List.length_append, h32, hlane1]; omega)
      hb1_map

theorem opening_claim_bytes_spec (platform : I1.PlatformWord64)
    (coeffs : Slice WideRow) (hlen : coeffs.val.length = 29)
    (cVals : Fin 29 → Fin (4 * 256) → FieldInstance54.WideE)
    (hc_c : ∀ (l : Fin 29) (j : Fin 1024), CanonWide (coeffs.val[l.val]!).val[j.val]!)
    (hc_e : ∀ (l : Fin 29) (j : Fin 1024), absWide (coeffs.val[l.val]!).val[j.val]! = cVals l j)
    (pt : aspis_core.r0.domain.Point aspis_core.field.wide_exact.WideExact)
    (hx_c : CanonWide pt.x) (hy_c : CanonWide pt.y) :
    ∃ out, prover.opening_claim_bytes coeffs pt = ok out ∧
      out.val.length = 32 * 29 ∧
      out.val.map sourceByte = (PTOP.ComposeArithmetic23P.encodeE23 (fun l : Fin 29 =>
        FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.circleEval (n := 256)
          (cVals l) (absWide pt.x) (absWide pt.y)))).1 := by
  unfold prover.opening_claim_bytes
  simp only [lift, bind_tc_eq, bind_ok]
  have h0v : (0#usize).val = 0 := rfl
  exact opening_claim_bytes_loop_spec platform coeffs hlen cVals hc_c hc_e pt hx_c hy_c
    29 (alloc.vec.Vec.with_capacity U8
      (Usize.wrapping_mul aspis_core.field.wide_exact.WideExact.BYTE_LEN (Slice.len coeffs))) 0#usize
    (by omega) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])

/-- From `Stage7To8Values`, the Stage 8 prefix witness's `w8.y1` equals the exact model `p27`
payload (`encodeE23` of the 29 `circleEval` claims on the S2-reordered columns at `m5.z1`). -/
theorem w8_y1_eq_model (platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (H : Hash)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (w8 : Stage8PrefixWitness H backend built reserved context) :
    let cVals : Fin 29 → Fin (4 * 256) → FieldInstance54.WideE :=
      fun l j => FieldInstanceVb.ext54 (columnsModel l (PTOP.ProtocolRecords.s2Row j))
    w8.y1.val.length = 32 * 29 ∧
    w8.y1.val.map sourceByte = (PTOP.ComposeArithmetic23P.encodeE23 (fun l : Fin 29 =>
      FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.circleEval (n := 256)
        (cVals l)
        (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (s8Rep54 m5.z1.1))
        (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (s8Rep54 m5.z1.2))))).1 := by
  dsimp only
  have h1v : (1#usize).val = 1 := rfl
  have hzlen : built.z.val.length = 2 :=
    built.z.property.trans (show (2#usize).val = 2 from rfl)
  obtain ⟨coeffs', hcoeffs', hclen', hc_entry⟩ :=
    opening_coefficients_spec platform (alloc.vec.Vec.deref backend.messages)
      (by simpa [alloc.vec.Vec.deref] using hI.messages_len)
  have hcoeffs_eq : w8.coefficients = coeffs' := by
    simpa using w8.hcoeffs.symm.trans hcoeffs'
  have hscp_ok : Array.index_usize built.z 1#usize = ok built.z.val[1]! := by
    have hl : (1#usize).val < built.z.val.length := by omega
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
      (Array.index_usize_spec built.z 1#usize (by simp [Array.length, hl]))
    rw [hx, hval, ← getElem!_pos built.z.val _ hl, h1v]
  have hscp_eq : w8.scp = built.z.val[1]! := by
    simpa using w8.hscp.symm.trans hscp_ok
  have hzx_c : CanonQM31 w8.scp.x := by rw [hscp_eq]; exact canonQM31_of_qm31EqQ4 hI.z1_eq.1
  have hzy_c : CanonQM31 w8.scp.y := by rw [hscp_eq]; exact canonQM31_of_qm31EqQ4 hI.z1_eq.2
  obtain ⟨we', hwe', cwe', ewe'⟩ := wide_from_qm31_spec w8.scp.x hzx_c
  obtain ⟨we1', hwe1', cwe1', ewe1'⟩ := wide_from_qm31_spec w8.scp.y hzy_c
  have hwe_eq : w8.we = we' := by simpa using w8.hwe.symm.trans hwe'
  have hwe1_eq : w8.we1 = we1' := by simpa using w8.hwe1.symm.trans hwe1'
  have hderef_val : ∀ {α : Type} (v : alloc.vec.Vec α), (alloc.vec.Vec.deref v).val = v.val := by
    intro α v; simp [alloc.vec.Vec.deref]
  have hc_c : ∀ (l : Fin 29) (j : Fin 1024), CanonWide ((alloc.vec.Vec.deref w8.coefficients).val[l.val]!).val[j.val]! := by
    intro l j
    rw [hcoeffs_eq, hderef_val, hc_entry l j, hderef_val]
    exact canonWide_of_wideExactEqE5 (hI.messages_eq l (PTOP.ProtocolRecords.s2Row j))
  have hc_e : ∀ (l : Fin 29) (j : Fin 1024),
      absWide ((alloc.vec.Vec.deref w8.coefficients).val[l.val]!).val[j.val]! =
        FieldInstanceVb.ext54 (columnsModel l (PTOP.ProtocolRecords.s2Row j)) := by
    intro l j
    rw [hcoeffs_eq, hderef_val, hc_entry l j, hderef_val]
    exact absWide_eq_ext54_of_wideExactEqE5 (hI.messages_eq l (PTOP.ProtocolRecords.s2Row j))
  obtain ⟨y1', hy1', hy1_len, hy1_map⟩ :=
    opening_claim_bytes_spec platform (alloc.vec.Vec.deref w8.coefficients)
      (by rw [hcoeffs_eq, hderef_val]; exact hclen')
      (fun l j => FieldInstanceVb.ext54 (columnsModel l (PTOP.ProtocolRecords.s2Row j)))
      hc_c hc_e { x := w8.we, y := w8.we1 }
      (by rw [hwe_eq]; exact cwe') (by rw [hwe1_eq]; exact cwe1')
  have hy1_eq : w8.y1 = y1' := by simpa using w8.hy1.symm.trans hy1'
  have hwx : absWide w8.we = algebraMap FieldInstance54.QM31 FieldInstance54.WideE (s8Rep54 m5.z1.1) := by
    rw [hwe_eq, ewe', hscp_eq, absQ_eq_rep54_of_qm31EqQ4 hI.z1_eq.1]
  have hwy : absWide w8.we1 = algebraMap FieldInstance54.QM31 FieldInstance54.WideE (s8Rep54 m5.z1.2) := by
    rw [hwe1_eq, ewe1', hscp_eq, absQ_eq_rep54_of_qm31EqQ4 hI.z1_eq.2]
  rw [hwx, hwy] at hy1_map
  rw [hy1_eq]
  exact ⟨hy1_len, hy1_map⟩

#print axioms w8_y1_eq_model

end PTOP.R2L.S8
end
