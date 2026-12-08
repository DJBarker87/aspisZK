import R2LGlueC1WriteCols
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.R2L.S57 PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords
open PTOP.EarlyRows PTOP.TraceModelP PTOP.TracePhysP PTOP.TracePhysLayoutP PTOP.ComposeArithmetic18P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.LateRowsPivot PTOP.LinkModel PTOP.LinkModelPivot PVSim PVSim.Causal PVSim.Prelude PVSim.Semantic

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

local instance : Inhabited host_commitment.Word :=
  ⟨.Base (alloc.vec.Vec.new _)⟩

local instance : Inhabited host_semantic.Column :=
  ⟨.Base (Array.repeat 1024#usize aspis_core.field.M31.ZERO)⟩

/-! ## 1. `encode_lanes` Value Alignment -/

theorem encode_lanes_loop_val (platform : I1.PlatformWord64)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (dom : host_commitment.EncodingDomain) (hdom : DomainValuesOk dom)
    (msgs : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsgs_len : msgs.val.length = 29)
    (lanes : Slice Usize)
    (hlanes_val : lanes.val = [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize,
      7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize,
      14#usize, 15#usize, 16#usize, 17#usize, 18#usize, 19#usize,
      20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize, 28#usize])
    (hmsgs_base_c : ∀ l, l < 26 → ∀ r, r < 1024 → CanonM31 ((msgs.val[l]!).val[r]!).c0.c0.a)
    (hmsgs_ext_c : ∀ r, r < 1024 → PVQM31.CanonQM31 ((msgs.val[28]!).val[r]!).c0) :
    ∀ (k : Nat) (words : alloc.vec.Vec host_commitment.Word)
      (saved : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (j : Usize) (wordsOut : alloc.vec.Vec host_commitment.Word)
      (savedOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)),
      j.val + k = 27 → words.val.length = j.val →
      (∀ t, t < j.val →
        (t < 26 → ∃ w, words.val[t]! = .Base w ∧ w.val.length = 2 ^ 20 ∧
          ∀ u, u < 2 ^ 18 → ∀ s : Fin 4, CanonM31 w.val[4 * u + s.val]! ∧
            FieldInstanceVb.embed (PVQM31.absM31 w.val[4 * u + s.val]!) =
              circleEval (fun i : Fin (4 * 256) =>
                FieldInstanceVb.embed (PVQM31.absM31 ((msgs.val[t]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0.c0.a))
                (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2) ∧
        (t = 26 → ∃ w, words.val[t]! = .Secure w ∧ w.val.length = 2 ^ 20 ∧
          ∀ u, u < 2 ^ 18 → ∀ s : Fin 4, PVQM31.CanonQM31 w.val[4 * u + s.val]! ∧
            PVQM31.absQM31 w.val[4 * u + s.val]! =
              circleEval (fun i : Fin (4 * 256) =>
                PVQM31.absQM31 ((msgs.val[28]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
                (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2)) →
      host_commitment.encode_lanes_loop dom msgs .S2 lanes words saved j = ok (.Ok (), wordsOut, savedOut) →
      wordsOut.val.length = 27 ∧
      ∀ t, t < 27 →
        (t < 26 → ∃ w, wordsOut.val[t]! = .Base w ∧ w.val.length = 2 ^ 20 ∧
          ∀ u, u < 2 ^ 18 → ∀ s : Fin 4, CanonM31 w.val[4 * u + s.val]! ∧
            FieldInstanceVb.embed (PVQM31.absM31 w.val[4 * u + s.val]!) =
              circleEval (fun i : Fin (4 * 256) =>
                FieldInstanceVb.embed (PVQM31.absM31 ((msgs.val[t]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0.c0.a))
                (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2) ∧
        (t = 26 → ∃ w, wordsOut.val[t]! = .Secure w ∧ w.val.length = 2 ^ 20 ∧
          ∀ u, u < 2 ^ 18 → ∀ s : Fin 4, PVQM31.CanonQM31 w.val[4 * u + s.val]! ∧
            PVQM31.absQM31 w.val[4 * u + s.val]! =
              circleEval (fun i : Fin (4 * 256) =>
                PVQM31.absQM31 ((msgs.val[28]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
                (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2) := by
  intro k
  have h26v : (26#usize).val = 26 := rfl
  have hlanes_len : lanes.val.length = 27 := by rw [hlanes_val]; rfl
  have hlane_at : ∀ t, t < 27 → (lanes.val[t]!).val = if t < 26 then t else 28 := by
    intro t ht
    rw [hlanes_val]
    match t, ht with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
    | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
    | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ =>
      simp [PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val]
    | _ + 27, ht => omega
  induction k with
  | zero =>
    intro words saved j wordsOut savedOut hj hwlen hpre hloop
    unfold host_commitment.encode_lanes_loop at hloop; rw [loop] at hloop
    unfold host_commitment.encode_lanes_loop.body at hloop
    have hnot : ¬ (j < Slice.len lanes) := by change ¬ (j.val < lanes.val.length); omega
    simp only [ite_eq_right hnot, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨_, rfl, rfl⟩
    exact ⟨by omega, fun t ht => hpre t (by omega)⟩
  | succ m ih =>
    intro words saved j wordsOut savedOut hj hwlen hpre hloop
    unfold host_commitment.encode_lanes_loop at hloop; rw [loop] at hloop
    obtain ⟨cf0, hbody, hcont⟩ := I1.bind_returns _ _ _ hloop
    unfold host_commitment.encode_lanes_loop.body at hbody
    have hlt : j < Slice.len lanes := by change j.val < lanes.val.length; omega
    simp only [ite_eq_left hlt] at hbody
    have hidx_l : Slice.index_usize lanes j = ok lanes.val[j.val]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega), getElem!_pos lanes.val j.val (by omega)]
    have hlv : (lanes.val[j.val]!).val = if j.val < 26 then j.val else 28 := hlane_at j.val (by omega)
    have hidx_m : Slice.index_usize msgs lanes.val[j.val]! = ok msgs.val[(lanes.val[j.val]!).val]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by split at hlv <;> omega),
          getElem!_pos msgs.val (lanes.val[j.val]!).val (by split at hlv <;> omega)]
    rw [hidx_l, bind_ok, hidx_m, bind_ok] at hbody
    obtain ⟨i1, _, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨b, _, hbody⟩ := I1.bind_returns _ _ _ hbody
    cases b with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq] at hbody
      subst hbody
      simp only [Result.ok.injEq, Prod.mk.injEq] at hcont
      have hcontra : core.result.Result.Err aspis_core.r0.Error.WrongField = core.result.Result.Ok () := hcont.1
      cases hcontra
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨r, henc_lane, hbody⟩ := I1.bind_returns _ _ _ hbody
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at hbody
        subst hbody
        simp only [Result.ok.injEq, Prod.mk.injEq] at hcont
        have hcontra : core.result.Result.Err e = core.result.Result.Ok () := hcont.1
        cases hcontra
      | Ok word_j =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody
        obtain ⟨words1, hpush_w, hbody⟩ := I1.bind_returns _ _ _ hbody
        obtain ⟨saved1, _, hbody⟩ := I1.bind_returns _ _ _ hbody
        simp only [lift, bind_ok, Result.ok.injEq] at hbody
        subst hbody
        have hw1_val : words1.val = words.val ++ [word_j] := by
          unfold alloc.vec.Vec.push at hpush_w
          dsimp only at hpush_w
          split at hpush_w
          · have h := Result.ok_injective hpush_w; subst h; simp [List.concat_eq_append]
          · simp at hpush_w
        have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := usize_add1_eval platform j (by omega)
        have hword_j_prop :
            (j.val < 26 → ∃ w, word_j = .Base w ∧ w.val.length = 2 ^ 20 ∧
              ∀ u, u < 2 ^ 18 → ∀ s : Fin 4, CanonM31 w.val[4 * u + s.val]! ∧
                FieldInstanceVb.embed (PVQM31.absM31 w.val[4 * u + s.val]!) =
                  circleEval (fun i : Fin (4 * 256) =>
                    FieldInstanceVb.embed (PVQM31.absM31 ((msgs.val[j.val]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0.c0.a))
                    (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2) ∧
            (j.val = 26 → ∃ w, word_j = .Secure w ∧ w.val.length = 2 ^ 20 ∧
              ∀ u, u < 2 ^ 18 → ∀ s : Fin 4, PVQM31.CanonQM31 w.val[4 * u + s.val]! ∧
                PVQM31.absQM31 w.val[4 * u + s.val]! =
                  circleEval (fun i : Fin (4 * 256) =>
                    PVQM31.absQM31 ((msgs.val[28]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
                    (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2) := by
          unfold host_commitment.encode_lane at henc_lane
          obtain ⟨coeffs, hvc, hvc_v⟩ := variant_coefficients_s2_val platform msgs.val[(lanes.val[j.val]!).val]!
          rw [hvc] at henc_lane; simp only [bind_ok] at henc_lane
          refine ⟨fun hlt26 => ?_, fun heq26 => ?_⟩
          · have hl_eq : (lanes.val[j.val]!).val = j.val := by simpa [hlt26] using hlv
            have hlt_u : lanes.val[j.val]! < 26#usize := by change (lanes.val[j.val]!).val < (26#usize).val; omega
            rw [ite_eq_left hlt_u] at henc_lane
            obtain ⟨bc, hbc, hbc_v⟩ := base_coefficients_ok platform coeffs
            rw [hbc] at henc_lane; simp only [bind_ok] at henc_lane
            obtain ⟨re, henc_w, henc_lane⟩ := I1.bind_returns _ _ _ henc_lane
            cases re with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at henc_lane
            | Ok w =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Result.ok.injEq,
                core.result.Result.Ok.injEq] at henc_lane
              subst henc_lane
              obtain ⟨hw_len, hw_val⟩ := domain_encode_val codeFieldRel_m31 platform contents dom hdom bc
                (fun i hi => by
                  rw [hbc_v i hi, hvc_v i hi, hl_eq]
                  exact hmsgs_base_c j.val hlt26 _ (ProtocolRecords.s2Row ⟨i, hi⟩).isLt)
                w henc_w
              refine ⟨w, rfl, hw_len, fun u hu s => ?_⟩
              obtain ⟨hc, hv⟩ := hw_val u hu s
              refine ⟨hc, ?_⟩
              rw [hv]
              congr 1; funext i
              rw [hbc_v i.val i.isLt, hvc_v i.val i.isLt, hl_eq]
          · have hl_eq : (lanes.val[j.val]!).val = 28 := by simpa [heq26] using hlv
            have hnot_u : ¬ (lanes.val[j.val]! < 26#usize) := by change ¬ ((lanes.val[j.val]!).val < (26#usize).val); omega
            rw [ite_eq_right hnot_u] at henc_lane
            obtain ⟨sc, hsc, hsc_v⟩ := secure_coefficients_ok platform coeffs
            rw [hsc] at henc_lane; simp only [bind_ok] at henc_lane
            obtain ⟨re, henc_w, henc_lane⟩ := I1.bind_returns _ _ _ henc_lane
            cases re with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at henc_lane
            | Ok w =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Result.ok.injEq,
                core.result.Result.Ok.injEq] at henc_lane
              subst henc_lane
              obtain ⟨hw_len, hw_val⟩ := domain_encode_val codeFieldRel_qm31 platform contents dom hdom sc
                (fun i hi => by
                  rw [hsc_v i hi, hvc_v i hi, hl_eq]
                  exact hmsgs_ext_c _ (ProtocolRecords.s2Row ⟨i, hi⟩).isLt)
                w henc_w
              refine ⟨w, rfl, hw_len, fun u hu s => ?_⟩
              obtain ⟨hc, hv⟩ := hw_val u hu s
              refine ⟨hc, ?_⟩
              rw [hv]
              congr 1; funext i
              rw [hsc_v i.val i.isLt, hvc_v i.val i.isLt, hl_eq]
        exact ih words1 saved1 (Usize.wrapping_add j 1#usize) wordsOut savedOut
          (by rw [hj1]; omega) (by rw [hw1_val, List.length_append, hwlen]; simp [hj1])
          (fun t ht => by
            rw [hw1_val]
            by_cases hte : t = j.val
            · subst hte
              have hget : (words.val ++ [word_j])[j.val]! = word_j := by
                simp [hwlen]
              rw [hget]; exact hword_j_prop
            · have htlt : t < j.val := by rw [hj1] at ht; omega
              have hget : (words.val ++ [word_j])[t]! = words.val[t]! := by
                rw [getElem!_pos (words.val ++ [word_j]) t (by simp; omega),
                    List.getElem_append_left (by omega), ← getElem!_pos words.val t (by omega)]
              rw [hget]; exact hpre t htlt)
          hcont

/-! ## 2. `MRep.symm` Limb-to-Byte Bridges -/

theorem circleL_coeff_eq {r : ℕ} (order : _root_.Equiv (Fin (4 * r)) (Fin 10 → Bool))
    (col : (Fin 10 → Bool) → MF) (x y : MF) :
    circleL x y (coefficient order col) = circleEval (fun i => col (order i)) x y := rfl

theorem mrep_symm_val_eq_limb (x : MF) (k : Fin 4) :
    (MRep.symm x k).val = (FieldInstanceVb.limb x k).val := by
  have hx : MRep (MRep.symm x) = x := MRep.apply_symm_apply x
  rw [FieldInstanceVb.rep54] at hx
  have h1 := congrArg (fun z => (FieldInstanceVb.limb z k).val) hx
  fin_cases k <;> exact h1

theorem m31_rep_limb0_val (m : aspis_core.field.M31) (_hm : CanonM31 m) :
    ((MRep.symm (FieldInstanceVb.embed (PVQM31.absM31 m))) 0).val = m.val % 2147483647 := by
  rw [mrep_symm_val_eq_limb]
  have hlimb : FieldInstanceVb.limb (FieldInstanceVb.embed (PVQM31.absM31 m)) 0 = PVQM31.absM31 m := rfl
  rw [hlimb]
  unfold PVQM31.absM31
  rw [ZMod.val_natCast]

theorem qm31_rep_limbs_val (q : aspis_core.field.QM31) (k : Fin 4) :
    ((MRep.symm (PVQM31.absQM31 q)) k).val =
      match k.val with
      | 0 => q.c0.a.val % 2147483647
      | 1 => q.c0.b.val % 2147483647
      | 2 => q.c1.a.val % 2147483647
      | _ => q.c1.b.val % 2147483647 := by
  rw [mrep_symm_val_eq_limb]
  fin_cases k <;> (unfold FieldInstanceVb.limb PVQM31.absQM31 PVQM31.absCM31 PVQM31.absM31; simp [ZMod.val_natCast])


end PTOP.R2L.Glue
