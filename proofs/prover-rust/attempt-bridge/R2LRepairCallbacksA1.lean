import R2LRepairHelperModel
import R2LGlueC1Encode
import R2LGlueStage5Aux
import R2LS57Stage5Exec
import R2LS57WriteCols
import SatNativeRecord

/-!
# Stage 5–6 Callback Equivalences Part 1 (`R2LRepairCallbacksA1`)

Closes the C2 encoder, 29-lane column model, and `semanticCode_congr` parts of Work Order Item 3:
1. `s57ColumnsModel_eq_columnsAt23`: all 29 lanes (`0..15` `noised_c1`, `16..25` `mask_only`,
   `26` padded helper from `padded_helper27_allSlots`, `27` `g_arr`, `28` `d_arr`) of
   `s57ColumnsModel` match `columnsAt23` on all 1024 physical rows.
2. `encode_lanes_c2_val` & `s57EncodeC2_eq_encodeC223`: proves `s57EncodeC2 = encodeC223` on all
   `u < 2^18` and length-1024 helper lists `hs`.
3. `semanticCode_congr`: exact `eval H (semanticCode ...)` equality across every oracle `H` and
   every branch (all helper refusals and acceptance).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.X8 PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.TraceModelP PTOP.TracePhysP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_commitment.Word := ⟨.Base (alloc.vec.Vec.new _)⟩
local instance : Inhabited (alloc.vec.Vec aspis_core.field.QM31) := ⟨alloc.vec.Vec.new _⟩

private theorem slice_idx_mut_ok_cb {T : Type} (s : Slice T) (i : Usize)
    (hi : i.val < s.val.length) :
    ∃ p : T × (T → Slice T), Slice.index_mut_usize s i = ok p ∧
      p.1 = s.val[i.val]'hi ∧ ∀ x, (p.2 x).val = s.val.set i.val x := by
  have hi' : i.val < s.length := hi
  obtain ⟨p, hp, h1, h2⟩ := I2.spec_to_ok29 (Slice.index_mut_usize_spec s i hi')
  exact ⟨p, hp, h1, fun x => by rw [h2]; simp [Slice.set, Slice.setAtNat]⟩

private theorem vec_idx_mut_ok_cb {T : Type} (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) :
    ∃ (elem : T) (back : T → alloc.vec.Vec T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (elem, back) ∧
      elem = v.val[i.val]'hi ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  obtain ⟨⟨elem, sback⟩, h, hv, hback⟩ := slice_idx_mut_ok_cb v.slice i hi
  refine ⟨elem, fun x => ⟨sback x⟩, ?_, hv, fun x => hback x⟩
  simp only [alloc.vec.Vec.index_mut, core.slice.index.Usize.index_mut, h, bind_tc_eq, bind_ok]
  rfl

private theorem getElem!_set_self_cb {α : Type} [Inhabited α] (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x)[i]! = x := by
  rw [getElem!_pos _ i (by rw [List.length_set]; exact hi), List.getElem_set_self (by rw [List.length_set]; exact hi)]

private theorem getElem!_set_ne_cb {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (hne : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos _ j (by rw [List.length_set]; exact hj), List.getElem_set_ne hne, getElem!_pos _ j hj]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_set]; omega),
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

private theorem toGlueCanonQM31 {q : aspis_core.field.QM31} (hq : CanonQM31 q) :
    PTOP.R2L.Glue.CanonQM31 q :=
  ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩

private theorem absQM31_q4ToQM31_eq_mrep (x : Q4) :
    absQM31 (q4ToQM31 x) = MRep x := by
  rw [← mrep_qm31ToQ4_eq_absQM31 (q4ToQM31 x) (toGlueCanonQM31 (q4ToQM31_canon x)), qm31ToQ4_q4ToQM31]

private theorem mrep_add_law (a b : Q4) : MRep (Semantic.add a b) = MRep a + MRep b := by
  have ha : MRep a = FieldInstance54.limbsToQM31 a := FieldInstanceVb.rep54 a
  have hb : MRep b = FieldInstance54.limbsToQM31 b := FieldInstanceVb.rep54 b
  have hab : MRep (Semantic.add a b) = FieldInstance54.limbsToQM31 (Semantic.add a b) :=
    FieldInstanceVb.rep54 (Semantic.add a b)
  rw [ha, hb, hab]
  have hfin : ∀ x y : Fin 2147483647,
      FieldInstance54.m31Res ⟨(x.val + y.val) % 2147483647, Nat.mod_lt _ (by decide)⟩ =
      FieldInstance54.m31Res x + FieldInstance54.m31Res y := by
    intro x y
    apply ZMod.val_injective
    simp only [FieldInstance54.m31Res, ZMod.val_add]
    rfl
  ext <;> simp only [FieldInstance54.limbsToQM31, Semantic.add, hfin] <;> rfl

private theorem list_getElem!_irrel_qm31 (l : List aspis_core.field.QM31) (i : Nat) (hi : i < l.length)
    (h1 h2 : Inhabited aspis_core.field.QM31) :
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      List.instGetElem?NatLtLength h1 l i =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      List.instGetElem?NatLtLength h2 l i := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem usize_1024_val_any : (1024#usize).val = 1024 := by
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalar.val, h]
  | inr h => simp [UScalar.val, h]

/-! ## 1. `s57ColumnsModel` vs `columnsAt23` (All 29 Lanes, All 1024 Physical Rows) -/

private theorem m31ToE5_eq_q4ToE5_mrep (m : aspis_core.field.M31) (hm : CanonM31 m) :
    m31ToE5 m = q4ToE5 (MRep.symm (((m.val : Nat) : MF))) := by
  funext k
  have hcast : ((m.val : Nat) : MF) = FieldInstanceVb.embed (absM31 m) := by
    rw [← natCast_m31_eq_embed_absM31]
  rw [hcast]
  have h0 := m31_rep_limb0_val m hm
  have hlt : m.val < 2147483647 := hm
  have hmod : m.val % 2147483647 = m.val := Nat.mod_eq_of_lt hlt
  have hlimbs : ∀ i : Fin 4, i ≠ 0 →
      (MRep.symm (FieldInstanceVb.embed (absM31 m)) i).val = 0 := by
    intro i hi
    rw [mrep_symm_val_eq_limb]
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
    · rfl
  fin_cases k
  · simp only [m31ToE5, q4ToE5, ↓reduceIte]
    apply Fin.ext
    simpa [f4, hmod] using h0.symm
  · simp only [m31ToE5, q4ToE5, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
    apply Fin.ext; exact (hlimbs 1 (by decide)).symm
  · simp only [m31ToE5, q4ToE5, show (2 : Nat) ≠ 0 by omega, ↓reduceIte]
    apply Fin.ext; exact (hlimbs 2 (by decide)).symm
  · simp only [m31ToE5, q4ToE5, show (3 : Nat) ≠ 0 by omega, ↓reduceIte]
    apply Fin.ext; exact (hlimbs 3 (by decide)).symm
  · simp [m31ToE5, q4ToE5]
  · simp [m31ToE5, q4ToE5]
  · simp [m31ToE5, q4ToE5]
  · simp [m31ToE5, q4ToE5]

private theorem ext54_q4ToE5 (q : Q4) :
    FieldInstanceVb.ext54 (q4ToE5 q) = algebraMap MF FieldInstance54.WideE (MRep q) := by
  change QuadraticAlgebra.mk (FieldInstance54.limbsToQM31 q)
      (FieldInstance54.limbsToQM31 (fun _ => 0)) =
    QuadraticAlgebra.mk (MRep q) 0
  have h0 : FieldInstance54.limbsToQM31 (fun _ => 0) = 0 := by
    ext <;> simp [FieldInstance54.limbsToQM31]
  rw [h0, ← FieldInstanceVb.rep54 q]

/-- **All-29-Lane Column Correspondence (`s57ColumnsModel_eq_columnsAt23`)**:
When `noised_c1`, `mask_only`, `g_arr`, `d_arr` satisfy the Stage 1–4 alignment and `hs` is the
padded helper column from `helperAllSlots23` + `padding23`, `s57ColumnsModel` matches `columnsAt23`
at every lane `l : Fin 29` and every physical row `j : Fin 1024`, both at the `E5` limb level and
after lifting through `FieldInstanceVb.ext54`. -/
theorem s57ColumnsModel_eq_columnsAt23
    (g : PTOP.SpecAttempt.Public MF FieldInstance54.WideE (SemanticChallenges22 MF) 10 64 22)
    (layout : TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (hterm : TraceReadsP.TerminalShape modelPivot g)
    (pre : Columns MF 10) (index : Nat) (variant : R0P.Variant)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (hnc_can : ∀ l < 16, ∀ j < 1024, CanonM31 (noised_c1.c1[l]!).val[j]!)
    (hmo_can : ∀ c < 10, ∀ j < 1024, CanonM31 (mask_only[c]!).val[j]!)
    (hd_can : ∀ j < 1024, CanonQM31 d_arr.val[j]!)
    (hg_can : ∀ j < 1024, CanonQM31 g_arr.val[j]!)
    (hnc_model : ∀ lam chi (l : Fin 16) (j : Fin 1024),
      (((noised_c1.c1[l.val]!).val[j.val]!.val : Nat) : MF) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) lam chi ⟨l.val, by omega⟩ (TracePhysP.physEquiv j))
    (hmo_model : ∀ lam chi (c : Fin 10) (j : Fin 1024),
      (((mask_only[c.val]!).val[j.val]!.val : Nat) : MF) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) lam chi ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv j))
    (hg_model : ∀ lam chi (j : Fin 1024),
      MRep (qm31ToQ4 g_arr.val[j.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) lam chi 27 (TracePhysP.physEquiv j))
    (hd_model : ∀ lam chi (j : Fin 1024),
      MRep (qm31ToQ4 d_arr.val[j.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) lam chi 28 (TracePhysP.physEquiv j))
    (lam chi : Q4) (raw hs : List Q4)
    (hhelper : helperAllSlots23 modelPivot g layout MRep pre index variant lam chi = .ok raw)
    (hpad : Semantic.applyPadding
      (padding23 modelPivot g MBase layout MWords MTower MRep (restrictReady21 ready)) raw = .ok hs) :
    ∀ (l : Fin 29) (j : Fin 1024),
      s57ColumnsModel noised_c1 mask_only d_arr g_arr hs l j =
        q4ToE5 (MRep.symm (columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) (MRep lam) (MRep chi) l (TracePhysP.physEquiv j))) ∧
      FieldInstanceVb.ext54 (s57ColumnsModel noised_c1 mask_only d_arr g_arr hs l j) =
        algebraMap MF FieldInstance54.WideE
          (columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) (MRep lam) (MRep chi) l (TracePhysP.physEquiv j)) := by
  have h26 := padded_helper27_allSlots modelPivot g MBase layout MWords MTower MRep
    pre index variant hterm mrep_add_law (restrictReady21 ready) lam chi raw hs hhelper hpad
  intro l j
  have heq : s57ColumnsModel noised_c1 mask_only d_arr g_arr hs l j =
      q4ToE5 (MRep.symm (columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
        (restrictReady21 ready) (MRep lam) (MRep chi) l (TracePhysP.physEquiv j))) := by
    unfold s57ColumnsModel
    by_cases h16 : l.val < 16
    · rw [dite_eq_left h16, m31ToE5_eq_q4ToE5_mrep _ (hnc_can l.val h16 j.val j.isLt)]
      have hm := hnc_model (MRep lam) (MRep chi) ⟨l.val, h16⟩ j
      have hl_eq : (⟨l.val, by omega⟩ : Fin 29) = l := Fin.ext rfl
      rw [hl_eq] at hm; rw [hm]
    · rw [dite_eq_right h16]
      by_cases h26' : l.val < 26
      · rw [dite_eq_left h26', m31ToE5_eq_q4ToE5_mrep _ (hmo_can (l.val - 16) (by omega) j.val j.isLt)]
        have hm := hmo_model (MRep lam) (MRep chi) ⟨l.val - 16, by omega⟩ j
        have hl_eq : (⟨16 + (l.val - 16), by omega⟩ : Fin 29) = l := Fin.ext (by simp; omega)
        rw [hl_eq] at hm; rw [hm]
      · rw [dite_eq_right h26']
        by_cases heq26 : l.val = 26
        · rw [ite_eq_left heq26]
          have hl_eq : l = 26 := Fin.ext heq26
          rw [hl_eq]
          have hrow := h26 (TracePhysP.physEquiv j)
          have hsym : layout.phys.symm (TracePhysP.physEquiv j) = j := by
            rw [hphys]; exact TracePhysP.physEquiv.symm_apply_apply j
          rw [hsym] at hrow
          rw [← hrow, MRep.symm_apply_apply]
        · rw [ite_eq_right heq26]
          by_cases heq27 : l.val = 27
          · rw [ite_eq_left heq27]
            have hl_eq : l = 27 := Fin.ext heq27
            rw [hl_eq, ← q4ToE5_qm31ToQ4, ← hg_model (MRep lam) (MRep chi) j, MRep.symm_apply_apply]
            have hjlen : j.val < g_arr.val.length := by rw [g_arr.property, usize_1024_val_any]; exact j.isLt
            exact congrArg (fun x => q4ToE5 (qm31ToQ4 x)) (list_getElem!_irrel_qm31 g_arr.val j.val hjlen _ _)
          · rw [ite_eq_right heq27]
            have hl_eq : l = 28 := Fin.ext (by omega)
            rw [hl_eq, ← q4ToE5_qm31ToQ4, ← hd_model (MRep lam) (MRep chi) j, MRep.symm_apply_apply]
            have hjlen : j.val < d_arr.val.length := by rw [d_arr.property, usize_1024_val_any]; exact j.isLt
            exact congrArg (fun x => q4ToE5 (qm31ToQ4 x)) (list_getElem!_irrel_qm31 d_arr.val j.val hjlen _ _)
  refine ⟨heq, ?_⟩
  rw [heq, ext54_q4ToE5]
  exact congrArg (algebraMap MF FieldInstance54.WideE) (MRep.apply_symm_apply _)

/-! ## 2. `s57EncodeC2` = `encodeC223` (Both Extension Lanes 26 and 27) -/

/-- Exact value alignment of `host_commitment.encode_lanes` on `lanes = [26#usize, 27#usize]`. -/
theorem encode_lanes_c2_val (platform : I1.PlatformWord64)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (dom : host_commitment.EncodingDomain) (hdom : DomainValuesOk dom)
    (msgs : Slice WideLane)
    (hmsgs_len : msgs.val.length = 29)
    (lanes : Slice Usize) (hlanes_val : lanes.val = [26#usize, 27#usize])
    (h26_c : ∀ r < 1024, CanonQM31 ((msgs.val[26]!).val[r]!).c0)
    (h27_c : ∀ r < 1024, CanonQM31 ((msgs.val[27]!).val[r]!).c0)
    (wordsOut : alloc.vec.Vec host_commitment.Word)
    (savedOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (henc : host_commitment.encode_lanes dom msgs .S2 lanes
      (alloc.vec.Vec.new host_commitment.Word)
      (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize)) =
      ok (.Ok (), wordsOut, savedOut)) :
    wordsOut.val.length = 2 ∧
    (∃ w0, wordsOut.val[0]! = .Secure w0 ∧ w0.val.length = 2 ^ 20 ∧
      ∀ u < 2 ^ 18, ∀ s : Fin 4, CanonQM31 w0.val[4 * u + s.val]! ∧
        absQM31 w0.val[4 * u + s.val]! =
          circleEval (fun i : Fin (4 * 256) =>
            absQM31 ((msgs.val[26]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
            (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2) ∧
    (∃ w1, wordsOut.val[1]! = .Secure w1 ∧ w1.val.length = 2 ^ 20 ∧
      ∀ u < 2 ^ 18, ∀ s : Fin 4, CanonQM31 w1.val[4 * u + s.val]! ∧
        absQM31 w1.val[4 * u + s.val]! =
          circleEval (fun i : Fin (4 * 256) =>
            absQM31 ((msgs.val[27]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
            (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2) := by
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  have hlanes_len : lanes.val.length = 2 := by rw [hlanes_val]; rfl
  have hlane_at : ∀ t < 2, (lanes.val[t]!).val = 26 + t := by
    intro t ht
    rw [hlanes_val]
    match t, ht with
    | 0, _ => simp only [List.getElem!_cons_zero, h26v]
    | 1, _ => simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, h27v]
    | _ + 2, ht => omega
  have hloop : ∀ (k : Nat) (words : alloc.vec.Vec host_commitment.Word)
      (saved : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (j : Usize) (wordsOut : alloc.vec.Vec host_commitment.Word)
      (savedOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)),
      j.val + k = 2 → words.val.length = j.val →
      (∀ t < j.val, ∃ w, words.val[t]! = .Secure w ∧ w.val.length = 2 ^ 20 ∧
        ∀ u < 2 ^ 18, ∀ s : Fin 4, CanonQM31 w.val[4 * u + s.val]! ∧
          absQM31 w.val[4 * u + s.val]! =
            circleEval (fun i : Fin (4 * 256) =>
              absQM31 ((msgs.val[26 + t]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
              (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2) →
      host_commitment.encode_lanes_loop dom msgs .S2 lanes words saved j = ok (.Ok (), wordsOut, savedOut) →
      wordsOut.val.length = 2 ∧
      ∀ t < 2, ∃ w, wordsOut.val[t]! = .Secure w ∧ w.val.length = 2 ^ 20 ∧
        ∀ u < 2 ^ 18, ∀ s : Fin 4, CanonQM31 w.val[4 * u + s.val]! ∧
          absQM31 w.val[4 * u + s.val]! =
            circleEval (fun i : Fin (4 * 256) =>
              absQM31 ((msgs.val[26 + t]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
              (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2 := by
    intro k
    induction k with
    | zero =>
      intro words saved j wordsOut savedOut hj hwlen hpre hlp
      unfold host_commitment.encode_lanes_loop at hlp; rw [loop] at hlp
      unfold host_commitment.encode_lanes_loop.body at hlp
      have hnot : ¬ (j < Slice.len lanes) := by change ¬ (j.val < lanes.val.length); omega
      simp only [ite_eq_right hnot, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hlp
      rcases hlp with ⟨_, rfl, rfl⟩
      exact ⟨by omega, fun t ht => hpre t (by omega)⟩
    | succ m ih =>
      intro words saved j wordsOut savedOut hj hwlen hpre hlp
      unfold host_commitment.encode_lanes_loop at hlp; rw [loop] at hlp
      obtain ⟨cf0, hbody, hcont⟩ := I1.bind_returns _ _ _ hlp
      unfold host_commitment.encode_lanes_loop.body at hbody
      have hlt : j < Slice.len lanes := by change j.val < lanes.val.length; omega
      simp only [ite_eq_left hlt] at hbody
      have hidx_l : Slice.index_usize lanes j = ok lanes.val[j.val]! := by
        unfold Slice.index_usize
        rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega), getElem!_pos lanes.val j.val (by omega)]
      have hlv : (lanes.val[j.val]!).val = 26 + j.val := hlane_at j.val (by omega)
      have hidx_m : Slice.index_usize msgs lanes.val[j.val]! = ok msgs.val[(lanes.val[j.val]!).val]! := by
        unfold Slice.index_usize
        rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega),
            getElem!_pos msgs.val (lanes.val[j.val]!).val (by omega)]
      rw [hidx_l, bind_ok, hidx_m, bind_ok] at hbody
      obtain ⟨i1, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      obtain ⟨b, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      cases b with
      | true =>
        simp only [↓reduceIte, Result.ok.injEq] at hbody; subst hbody
        simp only [Result.ok.injEq, Prod.mk.injEq] at hcont
        cases hcont.1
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
          cases hcont.1
        | Ok word_j =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody
          obtain ⟨words1, hpush_w, hbody⟩ := I1.bind_returns _ _ _ hbody
          obtain ⟨saved1, _, hbody⟩ := I1.bind_returns _ _ _ hbody
          simp only [lift, bind_ok, Result.ok.injEq] at hbody; subst hbody
          have hw1_val : words1.val = words.val ++ [word_j] := by
            unfold alloc.vec.Vec.push at hpush_w; dsimp only at hpush_w
            split at hpush_w
            · have h := Result.ok_injective hpush_w; subst h; simp [List.concat_eq_append]
            · simp at hpush_w
          have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := usize_add1_eval platform j (by omega)
          have hword_j : ∃ w, word_j = .Secure w ∧ w.val.length = 2 ^ 20 ∧
              ∀ u < 2 ^ 18, ∀ s : Fin 4, CanonQM31 w.val[4 * u + s.val]! ∧
                absQM31 w.val[4 * u + s.val]! =
                  circleEval (fun i : Fin (4 * 256) =>
                    absQM31 ((msgs.val[26 + j.val]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
                    (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2 := by
            unfold host_commitment.encode_lane at henc_lane
            obtain ⟨coeffs, hvc, hvc_v⟩ := variant_coefficients_s2_val platform msgs.val[(lanes.val[j.val]!).val]!
            rw [hvc] at henc_lane; simp only [bind_ok] at henc_lane
            have hnot_u : ¬ (lanes.val[j.val]! < 26#usize) := by
              change ¬ ((lanes.val[j.val]!).val < (26#usize).val); omega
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
                  rw [hsc_v i hi, hvc_v i hi, hlv]
                  have hj01 : j.val = 0 ∨ j.val = 1 := by omega
                  rcases hj01 with h0 | h1
                  · rw [h0]; exact h26_c _ (ProtocolRecords.s2Row ⟨i, hi⟩).isLt
                  · rw [h1]; exact h27_c _ (ProtocolRecords.s2Row ⟨i, hi⟩).isLt)
                w henc_w
              refine ⟨w, rfl, hw_len, fun u hu s => ?_⟩
              obtain ⟨hc, hv⟩ := hw_val u hu s
              refine ⟨hc, ?_⟩
              rw [hv]
              congr 1; funext i
              rw [hsc_v i.val i.isLt, hvc_v i.val i.isLt, hlv]
          exact ih words1 saved1 (Usize.wrapping_add j 1#usize) wordsOut savedOut
            (by rw [hj1]; omega) (by rw [hw1_val, List.length_append, hwlen]; simp [hj1])
            (fun t ht => by
              rw [hw1_val]
              by_cases hte : t = j.val
              · subst hte
                have hget : (words.val ++ [word_j])[j.val]! = word_j := by simp [hwlen]
                rw [hget]; exact hword_j
              · have htlt : t < j.val := by rw [hj1] at ht; omega
                have hget : (words.val ++ [word_j])[t]! = words.val[t]! := by
                  rw [getElem!_pos (words.val ++ [word_j]) t (by simp; omega),
                      List.getElem_append_left (by omega), ← getElem!_pos words.val t (by omega)]
                rw [hget]; exact hpre t htlt)
            hcont
  unfold host_commitment.encode_lanes at henc
  obtain ⟨hlen, hall⟩ := hloop 2 (alloc.vec.Vec.new host_commitment.Word)
    (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    0#usize wordsOut savedOut (by simp) (by simp [alloc.vec.Vec.new])
    (fun t ht => by simp at ht) henc
  exact ⟨hlen, hall 0 (by omega), hall 1 (by omega)⟩

private theorem q4ListToArray1024_getElem! (hs : List Q4) (r : Nat) (hr : r < 1024) :
    (q4ListToArray1024 hs).val[r]! = q4ToQM31 (hs.getD r Semantic.zero) := by
  have hval : (q4ListToArray1024 hs).val =
      (List.range 1024).map fun i => q4ToQM31 (hs.getD i Semantic.zero) :=
    Array.from_val _ _
  rw [getElem!_pos _ r (by rw [hval, List.length_map, List.length_range]; exact hr)]
  simp only [hval, List.getElem_map, List.getElem_range]

attribute [local irreducible] q4ListToArray1024 wideLaneOfQM31

private theorem dite_choose_eq_cb {α : Type} (r : Result α) (x d : α) (hr : r = ok x) :
    (open Classical in if h : ∃ y, r = ok y then Classical.choose h else d) = x := by
  open Classical in
  have hex : ∃ y, r = ok y := ⟨x, hr⟩
  rw [dite_eq_left hex]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans hr)

private theorem s57EncodeC2_of_steps
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (g_arr : Array aspis_core.field.QM31 1024#usize) (r : Ready) (hs : List Q4) (u : Nat)
    {m26 : Array aspis_core.field.wide_exact.WideExact 1024#usize}
    {back0 : Array aspis_core.field.wide_exact.WideExact 1024#usize →
      alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {a2 : Array aspis_core.field.wide_exact.WideExact 1024#usize}
    {m27 : Array aspis_core.field.wide_exact.WideExact 1024#usize}
    {back1 : Array aspis_core.field.wide_exact.WideExact 1024#usize →
      alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {a5 : Array aspis_core.field.wide_exact.WideExact 1024#usize}
    {lanes : alloc.vec.Vec Usize}
    {res1 res2 : core.result.Result Unit alloc.collections.TryReserveError}
    {v_w : alloc.vec.Vec host_commitment.Word}
    {v_m : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {words : alloc.vec.Vec host_commitment.Word}
    {msgOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    (hp0 : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      messages0 26#usize = ok (m26, back0))
    (ha2 : prover.write_extension m26 (q4ListToArray1024 hs) = ok a2)
    (hp1 : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (back0 a2) 27#usize = ok (m27, back1))
    (ha5 : prover.write_extension m27 g_arr = ok a5)
    (hlanes : host_commitment.commitment_lanes .C2 = ok (.Ok lanes))
    (hr1 : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes) = ok (res1, v_w))
    (hr2 : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (alloc.vec.Vec.len lanes) = ok (res2, v_m))
    (henc : host_commitment.encode_lanes domain (alloc.vec.Vec.deref (back1 a5)) .S2
      (alloc.vec.Vec.deref lanes) v_w v_m = ok (.Ok (), words, msgOut)) :
    s57EncodeC2 domain messages0 g_arr r hs u =
      fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u := by
  unfold s57EncodeC2
  apply dite_choose_eq_cb
  dsimp only
  rw [hp0]; simp only [bind_ok]
  rw [ha2]; simp only [bind_ok]
  rw [hp1]; simp only [bind_ok]
  rw [ha5]; simp only [bind_ok]
  rw [hlanes]; simp only [bind_ok]
  rw [hr1]; simp only [bind_ok]
  rw [hr2]; simp only [bind_ok]
  rw [henc]; simp only [bind_ok]

/-- Step 1 of `s57EncodeC2`: pure execution to `encode_lanes` output `(words, lanes)` and `fibreModelBytes`. -/
private theorem s57EncodeC2_exec_step
    (guard2 : GuardLibraryRows2)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    (ready : Ready)
    (domain : host_commitment.EncodingDomain) (hdom_lv : DomainLevelsOk domain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane)
    (hmsg_len : messages0.val.length = 29)
    (g_arr : Array aspis_core.field.QM31 1024#usize)
    (hg_can : ∀ r < 1024, CanonQM31 g_arr.val[r]!)
    (hs : List Q4) (u : Nat) :
    ∃ (v1 : alloc.vec.Vec WideLane)
      (lanes : alloc.vec.Vec Usize)
      (words : alloc.vec.Vec host_commitment.Word)
      (msgOut : alloc.vec.Vec WideLane),
      v1.val.length = 29 ∧
      v1.val[26]! = wideLaneOfQM31 (q4ListToArray1024 hs) ∧
      v1.val[27]! = wideLaneOfQM31 g_arr ∧
      lanes.val = [26#usize, 27#usize] ∧
      host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1) .S2 (alloc.vec.Vec.deref lanes)
        (alloc.vec.Vec.new host_commitment.Word)
        (alloc.vec.Vec.new WideLane) =
        ok (.Ok (), words, msgOut) ∧
      s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
        fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u := by
  have platform : I1.PlatformWord64 := guard2.platform
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  let h1 := q4ListToArray1024 hs
  have hh1_at : ∀ r < 1024, h1.val[r]! = q4ToQM31 (hs.getD r Semantic.zero) :=
    q4ListToArray1024_getElem! hs
  have hh1_can : ∀ r < 1024, CanonQM31 h1.val[r]! := fun r hr => by
    rw [hh1_at r hr]; exact q4ToQM31_canon _
  obtain ⟨m26, back0, hp0, _, hp0_back⟩ :=
    vec_idx_mut_ok_cb messages0 26#usize (by rw [hmsg_len, h26v]; omega)
  let a2 := wideLaneOfQM31 h1
  have ha2_ok : prover.write_extension m26 h1 = ok a2 :=
    write_extension_eq platform m26 h1 (fun r hr => by
      rw [list_getElem!_irrel_qm31 h1.val r (by rw [h1.property, usize_1024_val_any]; exact hr) _ inferInstance]
      exact hh1_can r hr)
  have ha2_vals : ∀ r < 1024, a2.val[r]! = wideExactOfQM31 h1.val[r]! := fun r hr => by
    have h := wideLaneOfQM31_getElem! h1 hr
    rw [list_getElem!_irrel_qm31 h1.val r (by rw [h1.property, usize_1024_val_any]; exact hr) _ inferInstance] at h
    exact h
  have hv0_len : (back0 a2).val.length = 29 := by rw [hp0_back, List.length_set, hmsg_len]
  obtain ⟨m27, back1, hp1, _, hp1_back⟩ :=
    vec_idx_mut_ok_cb (back0 a2) 27#usize (by rw [hv0_len, h27v]; omega)
  let a5 := wideLaneOfQM31 g_arr
  have ha5_ok : prover.write_extension m27 g_arr = ok a5 :=
    write_extension_eq platform m27 g_arr (fun r hr => by
      rw [list_getElem!_irrel_qm31 g_arr.val r (by rw [g_arr.property, usize_1024_val_any]; exact hr) _ inferInstance]
      exact hg_can r hr)
  have ha5_vals : ∀ r < 1024, a5.val[r]! = wideExactOfQM31 g_arr.val[r]! := fun r hr => by
    have h := wideLaneOfQM31_getElem! g_arr hr
    rw [list_getElem!_irrel_qm31 g_arr.val r (by rw [g_arr.property, usize_1024_val_any]; exact hr) _ inferInstance] at h
    exact h
  let v1 := back1 a5
  have hv1_len : v1.val.length = 29 := by rw [hp1_back, List.length_set, hv0_len]
  have hv1_26 : v1.val[26]! = a2 := by
    change (back1 a5).val[26]! = a2
    rw [hp1_back, h27v, getElem!_set_ne_cb _ _ _ _ (by omega), hp0_back, h26v,
        getElem!_set_self_cb _ _ _ (by rw [hmsg_len]; omega)]
  have hv1_27 : v1.val[27]! = a5 := by
    change (back1 a5).val[27]! = a5
    rw [hp1_back, h27v, getElem!_set_self_cb _ _ _ (by rw [hv0_len]; omega)]
  obtain ⟨lanes, hlanes_ok, hlanes_val⟩ := commitment_lanes_c2_ok guard2 hAlloc
  have hlanes_val' : lanes.val = [26#usize, 27#usize] := hlanes_val
  have hlanes_len : lanes.val.length = 2 := by rw [hlanes_val']; rfl
  have hlen_lanes : alloc.vec.Vec.len lanes = 2#usize := by
    apply UScalar.eq_of_val_eq; change lanes.val.length = (2#usize).val
    rw [hlanes_len]; rfl
  obtain ⟨v_w, hr1_ok, hr1_val⟩ := try_reserve_exact_of_s57 (T := host_commitment.Word) guard2 hAlloc
    (alloc.vec.Vec.len lanes) (by rw [hlen_lanes]; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩)⟩)
  obtain ⟨v_m, hr2_ok, hr2_val⟩ := try_reserve_exact_of_s57 (T := WideLane) guard2 hAlloc
    (alloc.vec.Vec.len lanes) (by rw [hlen_lanes]; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩))⟩)
  have hvw_eq : v_w = alloc.vec.Vec.new host_commitment.Word := by
    apply alloc.vec.Vec.ext; rw [hr1_val]; rfl
  have hvm_eq : v_m = alloc.vec.Vec.new WideLane := by
    apply alloc.vec.Vec.ext; rw [hr2_val]; rfl
  have ha2_ext : ∀ r < 1024, ExtWideClean a2.val[r]! := by
    intro r hr; rw [ha2_vals r hr]
    simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
      aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  have ha5_ext : ∀ r < 1024, ExtWideClean a5.val[r]! := by
    intro r hr; rw [ha5_vals r hr]
    simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
      aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  have hdl_val : (alloc.vec.Vec.deref lanes).val = [26#usize, 27#usize] := by
    simpa [alloc.vec.Vec.deref] using hlanes_val'
  obtain ⟨words, msgOut, henc_ok, _⟩ := encode_lanes_total guard2 hAlloc domain hdom_lv hdom_xy
    (alloc.vec.Vec.deref v1) (by simpa [alloc.vec.Vec.deref] using hv1_len)
    (alloc.vec.Vec.deref lanes) (by rw [hdl_val]; simp)
    (fun j hj => by
      have : j < 2 := by simpa [hdl_val] using hj
      have hget : (alloc.vec.Vec.deref lanes).val[j]! = ([26#usize, 27#usize] : List Usize)[j]! := by rw [hdl_val]
      rw [hget]; interval_cases j <;> simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, h26v, h27v] <;> omega)
    (fun j hj => by
      have hj2 : j < 2 := by simpa [hdl_val] using hj
      have hget : (alloc.vec.Vec.deref lanes).val[j]! = ([26#usize, 27#usize] : List Usize)[j]! := by rw [hdl_val]
      have hdv : (alloc.vec.Vec.deref v1).val = v1.val := by simp [alloc.vec.Vec.deref]
      dsimp only
      rw [hget, hdv]
      interval_cases j
      · simp only [List.getElem!_cons_zero, h26v]
        refine ⟨fun hlt => by omega, fun _ r hr => ?_⟩
        rw [getElem!_pos v1.val 26 (by omega),
            show v1.val[26]'(by omega) = a2 by rw [← getElem!_pos v1.val 26 (by omega)]; exact hv1_26]
        exact ha2_ext r hr
      · simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, h27v]
        refine ⟨fun hlt => by omega, fun _ r hr => ?_⟩
        rw [getElem!_pos v1.val 27 (by omega),
            show v1.val[27]'(by omega) = a5 by rw [← getElem!_pos v1.val 27 (by omega)]; exact hv1_27]
        exact ha5_ext r hr)
    v_w hr1_val v_m hr2_val
  have hs57_eq : s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
      fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u :=
    s57EncodeC2_of_steps domain messages0 g_arr (restrictReady ready) hs u
      hp0 ha2_ok hp1 ha5_ok hlanes_ok hr1_ok hr2_ok henc_ok
  rw [hvw_eq, hvm_eq] at henc_ok
  exact ⟨v1, lanes, words, msgOut, hv1_len, hv1_26, hv1_27, hlanes_val', henc_ok, hs57_eq⟩

/-- Step 2 of `s57EncodeC2`: combine `s57EncodeC2_exec_step` with `encode_lanes_c2_val`. -/
private theorem s57EncodeC2_eq_fibre
    (guard2 : GuardLibraryRows2)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    (ready : Ready)
    (domain : host_commitment.EncodingDomain) (hdom : DomainValuesOk domain)
    (hdom_lv : DomainLevelsOk domain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsg_len : messages0.val.length = 29)
    (g_arr : Array aspis_core.field.QM31 1024#usize)
    (hg_can : ∀ r < 1024, CanonQM31 g_arr.val[r]!)
    (hs : List Q4) (u : Nat) :
    ∃ (w0 w1 : alloc.vec.Vec aspis_core.field.QM31),
      s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
        (List.finRange 4).flatMap (fun s =>
          laneWordBytes (.Secure w0) 26#usize (4 * u + s.val) ++
          laneWordBytes (.Secure w1) 27#usize (4 * u + s.val)) ∧
      (∀ u' < 2 ^ 18, ∀ s : Fin 4, CanonQM31 w0.val[4 * u' + s.val]! ∧
        absQM31 w0.val[4 * u' + s.val]! =
          circleEval (fun i : Fin (4 * 256) =>
            absQM31 (q4ToQM31 (hs.getD (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val Semantic.zero)))
            (Native.domain (4 * u' + s.val)).1 (Native.domain (4 * u' + s.val)).2) ∧
      (∀ u' < 2 ^ 18, ∀ s : Fin 4, CanonQM31 w1.val[4 * u' + s.val]! ∧
        absQM31 w1.val[4 * u' + s.val]! =
          circleEval (fun i : Fin (4 * 256) =>
            absQM31 g_arr.val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!)
            (Native.domain (4 * u' + s.val)).1 (Native.domain (4 * u' + s.val)).2) := by
  have platform : I1.PlatformWord64 := guard2.platform
  let h1 := q4ListToArray1024 hs
  have hh1_at : ∀ r < 1024, h1.val[r]! = q4ToQM31 (hs.getD r Semantic.zero) :=
    q4ListToArray1024_getElem! hs
  obtain ⟨v1, lanes, words, msgOut, hv1_len, hv1_26, hv1_27, hlanes_val, henc_ok, hs57_eq⟩ :=
    s57EncodeC2_exec_step guard2 hAlloc ready domain hdom_lv hdom_xy messages0 hmsg_len g_arr hg_can hs u
  have hdv_eq : (alloc.vec.Vec.deref v1).val = v1.val := by simp [alloc.vec.Vec.deref]
  have hdl_eq : (alloc.vec.Vec.deref lanes).val = [26#usize, 27#usize] := by
    simpa [alloc.vec.Vec.deref] using hlanes_val
  obtain ⟨_, ⟨w0, hw0_eq, _, hw0_val⟩, ⟨w1, hw1_eq, _, hw1_val⟩⟩ :=
    encode_lanes_c2_val platform contents domain hdom (alloc.vec.Vec.deref v1)
      (by rw [hdv_eq]; exact hv1_len) (alloc.vec.Vec.deref lanes) hdl_eq
      (fun r hr => by
        rw [hdv_eq, hv1_26, wideLaneOfQM31_getElem! h1 hr]
        rw [list_getElem!_irrel_qm31 h1.val r (by rw [h1.property, usize_1024_val_any]; exact hr) _ inferInstance]
        rw [hh1_at r hr]; exact q4ToQM31_canon _)
      (fun r hr => by
        rw [hdv_eq, hv1_27, wideLaneOfQM31_getElem! g_arr hr]
        rw [list_getElem!_irrel_qm31 g_arr.val r (by rw [g_arr.property, usize_1024_val_any]; exact hr) _ inferInstance]
        exact hg_can r hr)
      words msgOut henc_ok
  refine ⟨w0, w1, ?_, fun u' hu' s => ?_, fun u' hu' s => ?_⟩
  · rw [hs57_eq]
    unfold fibreModelBytes
    have hdw_eq : (alloc.vec.Vec.deref words).val = words.val := by simp [alloc.vec.Vec.deref]
    rw [hdw_eq, hdl_eq]
    refine List.flatMap_congr fun s _ => ?_
    have hr2 : List.range 2 = [0, 1] := rfl
    simp only [List.length_cons, List.length_nil, Nat.zero_add, hr2, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    change laneWordBytes words.val[0]! 26#usize (4 * u + s.val) ++
        laneWordBytes words.val[1]! 27#usize (4 * u + s.val) = _
    rw [hw0_eq, hw1_eq]
  · obtain ⟨hc0, hv0⟩ := hw0_val u' hu' s
    refine ⟨hc0, ?_⟩
    rw [hv0]
    refine congrArg (fun f => circleEval f (Native.domain (4 * u' + s.val)).1 (Native.domain (4 * u' + s.val)).2) (funext fun i => ?_)
    rw [hdv_eq, hv1_26, wideLaneOfQM31_getElem! h1 (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt]
    rw [list_getElem!_irrel_qm31 h1.val _ (by rw [h1.property, usize_1024_val_any]; exact (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt) _ inferInstance]
    rw [hh1_at _ (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt]
    rfl
  · obtain ⟨hc1, hv1⟩ := hw1_val u' hu' s
    refine ⟨hc1, ?_⟩
    rw [hv1]
    refine congrArg (fun f => circleEval f (Native.domain (4 * u' + s.val)).1 (Native.domain (4 * u' + s.val)).2) (funext fun i => ?_)
    rw [hdv_eq, hv1_27, wideLaneOfQM31_getElem! g_arr (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt]
    rw [list_getElem!_irrel_qm31 g_arr.val _ (by rw [g_arr.property, usize_1024_val_any]; exact (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt) _ inferInstance]
    rfl

/-- **Stage 6 C2 Fibre Encoder Correspondence (`s57EncodeC2_eq_encodeC223`)**:
For every length-1024 helper list `hs` and every leaf index `u < 2^18`, `s57EncodeC2` equals
`encodeC223` on the SAME `ready`, `domain`, `messages0`, and `g_arr`. -/
theorem s57EncodeC2_eq_encodeC223
    (guard2 : GuardLibraryRows2)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    (g : PTOP.SpecAttempt.Public MF FieldInstance54.WideE (SemanticChallenges22 MF) 10 64 22)
    (hg_order : g.order = TracePhysP.coefficientChart)
    (layout : TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (pre : Columns MF 10) (index : Nat) (variant : R0P.Variant)
    (ready : Ready)
    (domain : host_commitment.EncodingDomain) (hdom : DomainValuesOk domain)
    (hdom_lv : DomainLevelsOk domain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsg_len : messages0.val.length = 29)
    (g_arr : Array aspis_core.field.QM31 1024#usize)
    (hg_can : ∀ r < 1024, CanonQM31 g_arr.val[r]!)
    (hg_model : ∀ r : Fin 1024,
      MRep (qm31ToQ4 g_arr.val[r.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) 0 0 27 (TracePhysP.physEquiv r))
    (hs : List Q4) (u : Nat) (hu : u < 2 ^ 18) :
    s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
      encodeC223 modelPivot g MBase layout MWords MTower MRep pre index variant
        Native.domain (restrictReady21 ready) hs u := by
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  obtain ⟨w0, w1, hs57, hw0_val, hw1_val⟩ :=
    s57EncodeC2_eq_fibre guard2 contents hAlloc ready domain hdom hdom_lv hdom_xy messages0 hmsg_len
      g_arr hg_can hs u
  rw [hs57]
  unfold encodeC223
  refine List.flatMap_congr fun s _ => ?_
  unfold laneWordBytes rawQ23
  simp only [h26v, h27v, show ¬ (26 < 26) by omega, show ¬ (27 < 26) by omega, ↓reduceIte]
  obtain ⟨_, hv0⟩ := hw0_val u hu s
  obtain ⟨_, hv1⟩ := hw1_val u hu s
  set px := (Native.domain (4 * u + s.val)).1
  set py := (Native.domain (4 * u + s.val)).2
  have hce0 : circleEval (fun i : Fin (4 * 256) =>
        absQM31 (q4ToQM31 (hs.getD (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val Semantic.zero))) px py =
      circleL px py
        (coefficient g.order (fun row => MRep (hs.getD (layout.phys.symm row).val Semantic.zero))) := by
    refine Eq.trans ?_
      (circleL_coeff_eq g.order (fun row => MRep (hs.getD (layout.phys.symm row).val Semantic.zero)) px py).symm
    refine congrArg (fun f => circleEval f px py) (funext fun i => ?_)
    rw [absQM31_q4ToQM31_eq_mrep, hg_order]
    have hord : TracePhysP.coefficientChart i = TracePhysP.physEquiv (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩) := rfl
    rw [hord, hphys, TracePhysP.physEquiv.symm_apply_apply]
  have hce1 : circleEval (fun i : Fin (4 * 256) =>
        absQM31 g_arr.val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!) px py =
      circleL px py
        (coefficient g.order
          (columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) 0 0 27)) := by
    refine Eq.trans ?_
      (circleL_coeff_eq g.order
        (columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) 0 0 27) px py).symm
    refine congrArg (fun f => circleEval f px py) (funext fun i => ?_)
    rw [hg_order]
    have hord : TracePhysP.coefficientChart i = TracePhysP.physEquiv (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩) := rfl
    rw [hord, ← hg_model (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩)]
    exact (mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31 (hg_can _ (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt))).symm
  congr 1
  · refine List.flatMap_congr fun k _ => ?_
    have hq := qm31_rep_limbs_val (w0.val[4 * u + s.val]!) k
    rw [hv0, hce0] at hq
    exact congrArg (fun n => le n 4) hq.symm
  · refine List.flatMap_congr fun k _ => ?_
    have hq := qm31_rep_limbs_val (w1.val[4 * u + s.val]!) k
    rw [hv1, hce1] at hq
    exact congrArg (fun n => le n 4) hq.symm

/-! ## 3. General `semanticCode_congr` for Stages 5–6 -/

private theorem treeBodyCode3_congr (x : Public) (H : Hash) (d1 d2 : PModel.Input) (h : Nat)
    (hid : d1.attempt = d2.attempt)
    (hsalt : ∀ i < PModel.width h 0, d1.salt i = d2.salt i)
    (hpay : ∀ i < PModel.width h 0, d1.payload i = d2.payload i) :
    eval H (treeBodyCode3 x d1 h) = eval H (treeBodyCode3 x d2 h) := by
  have h1 : ∀ i ∈ List.range (PModel.width h 0),
      frameAddress x (.leaf 0x71 (d1.payload i) (d1.salt i)) =
      frameAddress x (.leaf 0x71 (d2.payload i) (d2.salt i)) := fun i hi => by
    rw [List.mem_range] at hi; rw [hpay i hi, hsalt i hi]
  have h2 : ∀ (root : State) (row : Nat → State), ∀ i ∈ List.range (PModel.width h 0),
      SEvent.commit .C1 ⟨PModel.id d1, root, i, 0x71, d1.payload i, d1.salt i, row i⟩ (row i) false false (root, []) =
      SEvent.commit .C1 ⟨PModel.id d2, root, i, 0x71, d2.payload i, d2.salt i, row i⟩ (row i) false false (root, []) := by
    intro root row i hi
    rw [List.mem_range] at hi
    rw [hpay i hi, hsalt i hi]
    congr 2; unfold PModel.id; rw [hid]
  have hlevels : ∀ d1' d2' : PModel.Input, d1'.attempt = d2'.attempt →
      ∀ l k row lvs, eval H (levelsBodyCode3 x d1' h l k row lvs) =
        eval H (levelsBodyCode3 x d2' h l k row lvs) := by
    intro d1' d2' ha l k
    induction k generalizing l with
    | zero => intro row lvs; unfold levelsBodyCode3; simp [PModel.id, ha]
    | succ k ih =>
      intro row lvs
      unfold levelsBodyCode3
      rw [askAll_eval, askAll_eval]
      dsimp only
      set addrs := (List.range (PModel.width h (l + 1))).map
        fun i => frameAddress x (.node (row (2 * i)) (row (2 * i + 1)))
      set nextRow := answerAt (addrs.map H)
      have hlvs' :
          (fun root => lvs root ++ (List.range (PModel.width h (l + 1))).map fun i =>
            SEvent.buildNode (PModel.id d1') .C1 l i
              (PModel.offset h l + 2 * i) (PModel.offset h l + 2 * i + 1)
              (row (2 * i)) (row (2 * i + 1)) (nextRow i) false false (row (2 * i), [])) =
          (fun root => lvs root ++ (List.range (PModel.width h (l + 1))).map fun i =>
            SEvent.buildNode (PModel.id d2') .C1 l i
              (PModel.offset h l + 2 * i) (PModel.offset h l + 2 * i + 1)
              (row (2 * i)) (row (2 * i + 1)) (nextRow i) false false (row (2 * i), [])) := by
        funext root; simp [PModel.id, ha]
      rw [hlvs', ih (l + 1) nextRow]
  have hmap : (List.range (PModel.width h 0)).map (fun i => frameAddress x (.leaf 0x71 (d1.payload i) (d1.salt i))) =
      (List.range (PModel.width h 0)).map (fun i => frameAddress x (.leaf 0x71 (d2.payload i) (d2.salt i))) :=
    List.map_congr_left h1
  unfold treeBodyCode3
  rw [askAll_eval, askAll_eval]
  dsimp only
  rw [hmap]
  set row2 := answerAt (List.map H ((List.range (PModel.width h 0)).map fun i => frameAddress x (.leaf 0x71 (d2.payload i) (d2.salt i))))
  have hlvs : (fun root => (List.range (PModel.width h 0)).map fun i =>
        SEvent.commit .C1 ⟨PModel.id d1, root, i, 0x71, d1.payload i, d1.salt i, row2 i⟩ (row2 i) false false (root, [])) =
      (fun root => (List.range (PModel.width h 0)).map fun i =>
        SEvent.commit .C1 ⟨PModel.id d2, root, i, 0x71, d2.payload i, d2.salt i, row2 i⟩ (row2 i) false false (root, [])) := by
    funext root; exact List.map_congr_left (h2 root row2)
  rw [hlvs, hlevels d1 d2 hid 0 h row2 _]

/-- Exact congruence of `eval H (semanticCode ...)` when `helper1 = helper2`, `enc1 = enc2` on all
`u < 2^18` for `hs.length = 1024`, and `mask1 = mask2` for `hs.length = 1024`. Covers ALL branches
(all `.stopped` refusals and `.success`). -/
theorem semanticCode_congr (H : Hash) (x : Public) (a : Nat) (c : Coins) (store : Store)
    (r : Ready) (s : State) (prior : List EEvent)
    (h1 h2 : Semantic.Helper) (pad : Semantic.Pad)
    (enc1 enc2 : Semantic.EncodeC2) (mask1 mask2 : Semantic.MaskSum)
    (hh : h1 = h2)
    (henc : ∀ hs, hs.length = 1024 → ∀ u < 2 ^ 18, enc1 (restrictReady r) hs u = enc2 (restrictReady r) hs u)
    (hmask : ∀ hs, hs.length = 1024 → mask1 (restrictReady r) hs = mask2 (restrictReady r) hs) :
    eval H (semanticCode x a c store r s prior h1 pad enc1 mask1) =
      eval H (semanticCode x a c store r s prior h2 pad enc2 mask2) := by
  subst hh
  unfold semanticCode
  simp only [eval_bind]
  set z0 := (eval H (stepCode3 x s 0 0 [])).2
  set z1 := (eval H (stepCode3 x z0.state 1 0 [])).2
  cases h1 z0.value z1.value with
  | error why => rfl
  | ok raw =>
    dsimp only
    cases pad raw with
    | error _ => rfl
    | ok hs =>
      dsimp only
      by_cases hlen : hs.length = 1024
      · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hsum : Semantic.sum hs = Semantic.zero
        · simp only [hsum, not_true_eq_false, ↓reduceIte]
          have hc2 : eval H (c2Code3 x (Semantic.c2Input a r hs (fun _ => enc1 (restrictReady r))) 18) =
              eval H (c2Code3 x (Semantic.c2Input a r hs (fun _ => enc2 (restrictReady r))) 18) := by
            unfold c2Code3
            have htb := treeBodyCode3_congr x (Semantic.c2Hash H)
              (Semantic.c2Input a r hs (fun _ => enc1 (restrictReady r)))
              (Semantic.c2Input a r hs (fun _ => enc2 (restrictReady r))) 18
              rfl (fun _ _ => rfl) (fun i hi => by
                have hi18 : i < 2 ^ 18 := by simpa [PModel.width] using hi
                exact henc hs hlen i hi18)
            rw [eval_bind, eval_bind, readdress3_eval, readdress3_eval]
            have hEq : (fun q => H (c2Address q)) = Semantic.c2Hash H := rfl
            rw [hEq, htb]
          have hmsk : mask1 (restrictReady r) hs = mask2 (restrictReady r) hs := hmask hs hlen
          rw [eval_bind, eval_bind, hc2]
          dsimp only
          rw [eval_bind, eval_bind, hmsk]
        · simp only [hsum, not_false_eq_true, ↓reduceIte]
      · simp only [hlen, ne_eq, not_false_eq_true, ↓reduceIte]

#print axioms s57ColumnsModel_eq_columnsAt23
#print axioms s57EncodeC2_eq_encodeC223
#print axioms semanticCode_congr

end PTOP.R2L.Repair
end
