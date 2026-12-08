import R2LRepairHelperModel
import R2LGlueS2RowCore
import R2LGlueC1Encode
import R2LGlueStage5Aux
import R2LS57Stage6Cols
import SatNativeRecord
import CoefficientEncoding42
import MaskEncoding42
import I3InitialClaim

/-!
# Stage 5–6 Callback Equivalences Part 2 (`R2LRepairCallbacksA2`)

Closes the Stage 6 `s57MaskSum = maskSum23` (and `PublicCoefficients42` / `semantic_columns`
readback) part of Work Order Item 3:
1. `variant_coefficients_s2_qm31` & `publicCoefficients42_native_s2`: proves
   `I3.PublicCoefficients42 (extraCoefficients Native.g.order Native.g.first) .S2`.
2. `semantic_columns_eq_model_cols`: exact readback of `host_semantic.semantic_columns` aligned
   with a 29-lane `Columns PTOP.Satisfier.F 10` model table.
3. `s57MaskSumOfHs_eq_row14` & `s57MaskSum_eq_maskSum23`: proves `s57MaskSum = maskSum23`
   unconditionally for any helper list `hs` directly via `I3.initial_claim_arithmetic`,
   `I3.rows_mask_sum_total`, `I3.row_mask_value_polynomial`, `I3.selectedMaskMap41` linearity,
   `I3.extraSidePolynomial_eval`, and `cube_add`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.TraceModelP PTOP.TracePhysP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P

attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local irreducible] I3.emittedCoefficients42 I3.selectedMaskPolynomial

local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited (alloc.vec.Vec aspis_core.field.QM31) := ⟨alloc.vec.Vec.new _⟩

private theorem mrep_symm_absQM31_eq_qm31ToQ4 (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    MRep.symm (absQM31 q) = qm31ToQ4 q := by
  funext k
  apply Fin.ext
  have h1 := qm31_rep_limbs_val q k
  have h2 : (qm31ToQ4 q k).val =
      match k with
      | ⟨0, _⟩ => q.c0.a.val % 2147483647
      | ⟨1, _⟩ => q.c0.b.val % 2147483647
      | ⟨2, _⟩ => q.c1.a.val % 2147483647
      | ⟨3, _⟩ => q.c1.b.val % 2147483647 := by
    fin_cases k <;> rfl
  rw [h1, h2]
  have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
  rcases hq with ⟨⟨h0, h1'⟩, ⟨h2', h3'⟩⟩
  unfold CanonM31 at h0 h1' h2' h3'
  rw [hP] at h0 h1' h2' h3'
  fin_cases k <;> simp [Nat.mod_eq_of_lt, h0, h1', h2', h3']

private theorem absQM31_eq_iff_of_canon_cb {a b : aspis_core.field.QM31}
    (ha : CanonQM31 a) (hb : CanonQM31 b) :
    absQM31 a = absQM31 b ↔ a = b := by
  constructor
  · intro h
    have hq : qm31ToQ4 a = qm31ToQ4 b := by
      rw [← mrep_symm_absQM31_eq_qm31ToQ4 a ha, ← mrep_symm_absQM31_eq_qm31ToQ4 b hb, h]
    rw [← q4ToQM31_qm31ToQ4_of_canon ha, ← q4ToQM31_qm31ToQ4_of_canon hb, hq]
  · intro h; rw [h]

private theorem canon_emittedRep42 (x : MF) : CanonQM31 (I3.emittedRep42 x) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ZMod.val_lt x.re.re
  · exact ZMod.val_lt x.re.im
  · exact ZMod.val_lt x.im.re
  · exact ZMod.val_lt x.im.im

/-! ## 1. `PublicCoefficients42` for Native `S2` (`extraCoefficients Native.g.order Native.g.first`) -/

private theorem toGlueCanonQM31_a2 {q : aspis_core.field.QM31} (hq : CanonQM31 q) :
    PTOP.R2L.Glue.CanonQM31 q :=
  ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩

theorem variant_coefficients_s2_qm31 (platform : I1.PlatformWord64)
    (rows : Array aspis_core.field.QM31 1024#usize) :
    ∃ out, transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 rows = ok out ∧
      ∀ j (hj : j < 1024), out.val[j]! = rows.val[(ProtocolRecords.s2Row ⟨j, hj⟩).val]! := by
  have h1024v : (1024#usize).val = 1024 := rfl
  have hrows_len : rows.val.length = 1024 := by simp [h1024v]
  unfold transport.Variant.coefficients
  have hspec := core.array.from_fn.spec_getElem! 1024#usize
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      aspis_core.field.QM31.Insts.CoreMarkerCopy)
    (inv := fun _ st => st = (rows, transport.Variant.S2))
    (post := fun j v => ∀ hj : j < 1024, v = rows.val[(ProtocolRecords.s2Row ⟨j, hj⟩).val]!)
    (rows, transport.Variant.S2) rfl (by
      intro i st hi hst
      subst hst
      have hi' : i.val < 1024 := by omega
      obtain ⟨r, hr_eq, hr_val⟩ := variant_row_s2_eq platform i hi'
      have hidx : Array.index_usize rows r = ok rows.val[(ProtocolRecords.s2Row ⟨i.val, hi'⟩).val]! := by
        obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec rows r
          (by change r.val < rows.val.length; rw [hr_val, hrows_len]; exact (ProtocolRecords.s2Row ⟨i.val, hi'⟩).isLt))
        rw [hx, hxv]; congr 1
        rw [← getElem!_pos rows.val _ (by rw [hr_val, hrows_len]; exact (ProtocolRecords.s2Row ⟨i.val, hi'⟩).isLt), hr_val]
      simp only [transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut]
      simp [WP.uncurry', hr_eq, hidx, bind_ok, WP.spec_ok]
      rfl)
  obtain ⟨out, hout_eq, hout_get⟩ := I2.spec_to_ok29 hspec
  exact ⟨out, hout_eq, fun j hj => by simpa [Array.getElem!_Nat_eq] using hout_get j (by omega) hj⟩

theorem rowBits42_eq_physicalRow (r : Fin 1024) :
    I3.rowBits42 r = TraceModelP.physicalRow r := by
  funext i
  unfold I3.rowBits42 TraceModelP.physicalRow
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : (r.val / 2 ^ (9 - i.val)) % 2 = 0
  · simp [h]
  · have h1 : (r.val / 2 ^ (9 - i.val)) % 2 = 1 := by omega
    simp [h1]

theorem publicCoefficients42_native_s2 (platform : I1.PlatformWord64) :
    I3.PublicCoefficients42 (extraCoefficients Native.g.order Native.g.first) .S2 := by
  intro column i
  obtain ⟨out, hout, hout_v⟩ := variant_coefficients_s2_qm31 platform (I3.coefficientRows42 column)
  rw [I3.emittedCoefficients42_of_ok .S2 column out hout]
  have hi1024 : i.val < 1024 := by omega
  have h1024v : (1024#usize).val = 1024 := rfl
  have hout_len : out.val.length = 1024 := by simpa [h1024v] using out.property
  have hget : out.val[i.val]! = (I3.coefficientRows42 column).val[(ProtocolRecords.s2Row ⟨i.val, hi1024⟩).val]! := by
    have h1 := hout_v i.val hi1024
    have hlen_cr : (I3.coefficientRows42 column).val.length = 1024 := by
      simpa [h1024v] using (I3.coefficientRows42 column).property
    simp only [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i.val < out.val.length),
      List.getElem?_eq_getElem (by rw [hlen_cr]; exact (ProtocolRecords.s2Row ⟨i.val, hi1024⟩).isLt),
      Option.getD_some] at h1 ⊢
    exact h1
  rw [hget]
  have hcr : absQM31 (I3.coefficientRows42 column).val[(ProtocolRecords.s2Row ⟨i.val, hi1024⟩).val]! =
      column (I3.rowBits42 (ProtocolRecords.s2Row ⟨i.val, hi1024⟩)) := by
    rw [← Array.getElem!_Nat_eq]
    exact I3.emittedArray42_cell (fun r : Fin 1024 => column (I3.rowBits42 r)) 1024#usize rfl
      (ProtocolRecords.s2Row ⟨i.val, hi1024⟩)
  rw [hcr, rowBits42_eq_physicalRow]
  rfl

/-! ## 2. `semantic_columns` Readback & `s57MaskSum = maskSum23` -/

/-- Exact readback of `host_semantic.semantic_columns` on canonical `(noised_c1, mask_only, h1, g_arr, d_arr)`
aligned with `C : Columns MF 10` on all 29 lanes. -/
theorem semantic_columns_eq_model_cols (platform : I1.PlatformWord64)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (h1 g_arr d_arr : Array aspis_core.field.QM31 1024#usize)
    (hnc_len : ∀ l < 16, (noised_c1.c1[l]!).val.length = 1024)
    (hnc_can : ∀ l < 16, ∀ r < 1024, CanonM31 (noised_c1.c1[l]!).val[r]!)
    (hmo_len : ∀ c < 10, (mask_only[c]!).val.length = 1024)
    (hmo_can : ∀ c < 10, ∀ r < 1024, CanonM31 (mask_only[c]!).val[r]!)
    (hh1_can : ∀ r < 1024, CanonQM31 h1.val[r]!)
    (hg_can : ∀ r < 1024, CanonQM31 g_arr.val[r]!)
    (hd_can : ∀ r < 1024, CanonQM31 d_arr.val[r]!)
    (C : Columns MF 10)
    (hnc_m : ∀ (l : Fin 16) (r : Fin 1024),
      (((noised_c1.c1[l.val]!).val[r.val]!.val : Nat) : MF) = C ⟨l.val, by omega⟩ (TracePhysP.physEquiv r))
    (hmo_m : ∀ (c : Fin 10) (r : Fin 1024),
      (((mask_only[c.val]!).val[r.val]!.val : Nat) : MF) = C ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv r))
    (hh1_m : ∀ r : Fin 1024, absQM31 h1.val[r.val]! = C 26 (TracePhysP.physEquiv r))
    (hg_m : ∀ r : Fin 1024, absQM31 g_arr.val[r.val]! = C 27 (TracePhysP.physEquiv r))
    (hd_m : ∀ r : Fin 1024, absQM31 d_arr.val[r.val]! = C 28 (TracePhysP.physEquiv r)) :
    ∃ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (cols : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize),
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
          oracleDigest realBackendCommitments) (noised_c1, mask_only) = ok c1 ∧
      host_semantic.semantic_columns c1 h1 g_arr d_arr = ok cols ∧
      I3.ColumnShape cols ∧
      (∀ l < 29, ∀ x ∈ (cols.val[l]!).val, CanonQM31 x) ∧
      (∀ (l : Fin 29) (r : Fin 1024),
        absQM31 (cols.val[l.val]!).val[r.val]! = C l (TracePhysP.physEquiv r)) := by
  obtain ⟨c1, hc1⟩ := build_with_material_from_fn_total platform noised_c1 mask_only
  obtain ⟨hc1_lo, hc1_hi⟩ := build_with_material_c1_eq oracleDigest realBackendCommitments
    platform noised_c1 mask_only c1 hc1
  have hc1_len : ∀ l < 26, (c1[l]!).val.length = 1024 := fun l hl => by
    rw [Array.getElem!_Nat_eq]
    by_cases h16 : l < 16
    · rw [hc1_lo l h16]; simpa [Array.getElem!_Nat_eq] using hnc_len l h16
    · rw [hc1_hi l (by omega) hl]; simpa [Array.getElem!_Nat_eq] using hmo_len (l - 16) (by omega)
  have hc1_can : ∀ l < 26, ∀ r < 1024, CanonM31 (c1.val[l]!).val[r]! := fun l hl r hr => by
    by_cases h16 : l < 16
    · rw [hc1_lo l h16]; simpa [Array.getElem!_Nat_eq] using hnc_can l h16 r hr
    · rw [hc1_hi l (by omega) hl]; simpa [Array.getElem!_Nat_eq] using hmo_can (l - 16) (by omega) r hr
  obtain ⟨cols, hcols_ok⟩ := semantic_columns_total platform c1 hc1_len h1 g_arr d_arr
  have hlane := I3.semantic_columns_lane23 c1 h1 g_arr d_arr cols (fun i hi => by have := hc1_len i hi; omega) hcols_ok
  have hh1_col := I3.semantic_columns_h1_26 c1 h1 g_arr d_arr cols hcols_ok
  obtain ⟨hg_col, hd_col⟩ := I3.semantic_columns_gd36 c1 h1 g_arr d_arr cols hcols_ok
  have h1024v : (1024#usize).val = 1024 := rfl
  have hcols_len : ∀ l < 29, (cols.val[l]!).val.length = 1024 := by
    intro l hl
    by_cases h26 : l < 26
    · rw [← Array.getElem!_Nat_eq, hlane l h26, List.length_map]; exact hc1_len l h26
    · by_cases heq26 : l = 26
      · rw [heq26, ← Array.getElem!_Nat_eq, hh1_col]; simp [h1024v]
      · by_cases heq27 : l = 27
        · rw [heq27, ← Array.getElem!_Nat_eq, hg_col]; simp [h1024v]
        · have heq28 : l = 28 := by omega
          rw [heq28, ← Array.getElem!_Nat_eq, hd_col]; simp [h1024v]
  have hcols_can : ∀ l < 29, ∀ x ∈ (cols.val[l]!).val, CanonQM31 x := by
    intro l hl x hx
    by_cases h26 : l < 26
    · rw [← Array.getElem!_Nat_eq, hlane l h26, List.mem_map] at hx
      obtain ⟨m, hm_mem, rfl⟩ := hx
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hm_mem
      have hr1024 : r < 1024 := by have := hc1_len l h26; omega
      have hcm : CanonM31 (c1.val[l]!).val[r]! := hc1_can l h26 r hr1024
      rw [← getElem!_pos _ r hr, Array.getElem!_Nat_eq]
      unfold I3.nativeLiftM31
      have hz0 : CanonM31 aspis_core.field.M31.ZERO := by
        unfold CanonM31 aspis_core.field.M31.ZERO; decide
      exact ⟨⟨hcm, hz0⟩, ⟨hz0, hz0⟩⟩
    · by_cases heq26 : l = 26
      · rw [heq26, ← Array.getElem!_Nat_eq, hh1_col] at hx
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
        have hr1024 : r < 1024 := by have := h1.property; omega
        rw [← getElem!_pos _ r hr]; exact hh1_can r hr1024
      · by_cases heq27 : l = 27
        · rw [heq27, ← Array.getElem!_Nat_eq, hg_col] at hx
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
          have hr1024 : r < 1024 := by have := g_arr.property; omega
          rw [← getElem!_pos _ r hr]; exact hg_can r hr1024
        · have heq28 : l = 28 := by omega
          rw [heq28, ← Array.getElem!_Nat_eq, hd_col] at hx
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
          have hr1024 : r < 1024 := by have := d_arr.property; omega
          rw [← getElem!_pos _ r hr]; exact hd_can r hr1024
  have hcols_shape : I3.ColumnShape cols := by
    intro col hcol
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hcol
    have hl29 : l < 29 := by
      have h29 : (29#usize).val = 29 := rfl
      have hlen := cols.property; rw [h29] at hlen; omega
    rw [← getElem!_pos cols.val l hl]
    exact ⟨hcols_len l hl29, hcols_can l hl29⟩
  refine ⟨c1, cols, hc1, hcols_ok, hcols_shape, hcols_can, fun l r => ?_⟩
  by_cases h26 : l.val < 26
  · have hlen_c := hc1_len l.val h26
    rw [← Array.getElem!_Nat_eq, hlane l.val h26,
        getElem!_pos _ r.val (by rw [List.length_map, hlen_c]; exact r.isLt),
        List.getElem_map, ← getElem!_pos _ r.val (by rw [hlen_c]; exact r.isLt), Array.getElem!_Nat_eq]
    have hemb : absQM31 (I3.nativeLiftM31 (c1.val[l.val]!).val[r.val]!) =
        (((c1.val[l.val]!).val[r.val]!.val : Nat) : MF) := by
      rw [natCast_m31_eq_embed_absM31]
      unfold I3.nativeLiftM31 absQM31 absCM31 FieldInstanceVb.embed
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp [absM31, aspis_core.field.M31.ZERO]
    rw [hemb]
    by_cases h16 : l.val < 16
    · rw [hc1_lo l.val h16]
      have hm := hnc_m ⟨l.val, h16⟩ r
      have hl_eq : (⟨l.val, by omega⟩ : Fin 29) = l := Fin.ext rfl
      rw [hl_eq] at hm
      have hm' : (((noised_c1.c1.val[l.val]!).val[r.val]!.val : Nat) : MF) = C l (TracePhysP.physEquiv r) := by
        simpa only [Array.getElem!_Nat_eq] using hm
      exact hm'
    · rw [hc1_hi l.val (by omega) h26]
      have hm := hmo_m ⟨l.val - 16, by omega⟩ r
      have hl_eq : (⟨16 + (l.val - 16), by omega⟩ : Fin 29) = l := Fin.ext (by simp; omega)
      rw [hl_eq] at hm
      have hm' : (((mask_only.val[l.val - 16]!).val[r.val]!.val : Nat) : MF) = C l (TracePhysP.physEquiv r) := by
        simpa only [Array.getElem!_Nat_eq] using hm
      exact hm'
  · by_cases heq26 : l.val = 26
    · have hl_eq : l = 26 := Fin.ext heq26
      rw [hl_eq, ← Array.getElem!_Nat_eq]
      have h26v : (26 : Fin 29).val = 26 := rfl
      rw [h26v, hh1_col]; exact hh1_m r
    · by_cases heq27 : l.val = 27
      · have hl_eq : l = 27 := Fin.ext heq27
        rw [hl_eq, ← Array.getElem!_Nat_eq]
        have h27v : (27 : Fin 29).val = 27 := rfl
        rw [h27v, hg_col]; exact hg_m r
      · have hl_eq : l = 28 := Fin.ext (by omega)
        rw [hl_eq, ← Array.getElem!_Nat_eq]
        have h28v : (28 : Fin 29).val = 28 := rfl
        rw [h28v, hd_col]; exact hd_m r

private theorem dite_choose_eq_a2 {α : Type} (r : Result α) (x d : α) (hr : r = ok x) :
    (open Classical in if h : ∃ y, r = ok y then Classical.choose h else d) = x := by
  open Classical in
  have hex : ∃ y, r = ok y := ⟨x, hr⟩
  rw [dite_eq_left hex]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans hr)

private theorem q4ListToArray1024_canon_a2 (hs : List Q4) (r : Nat) (hr : r < 1024) :
    CanonQM31 (q4ListToArray1024 hs).val[r]! := by
  have hval : (q4ListToArray1024 hs).val =
      (List.range 1024).map fun i => q4ToQM31 (hs.getD i Semantic.zero) :=
    Array.from_val _ _
  rw [getElem!_pos _ r (by rw [hval, List.length_map, List.length_range]; exact hr)]
  simp only [hval, List.getElem_map, List.getElem_range]
  exact q4ToQM31_canon _

attribute [local irreducible] q4ListToArray1024

private theorem dite_choose_qm31_eq_a2 (r : Result aspis_core.field.QM31) (q : aspis_core.field.QM31)
    (hr : r = ok q) :
    (open Classical in if h : ∃ y, r = ok y then qm31ToQ4 (Classical.choose h) else Semantic.zero) =
      qm31ToQ4 q := by
  open Classical in
  have hex : ∃ y, r = ok y := ⟨q, hr⟩
  rw [dite_eq_left hex]
  exact congrArg qm31ToQ4 (Result.ok_injective ((Classical.choose_spec hex).symm.trans hr))

private theorem s57MaskSumOfHs_of_steps
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize) (hs : List Q4)
    {c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize}
    {cols : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {dc : Array aspis_core.field.QM31 1024#usize}
    {total q0 q1 s1 q2 q3 s2 : aspis_core.field.QM31}
    (hc1 : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest realBackendCommitments) (noised_c1, mask_only) = ok c1)
    (hcols : host_semantic.semantic_columns c1 (q4ListToArray1024 hs) g_arr d_arr = ok cols)
    (hdc : transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr = ok dc)
    (htotal : host_semantic.rows_mask_sum cols = ok total)
    (hq0 : host_semantic.side_fold dc 0#usize = ok q0)
    (hq1 : aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1)
    (hs1 : aspis_core.field.QM31.add total q1 = ok s1)
    (hq2 : host_semantic.side_fold dc 1#usize = ok q2)
    (hq3 : aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3)
    (hs2 : aspis_core.field.QM31.add s1 q3 = ok s2) :
    s57MaskSumOfHs noised_c1 mask_only d_arr g_arr hs = qm31ToQ4 s2 := by
  unfold s57MaskSumOfHs
  apply dite_choose_qm31_eq_a2
  rw [hc1]; simp only [bind_ok]
  rw [hcols]; simp only [bind_ok]
  rw [hdc]; simp only [bind_ok]
  rw [htotal]; simp only [bind_ok]
  rw [hq0]; simp only [bind_ok]
  rw [hq1]; simp only [bind_ok]
  rw [hs1]; simp only [bind_ok]
  rw [hq2]; simp only [bind_ok]
  rw [hq3]; simp only [bind_ok]
  exact hs2

private theorem mle_at_bool_a2 {n : Nat} (v : Column AspisV8R15.ExactTowerBase.QM31Exact n)
    (b : Fin n → Bool) :
    mle v (List.ofFn fun i : Fin n => if b i then (1 : AspisV8R15.ExactTowerBase.QM31Exact) else 0) = v b := by
  have hget : ∀ i : Fin n,
      (List.ofFn fun j : Fin n => if b j then (1 : AspisV8R15.ExactTowerBase.QM31Exact) else 0).getD i.val 0 =
        if b i then 1 else 0 := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
      Option.getD_some, List.getElem_ofFn]
  unfold mle
  rw [Finset.sum_eq_single b]
  · have hprod : (∏ i : Fin n,
        if b i then (List.ofFn fun j : Fin n => if b j then (1 : AspisV8R15.ExactTowerBase.QM31Exact) else 0).getD i.val 0
        else 1 - (List.ofFn fun j : Fin n => if b j then (1 : AspisV8R15.ExactTowerBase.QM31Exact) else 0).getD i.val 0) = 1 := by
      apply Finset.prod_eq_one; intro i _
      rw [hget i]; cases b i <;> simp
    rw [hprod, one_mul]
  · intro row _ hne
    have hex : ∃ i : Fin n, row i ≠ b i := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j : Fin n,
        if row j then (List.ofFn fun k : Fin n => if b k then (1 : AspisV8R15.ExactTowerBase.QM31Exact) else 0).getD j.val 0
        else 1 - (List.ofFn fun k : Fin n => if b k then (1 : AspisV8R15.ExactTowerBase.QM31Exact) else 0).getD j.val 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hget i]; cases hri : row i <;> cases hbi : b i <;> simp_all
    rw [hzero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ b) h

private def rowBitsList (n r : Nat) : List AspisV8R15.ExactTowerBase.QM31Exact :=
  List.ofFn fun i : Fin n => if (r / 2 ^ (n - 1 - i.val)) % 2 = 0 then 0 else 1

private theorem rowBitsList_succ_lo (n r : Nat) (hr : r < 2 ^ n) :
    rowBitsList (n + 1) r = 0 :: rowBitsList n r := by
  apply List.ext_getElem (by simp [rowBitsList])
  intro k hk1 hk2
  simp only [rowBitsList, List.length_ofFn] at hk1
  cases k with
  | zero =>
    have hdiv : r / 2 ^ n = 0 := Nat.div_eq_of_lt hr
    simp [rowBitsList, hdiv]
  | succ j =>
    have hsub : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
    simp only [rowBitsList, List.getElem_cons_succ, List.getElem_ofFn, hsub]

private theorem rowBitsList_succ_hi (n r : Nat) (hr : r < 2 ^ n) :
    rowBitsList (n + 1) (2 ^ n + r) = 1 :: rowBitsList n r := by
  apply List.ext_getElem (by simp [rowBitsList])
  intro k hk1 hk2
  simp only [rowBitsList, List.length_ofFn] at hk1
  cases k with
  | zero =>
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hdiv : (2 ^ n + r) / 2 ^ n = 1 := by
      rw [Nat.add_div_left r hpos, Nat.div_eq_of_lt hr]
    simp [rowBitsList, hdiv]
  | succ j =>
    have hj : j < n := by omega
    have hsub : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
    have hpow : 2 ^ n = 2 ^ (n - 1 - j) * 2 ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (n - 1 - j) := Nat.two_pow_pos _
    have hdiv : (2 ^ n + r) / 2 ^ (n - 1 - j) = 2 ^ (j + 1) + r / 2 ^ (n - 1 - j) := by
      rw [hpow, Nat.mul_add_div hpos]
    have hmod : ((2 ^ n + r) / 2 ^ (n - 1 - j)) % 2 = (r / 2 ^ (n - 1 - j)) % 2 := by
      rw [hdiv, pow_succ', Nat.mul_add_mod]
    simp only [rowBitsList, List.getElem_cons_succ, List.getElem_ofFn, hsub, hmod]

private theorem cube_eq_sum_range_bits (n : Nat)
    (f : List AspisV8R15.ExactTowerBase.QM31Exact → AspisV8R15.ExactTowerBase.QM31Exact) :
    cube n f = ∑ r ∈ Finset.range (2 ^ n), f (rowBitsList n r) := by
  induction n generalizing f with
  | zero =>
    have h0 : rowBitsList 0 0 = [] := rfl
    simp [cube, h0]
  | succ n ih =>
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [h2, Finset.sum_range_add]
    change cube n (fun s => f (0 :: s)) + cube n (fun s => f (1 :: s)) = _
    rw [ih (fun s => f (0 :: s)), ih (fun s => f (1 :: s))]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro r hr
      rw [rowBitsList_succ_lo n r (Finset.mem_range.mp hr)]
    · apply Finset.sum_congr rfl; intro r hr
      rw [rowBitsList_succ_hi n r (Finset.mem_range.mp hr)]

private theorem cube_last2_extra (k : Nat)
    (f g : AspisV8R15.ExactTowerBase.QM31Exact → AspisV8R15.ExactTowerBase.QM31Exact) :
    cube (k + 2) (fun x => f (x.getD k 0) + g (x.getD (k + 1) 0)) =
      (2 ^ (k + 1) : AspisV8R15.ExactTowerBase.QM31Exact) * (f 0 + f 1) +
      (2 ^ (k + 1) : AspisV8R15.ExactTowerBase.QM31Exact) * (g 0 + g 1) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, cube, List.getD_cons_zero, List.getD_cons_succ]
    ring
  | succ k ih =>
    change cube (k + 2) (fun x => f ((0 :: x).getD (k + 1) 0) + g ((0 :: x).getD (k + 2) 0)) +
        cube (k + 2) (fun x => f ((1 :: x).getD (k + 1) 0) + g ((1 :: x).getD (k + 2) 0)) = _
    simp only [List.getD_cons_succ]
    rw [ih, pow_succ]
    ring

private theorem selectedMaskMap41_eval_zero (pt : List AspisV8R15.ExactTowerBase.QM31Exact)
    (vals : Fin 29 → AspisV8R15.ExactTowerBase.QM31Exact) :
    (I3.selectedMaskMap41 (fun i => Polynomial.C (pt.getD i 0))
        (fun l => Polynomial.C (vals l))).eval 0 =
      ∑ l : Fin 29, I3.publicWeight42 l pt * vals l := by
  have hv : (fun l : Fin 29 => Polynomial.C (vals l)) =
      ∑ l : Fin 29, Polynomial.C (vals l) • Pi.single l (1 : Polynomial AspisV8R15.ExactTowerBase.QM31Exact) := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hv, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro l _
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rfl

private theorem list_getElem!_irrel_qm31_a2 (l : List aspis_core.field.QM31) (i : Nat) (hi : i < l.length)
    (h1 h2 : Inhabited aspis_core.field.QM31) :
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      List.instGetElem?NatLtLength h1 l i =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      List.instGetElem?NatLtLength h2 l i := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem mrep_symm_congr (a b : AspisV8R15.ExactTowerBase.QM31Exact) (h : a = b) :
    MRep.symm a = MRep.symm b := by subst h; rfl

/-- Equality of `s57MaskSumOfHs` with `MRep.symm (row14 Native.g.w (extraCoefficients Native.g.order Native.g.first) C)`
for any canonical `(noised_c1, mask_only, d_arr, g_arr)` aligned with `C` on lanes `0..25`, `27`, `28`
(note `row14` is blind to lane `26` because `Native.g.w 26 = 0`). -/
theorem s57MaskSumOfHs_eq_row14 (platform : I1.PlatformWord64)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (hnc_len : ∀ l < 16, (noised_c1.c1[l]!).val.length = 1024)
    (hnc_can : ∀ l < 16, ∀ r < 1024, CanonM31 (noised_c1.c1[l]!).val[r]!)
    (hmo_len : ∀ c < 10, (mask_only[c]!).val.length = 1024)
    (hmo_can : ∀ c < 10, ∀ r < 1024, CanonM31 (mask_only[c]!).val[r]!)
    (hg_can : ∀ r < 1024, CanonQM31 g_arr.val[r]!)
    (hd_can : ∀ r < 1024, CanonQM31 d_arr.val[r]!)
    (C : Columns AspisV8R15.ExactTowerBase.QM31Exact 10)
    (hnc_m : ∀ (l : Fin 16) (r : Fin 1024),
      (((noised_c1.c1[l.val]!).val[r.val]!.val : Nat) : AspisV8R15.ExactTowerBase.QM31Exact) =
        C ⟨l.val, by omega⟩ (TracePhysP.physEquiv r))
    (hmo_m : ∀ (c : Fin 10) (r : Fin 1024),
      (((mask_only[c.val]!).val[r.val]!.val : Nat) : AspisV8R15.ExactTowerBase.QM31Exact) =
        C ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv r))
    (hg_m : ∀ r : Fin 1024, absQM31 g_arr.val[r.val]! = C 27 (TracePhysP.physEquiv r))
    (hd_m : ∀ r : Fin 1024, absQM31 d_arr.val[r.val]! = C 28 (TracePhysP.physEquiv r))
    (hs : List Q4) :
    s57MaskSumOfHs noised_c1 mask_only d_arr g_arr hs =
      MRep.symm (row14 Native.g.w (extraCoefficients Native.g.order Native.g.first) C) := by
  let h1 := q4ListToArray1024 hs
  have hh1_can : ∀ r < 1024, CanonQM31 h1.val[r]! := q4ListToArray1024_canon_a2 hs
  let C' : Columns AspisV8R15.ExactTowerBase.QM31Exact 10 := fun l row =>
    if l = 26 then absQM31 h1.val[(TracePhysP.physEquiv.symm row).val]! else C l row
  obtain ⟨c1, cols, hc1, hcols_ok, hcols_shape, hcols_can, hcols_m⟩ :=
    semantic_columns_eq_model_cols platform noised_c1 mask_only h1 g_arr d_arr
      hnc_len hnc_can hmo_len hmo_can hh1_can hg_can hd_can C'
      (fun l r => by simp only [C', show (⟨l.val, by omega⟩ : Fin 29) ≠ 26 by intro h; have := congrArg Fin.val h; simp at this; omega, ↓reduceIte]; exact hnc_m l r)
      (fun c r => by simp only [C', show (⟨16 + c.val, by omega⟩ : Fin 29) ≠ 26 by intro h; have := congrArg Fin.val h; simp at this; omega, ↓reduceIte]; exact hmo_m c r)
      (fun r => by simp only [C', ↓reduceIte, TracePhysP.physEquiv.symm_apply_apply])
      (fun r => by simp only [C', show (27 : Fin 29) ≠ 26 by decide, ↓reduceIte]; exact hg_m r)
      (fun r => by simp only [C', show (28 : Fin 29) ≠ 26 by decide, ↓reduceIte]; exact hd_m r)
  obtain ⟨dc, hdc_ok, hdc_v⟩ := variant_coefficients_s2_qm31 platform d_arr
  have hdc_can : ∀ y ∈ dc.val, CanonQM31 y := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have h1024 : (1024#usize).val = 1024 := rfl
    have hj1024 : j < 1024 := by have hlen := dc.property; rw [h1024] at hlen; omega
    rw [← getElem!_pos dc.val j hj, hdc_v j hj1024]
    exact hd_can _ (ProtocolRecords.s2Row ⟨j, hj1024⟩).isLt
  obtain ⟨total, htotal⟩ := rows_mask_sum_total_ok platform cols hcols_shape
  obtain ⟨q0, hq0⟩ := side_fold_total_ok platform dc 0#usize (by rw [show (0#usize).val = 0 from rfl]; omega)
  obtain ⟨q1, hq1⟩ := qm31_mul_m31_total_any q0 512#u32
  obtain ⟨s1, hs1⟩ := qm31_add_total_any total q1
  obtain ⟨q2, hq2⟩ := side_fold_total_ok platform dc 1#usize (by rw [show (1#usize).val = 1 from rfl]; omega)
  obtain ⟨q3, hq3⟩ := qm31_mul_m31_total_any q2 512#u32
  obtain ⟨s2, hs2⟩ := qm31_add_total_any s1 q3
  obtain ⟨cs2, hs2_eq⟩ := I3.initial_claim_arithmetic platform cols hcols_shape dc hdc_can
    total q0 q1 q2 q3 s1 s2 htotal hq0 hq1 hs1 hq2 hq3 hs2
  have hs57_eq : s57MaskSumOfHs noised_c1 mask_only d_arr g_arr hs = qm31ToQ4 s2 :=
    s57MaskSumOfHs_of_steps noised_c1 mask_only d_arr g_arr hs
      hc1 hcols_ok hdc_ok htotal hq0 hq1 hs1 hq2 hq3 hs2
  rw [hs57_eq, ← mrep_symm_absQM31_eq_qm31ToQ4 s2 cs2]
  have hval_eq : absQM31 s2 = row14 Native.g.w (extraCoefficients Native.g.order Native.g.first) C := by
    -- Part 1: `absQM31 total = cube 10 (fun x => mask Native.g.w C x)`
    obtain ⟨_, htot_sum, hrow_ok⟩ := I3.rows_mask_sum_total platform cols hcols_shape total htotal
    have hpart1 : absQM31 total = cube 10 (fun x => mask Native.g.w C x) := by
      rw [htot_sum, cube_eq_sum_range_bits 10]
      change ∑ r ∈ Finset.range 1024, _ = ∑ r ∈ Finset.range 1024, _
      apply Finset.sum_congr rfl; intro r hr
      have hr1024 : r < 1024 := Finset.mem_range.mp hr
      obtain ⟨qv, hqv⟩ := hrow_ok r hr1024
      rw [I3.rowVal_eq cols (I2.usizen9 r) qv hqv]
      have hur : (I2.usizen9 r).val = r := I2.usizen9_val r (by omega)
      have hrb_eq : rowBitsList 10 r =
          List.ofFn (fun i : Fin 10 => if TracePhysP.physEquiv ⟨r, hr1024⟩ i then (1 : AspisV8R15.ExactTowerBase.QM31Exact) else 0) := by
        unfold rowBitsList
        congr 1; funext i
        have hb := congrFun (rowBits42_eq_physicalRow ⟨r, hr1024⟩) i
        have hpe : TracePhysP.physEquiv ⟨r, hr1024⟩ = TraceModelP.physicalRow ⟨r, hr1024⟩ := rfl
        rw [hpe, ← hb]; unfold I3.rowBits42
        by_cases h0 : (r / 2 ^ (9 - i.val)) % 2 = 0 <;> simp [h0]
      have hpt_at : ∀ i < 10, (rowBitsList 10 r).getD i 0 = I3.rowBit r i := by
        intro i hi
        unfold rowBitsList I3.rowBit
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), Option.getD_some,
          List.getElem_ofFn]
      have hrmp := (I3.row_mask_value_polynomial platform cols hcols_shape (I2.usizen9 r) (by rw [hur]; exact hr1024)
        qv hqv
        (fun i => Polynomial.C (C' (I3.maskIndex41 i) (TracePhysP.physEquiv ⟨r, hr1024⟩)))
        (fun i => Polynomial.C (C' (I3.maskIndex41 (16 + i)) (TracePhysP.physEquiv ⟨r, hr1024⟩)))
        (fun i => Polynomial.C ((rowBitsList 10 r).getD i 0))
        (Polynomial.C (C' 27 (TracePhysP.physEquiv ⟨r, hr1024⟩)))
        0
        (fun i hi => by
          rw [Polynomial.eval_C, hur, Array.getElem!_Nat_eq]
          have hm := hcols_m ⟨i, by omega⟩ ⟨r, hr1024⟩
          rw [hm]; congr 1; apply Fin.ext; simp [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : i < 29)])
        (fun i hi => by
          rw [Polynomial.eval_C, hur, Array.getElem!_Nat_eq]
          have hm := hcols_m ⟨16 + i, by omega⟩ ⟨r, hr1024⟩
          rw [hm]; congr 1; apply Fin.ext; simp [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : 16 + i < 29)])
        (fun i hi => by rw [Polynomial.eval_C, hur, hpt_at i hi])
        (by
          rw [Polynomial.eval_C, hur, Array.getElem!_Nat_eq]
          exact (hcols_m 27 ⟨r, hr1024⟩).symm)).2
      have hmap_eq : I3.selectedMaskPolynomial
          (fun i => Polynomial.C (C' (I3.maskIndex41 i) (TracePhysP.physEquiv ⟨r, hr1024⟩)))
          (fun i => Polynomial.C (C' (I3.maskIndex41 (16 + i)) (TracePhysP.physEquiv ⟨r, hr1024⟩)))
          (Polynomial.C (C' 27 (TracePhysP.physEquiv ⟨r, hr1024⟩)))
          (fun i => Polynomial.C ((rowBitsList 10 r).getD i 0)) =
        I3.selectedMaskMap41 (fun i => Polynomial.C ((rowBitsList 10 r).getD i 0))
          (fun l => Polynomial.C (C' l (TracePhysP.physEquiv ⟨r, hr1024⟩))) := rfl
      rw [hrmp, hmap_eq, selectedMaskMap41_eval_zero]
      unfold mask
      apply Finset.sum_congr rfl; intro l _
      have hw_eq : Native.g.w l (rowBitsList 10 r) = I3.publicWeight42 l (rowBitsList 10 r) := rfl
      rw [hw_eq]
      by_cases hl : l = 26
      · subst hl
        have hw26 : I3.publicWeight42 26 (rowBitsList 10 r) = 0 := Native.weights26 (rowBitsList 10 r)
        rw [hw26, zero_mul, zero_mul]
      · rw [hrb_eq, mle_at_bool_a2]
        simp [C', hl]
    -- Part 2: `512 * (side0(0)+side0(1)) + 512 * (side1(0)+side1(1)) = cube 10 (fun x => extraL ...)`
    have hdc_coeff : ∀ k : Fin 56,
        absQM31 dc.val[k.val]! = extraCoefficients Native.g.order Native.g.first (C 28) k := by
      intro k
      rw [hdc_v k.val (by omega), hd_m (ProtocolRecords.s2Row ⟨k.val, by omega⟩)]
      rfl
    have hextra_eq : ∀ a b : AspisV8R15.ExactTowerBase.QM31Exact,
        extraL (extraCoefficients Native.g.order Native.g.first) a b (C 28) =
          (I3.extraSidePolynomial dc 0).eval a + (I3.extraSidePolynomial dc 1).eval b := by
      intro a b
      rw [I3.extraSidePolynomial_eval, I3.extraSidePolynomial_eval]
      simp only [extraL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      have h1024 : (1024#usize).val = 1024 := rfl
      have hdclen : dc.val.length = 1024 := by simpa [h1024] using dc.property
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro i _
        rw [Nat.zero_mul, Nat.zero_add]
        exact congrArg (· * a ^ i.val)
          ((hdc_coeff ⟨i.val, by omega⟩).symm.trans
            (congrArg absQM31 (list_getElem!_irrel_qm31_a2 dc.val i.val (by omega) _ _)))
      · apply Finset.sum_congr rfl; intro i _
        rw [Nat.one_mul]
        exact congrArg (· * b ^ i.val)
          ((hdc_coeff ⟨28 + i.val, by omega⟩).symm.trans
            (congrArg absQM31 (list_getElem!_irrel_qm31_a2 dc.val (28 + i.val) (by omega) _ _)))
    have hpart2 :
        512 * ((I3.extraSidePolynomial dc 0).eval 0 + (I3.extraSidePolynomial dc 0).eval 1) +
        512 * ((I3.extraSidePolynomial dc 1).eval 0 + (I3.extraSidePolynomial dc 1).eval 1) =
        cube 10 (fun x => extraL (extraCoefficients Native.g.order Native.g.first) (x.getD 8 0) (x.getD 9 0) (C 28)) := by
      have hcl := cube_last2_extra 8 (fun a => (I3.extraSidePolynomial dc 0).eval a)
        (fun b => (I3.extraSidePolynomial dc 1).eval b)
      have h512 : (2 ^ 9 : AspisV8R15.ExactTowerBase.QM31Exact) = 512 := by
        rw [show (512 : AspisV8R15.ExactTowerBase.QM31Exact) =
          ((2 ^ 9 : Nat) : AspisV8R15.ExactTowerBase.QM31Exact) by rfl, Nat.cast_pow, Nat.cast_ofNat]
      rw [h512] at hcl
      rw [← hcl]
      exact congrArg (cube 10) (funext fun x => (hextra_eq (x.getD 8 0) (x.getD 9 0)).symm)
    rw [hs2_eq, add_assoc, hpart1, hpart2, ← cube_add]
    unfold row14
    exact congrArg (cube 10) (funext fun x => by
      rw [show (10 - 2 : Nat) = 8 from rfl, show (10 - 1 : Nat) = 9 from rfl])
  exact mrep_symm_congr _ _ hval_eq

/-- **Stage 6 MaskSum Correspondence (`s57MaskSum_eq_maskSum23`)**:
`s57MaskSum` equals `maskSum23` on the SAME `ready` and any helper list `hs`. -/
theorem s57MaskSum_eq_maskSum23 (platform : I1.PlatformWord64)
    (raw : PTOP.SpecAttempt.Public PTOP.Satisfier.F PTOP.Satisfier.E
      (SemanticChallenges22 PTOP.Satisfier.F) 10 64 22)
    (layout : TraceLayoutObligation23 modelPivot (Compile.publicTemplate raw)
      (TraceModelP.elig modelPivot (Compile.publicTemplate raw)) (TraceModelP.depR modelPivot (Compile.publicTemplate raw)))
    (pre : Columns PTOP.Satisfier.F 10) (index : Nat) (variant : R0P.Variant)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (hnc_len : ∀ l < 16, (noised_c1.c1[l]!).val.length = 1024)
    (hnc_can : ∀ l < 16, ∀ r < 1024, CanonM31 (noised_c1.c1[l]!).val[r]!)
    (hmo_len : ∀ c < 10, (mask_only[c]!).val.length = 1024)
    (hmo_can : ∀ c < 10, ∀ r < 1024, CanonM31 (mask_only[c]!).val[r]!)
    (hg_can : ∀ r < 1024, CanonQM31 g_arr.val[r]!)
    (hd_can : ∀ r < 1024, CanonQM31 d_arr.val[r]!)
    (hnc_model : ∀ (l : Fin 16) (r : Fin 1024),
      (((noised_c1.c1[l.val]!).val[r.val]!.val : Nat) : PTOP.Satisfier.F) =
        columnsAt23 modelPivot (Compile.publicTemplate raw) PTOP.Satisfier.base layout PTOP.Satisfier.words PTOP.Satisfier.tower
          pre index variant (restrictReady21 ready) 0 0 ⟨l.val, by omega⟩ (TracePhysP.physEquiv r))
    (hmo_model : ∀ (c : Fin 10) (r : Fin 1024),
      (((mask_only[c.val]!).val[r.val]!.val : Nat) : PTOP.Satisfier.F) =
        columnsAt23 modelPivot (Compile.publicTemplate raw) PTOP.Satisfier.base layout PTOP.Satisfier.words PTOP.Satisfier.tower
          pre index variant (restrictReady21 ready) 0 0 ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv r))
    (hg_model : ∀ r : Fin 1024,
      MRep (qm31ToQ4 g_arr.val[r.val]!) =
        columnsAt23 modelPivot (Compile.publicTemplate raw) PTOP.Satisfier.base layout PTOP.Satisfier.words PTOP.Satisfier.tower
          pre index variant (restrictReady21 ready) 0 0 27 (TracePhysP.physEquiv r))
    (hd_model : ∀ r : Fin 1024,
      MRep (qm31ToQ4 d_arr.val[r.val]!) =
        columnsAt23 modelPivot (Compile.publicTemplate raw) PTOP.Satisfier.base layout PTOP.Satisfier.words PTOP.Satisfier.tower
          pre index variant (restrictReady21 ready) 0 0 28 (TracePhysP.physEquiv r))
    (hs : List Q4) :
    s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) hs =
      maskSum23 modelPivot (Compile.publicTemplate raw) PTOP.Satisfier.base layout PTOP.Satisfier.words PTOP.Satisfier.tower
        MRep pre index variant (restrictReady21 ready) hs :=
  s57MaskSumOfHs_eq_row14 platform noised_c1 mask_only d_arr g_arr
    hnc_len hnc_can hmo_len hmo_can hg_can hd_can
    (columnsAt23 modelPivot (Compile.publicTemplate raw) PTOP.Satisfier.base layout PTOP.Satisfier.words PTOP.Satisfier.tower
      pre index variant (restrictReady21 ready) 0 0)
    hnc_model hmo_model
    (fun r => by rw [← mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31_a2 (hg_can r.val r.isLt))]; exact hg_model r)
    (fun r => by rw [← mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31_a2 (hd_can r.val r.isLt))]; exact hd_model r)
    hs

#print axioms publicCoefficients42_native_s2
#print axioms semantic_columns_eq_model_cols
#print axioms s57MaskSumOfHs_eq_row14
#print axioms s57MaskSum_eq_maskSum23

end PTOP.R2L.Repair
end
