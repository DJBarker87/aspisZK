import R2LAttemptCCoverageBalanceModel
import R2LAttemptCCoverageExtraModel
import R2LAttemptCCoverageCell
import PlatformWord
import R2LAttemptCCoverageD

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem coverage_columns_val_list :
    prover.guard3.COVERAGE_COLUMNS.val.map (fun x => x.val) = PTOP.GuardModel.Tables.coverage := by
  unfold prover.guard3.COVERAGE_COLUMNS PTOP.GuardModel.Tables.coverage
  rfl

theorem coverage_columns_entry (j : Fin 1272) :
    (prover.guard3.COVERAGE_COLUMNS[j.val]!).val = PTOP.GuardModel.Tables.coverage.getD j.val 0 := by
  have hlen : j.val < prover.guard3.COVERAGE_COLUMNS.val.length := by
    rw [prover.guard3.COVERAGE_COLUMNS.property]; exact j.isLt
  have hmap := congrArg (fun l => l.getD j.val 0) coverage_columns_val_list
  have hget : (prover.guard3.COVERAGE_COLUMNS.val.map (fun x => x.val)).getD j.val 0 =
      (prover.guard3.COVERAGE_COLUMNS[j.val]!).val := by
    simp only [Array.getElem!_Nat_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some,
      List.getElem!_eq_getElem?_getD]
  exact hget.symm.trans hmap

set_option maxRecDepth 4096 in
theorem coverage_table_lane_bounds_all :
    PTOP.GuardModel.Tables.coverage.all
      (fun p => decide (16 ≤ p / 4096) && decide (p / 4096 ≤ 28) && decide (p / 4096 ≠ 26)) = true := by
  unfold PTOP.GuardModel.Tables.coverage
  rfl

theorem coverage_table_lane_bounds (j : Fin 1272) :
    let p := PTOP.GuardModel.Tables.coverage.getD j.val 0
    16 ≤ p / 4096 ∧ p / 4096 ≤ 28 ∧ p / 4096 ≠ 26 := by
  have hlen : PTOP.GuardModel.Tables.coverage.length = 1272 := by
    rw [← coverage_columns_val_list, List.length_map, prover.guard3.COVERAGE_COLUMNS.property]
    rfl
  have hmem : PTOP.GuardModel.Tables.coverage.getD j.val 0 ∈ PTOP.GuardModel.Tables.coverage := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have hall := List.all_eq_true.mp coverage_table_lane_bounds_all _ hmem
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hall

theorem coverage_cell_decode_vals (_platform : PlatformWord64) (packed : U32)
    (hp : packed.val / 4096 ≤ 28) :
    (coverageCellDecode packed)[0]!.val = packed.val / 4096 ∧
    (coverageCellDecode packed)[1]!.val = packed.val / 4 % 1024 ∧
    (coverageCellDecode packed)[2]!.val = packed.val % 4 := by
  unfold coverageCellDecode
  have h0 : (UScalar.cast .Usize (U32.wrapping_shr packed 12#u32)).val = packed.val / 4096 := by
    rw [PlatformWord.cast_u32_to_usize_val]
    change (packed.bv >>> (12 % 32)).toNat = packed.bv.toNat / 4096
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h1 : (UScalar.cast .Usize (U32.wrapping_shr packed 2#u32 &&& 1023#u32)).val = packed.val / 4 % 1024 := by
    rw [PlatformWord.cast_u32_to_usize_val]
    have hshr : (U32.wrapping_shr packed 2#u32).val = packed.val / 4 := by
      change (packed.bv >>> (2 % 32)).toNat = packed.bv.toNat / 4
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    let q : U32 := U32.wrapping_shr packed 2#u32
    have hq : q.bv.toNat = packed.val / 4 := hshr
    change (q.bv &&& BitVec.ofNat 32 1023).toNat = _
    rw [BitVec.toNat_and, show (BitVec.ofNat 32 1023).toNat = 2 ^ 10 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hq]
  have h2 : (UScalar.cast .Usize (packed &&& 3#u32)).val = packed.val % 4 := by
    rw [PlatformWord.cast_u32_to_usize_val]
    change (packed.bv &&& BitVec.ofNat 32 3).toNat = _
    rw [BitVec.toNat_and, show (BitVec.ofNat 32 3).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    rfl
  exact ⟨h0, h1, h2⟩

theorem coverage_cell_decode_model (platform : PlatformWord64) (j : Fin 1272) :
    let cell := coverageCellDecode prover.guard3.COVERAGE_COLUMNS[j.val]!
    16 ≤ cell[0]!.val ∧ cell[0]!.val ≤ 28 ∧ cell[0]!.val ≠ 26 ∧
    cell[1]!.val < 1024 ∧ cell[2]!.val < 4 ∧
    PTOP.GuardModel.coverageCell j =
      (cell[0]!.val, ⟨cell[1]!.val, by
        have hb := coverage_table_lane_bounds j
        have he := coverage_columns_entry j
        have hv := coverage_cell_decode_vals platform prover.guard3.COVERAGE_COLUMNS[j.val]! (by rw [he]; exact hb.2.1)
        rw [hv.2.1]; omega⟩,
       ⟨cell[2]!.val, by
        have hb := coverage_table_lane_bounds j
        have he := coverage_columns_entry j
        have hv := coverage_cell_decode_vals platform prover.guard3.COVERAGE_COLUMNS[j.val]! (by rw [he]; exact hb.2.1)
        rw [hv.2.2]; omega⟩) := by
  have hb := coverage_table_lane_bounds j
  have he := coverage_columns_entry j
  have hv := coverage_cell_decode_vals platform prover.guard3.COVERAGE_COLUMNS[j.val]! (by rw [he]; exact hb.2.1)
  refine ⟨by rw [hv.1, he]; exact hb.1, by rw [hv.1, he]; exact hb.2.1,
    by rw [hv.1, he]; exact hb.2.2, by rw [hv.2.1]; omega, by rw [hv.2.2]; omega, ?_⟩
  unfold PTOP.GuardModel.coverageCell
  simp only [hv.1, hv.2.1, hv.2.2, he]

theorem rowPerm_eq_tau (j : Fin 56) : rowPerm j.val = PTOP.GuardModel.tau j.val := by
  revert j
  decide

theorem qm31_natCast_eq (n : Nat) :
    (n : FieldInstance54.QM31) = ⟨⟨(n : FieldInstance54.M31), 0⟩, ⟨0, 0⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.cast_succ, ih]
    rfl

theorem m31_zero_canon : CanonM31 aspis_core.field.M31.ZERO := by
  unfold CanonM31 aspis_core.field.M31.ZERO; decide

theorem from_m31_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ out, aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 x = ok out ∧
      ValueCanonical out ∧
      iota (absQM31 out) = (x.val : FieldInstance54.QM31) := by
  have hmod : x % aspis_core.field.P = ok x := by
    have hP : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
    rw [hP]
    have hlt : x.val < (2147483647#u32).val := hx
    obtain ⟨r, hr, hrv⟩ := query_spec_result (UScalar.rem_spec x (y := 2147483647#u32) (by decide))
    have hrx : r = x := UScalar.eq_of_val_eq (by rw [hrv, Nat.mod_eq_of_lt hlt])
    rwa [hrx] at hr
  have hz0 : PVSourcePort.M31.Canonical 0#u32 := by unfold PVSourcePort.M31.Canonical; decide
  refine ⟨{ c0 := { a := x, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO },
    ?_, ⟨⟨hx, m31_zero_canon⟩, ⟨by simpa only [aspis_core.field.CM31.ZERO] using hz0,
      by simpa only [aspis_core.field.CM31.ZERO] using hz0⟩⟩, ?_⟩
  · dsimp [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.QM31.from_cm31, aspis_core.field.CM31.from_m31]
    rw [hmod]
    simp only [bind_ok]
  · rw [qm31_natCast_eq]
    simp only [iota, absQM31, absCM31, absM31, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
    rfl

def coverageDTerm (row j coord : Nat) : FieldInstance54.QM31 :=
  if PTOP.GuardModel.tau j = row then
    let k := j % 28
    let i := 8 + j / 28
    if coord = 0 then (if k = 0 then 1024 else 512)
    else if 0 < k ∧ coord = 1 + 27 * i + k - 1 then (if i = 8 then 2 else 1) else 0
  else 0

theorem coverage_d_action_model (platform : PlatformWord64)
    (row j : Usize) (hj : j.val < 56) (raw : SemanticCells) (cr : SemanticCanonical raw) :
    ∃ out, coverageDAction row raw j = ok out ∧ SemanticCanonical out ∧
      ∀ k, k < 271 → iota (absQM31 out[k]!) = iota (absQM31 raw[k]!) + coverageDTerm row.val j.val k := by
  obtain ⟨target, ht, et⟩ := coverage_tau_row platform j
  have htau : rowPerm j.val = PTOP.GuardModel.tau j.val := rowPerm_eq_tau ⟨j.val, hj⟩
  have same : target = row ↔ PTOP.GuardModel.tau j.val = row.val := by
    rw [← htau]
    constructor
    · intro h; rw [← et, h]
    · intro h; apply UScalar.eq_of_val_eq; exact et.trans h
  by_cases hit : target = row
  · have hrem := (coverage_extra_rem j).2
    have hdiv := (coverage_extra_div j).2
    have hconst_canon : CanonM31 (if coverageExtraRemainder j = 0#usize then 1024#u32 else 512#u32) := by
      split <;> (unfold CanonM31; decide)
    obtain ⟨cval, hcval, ccval, ecval⟩ := from_m31_refines _ hconst_canon
    obtain ⟨init, hinit, cinit, einit⟩ := qm31_add_refines raw[0]! cval (cr 0 (by decide)) ccval
    let raw1 := raw.set 0#usize init
    have craw1 : SemanticCanonical raw1 := semantic_set_canonical raw 0#usize init cr cinit
    have hrem_zero : coverageExtraRemainder j = 0#usize ↔ j.val % 28 = 0 := by
      constructor
      · intro h; rw [← hrem, h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [hrem, h]; rfl
    have ecval' : iota (absQM31 cval) = (if j.val % 28 = 0 then 1024 else 512 : FieldInstance54.QM31) := by
      rw [ecval]
      by_cases hz : j.val % 28 = 0
      · rw [if_pos (hrem_zero.mpr hz), if_pos hz]; rfl
      · rw [if_neg (fun h => hz (hrem_zero.mp h)), if_neg hz]; rfl
    by_cases hpos : coverageExtraRemainder j > 0#usize
    · have hkpos : 0 < j.val % 28 := by
        change (0#usize).val < (coverageExtraRemainder j).val at hpos
        rw [hrem] at hpos; exact hpos
      have hq_val : (Usize.wrapping_add 8#usize (coverageExtraQuotient j)).val = 8 + j.val / 28 := by
        rw [I2.wrap_add_small platform 8#usize (coverageExtraQuotient j) (by rw [hdiv]; change 8 + j.val / 28 < 65536; omega), hdiv]; rfl
      have hmul_val : (Usize.wrapping_mul 27#usize (Usize.wrapping_add 8#usize (coverageExtraQuotient j))).val =
          27 * (8 + j.val / 28) := by
        rw [I2.wrap_mul_small platform 27#usize _ (by rw [hq_val]; change 27 * (8 + j.val / 28) < 65536; omega), hq_val]; rfl
      have hadd1_val : (Usize.wrapping_add 1#usize (Usize.wrapping_mul 27#usize
          (Usize.wrapping_add 8#usize (coverageExtraQuotient j)))).val = 1 + 27 * (8 + j.val / 28) := by
        rw [I2.wrap_add_small platform 1#usize _ (by rw [hmul_val]; change 1 + 27 * (8 + j.val / 28) < 65536; omega), hmul_val]; rfl
      have hadd2_val : (Usize.wrapping_add (Usize.wrapping_add 1#usize (Usize.wrapping_mul 27#usize
          (Usize.wrapping_add 8#usize (coverageExtraQuotient j)))) (coverageExtraRemainder j)).val =
          1 + 27 * (8 + j.val / 28) + j.val % 28 := by
        rw [I2.wrap_add_small platform _ _ (by rw [hadd1_val, hrem]; omega), hadd1_val, hrem]
      have haddr_val : (coverageDAddress j).val = 1 + 27 * (8 + j.val / 28) + j.val % 28 - 1 := by
        unfold coverageDAddress
        rw [I2.wrap_sub_small platform _ 1#usize (by rw [hadd2_val]; change 1 ≤ _; omega), hadd2_val]; rfl
      have haddr_lt : (coverageDAddress j).val < 271 := by rw [haddr_val]; omega
      have haddr_ne0 : (coverageDAddress j).val ≠ 0 := by rw [haddr_val]; omega
      have hcoef_canon : CanonM31 (if Usize.wrapping_add 8#usize (coverageExtraQuotient j) = 8#usize
          then 2#u32 else 1#u32) := by
        split <;> (unfold CanonM31; decide)
      obtain ⟨coef, hcoef, ccoef, ecoef⟩ := from_m31_refines _ hcoef_canon
      have hi_eq : Usize.wrapping_add 8#usize (coverageExtraQuotient j) = 8#usize ↔ 8 + j.val / 28 = 8 := by
        constructor
        · intro h; rw [← hq_val, h]; rfl
        · intro h; apply UScalar.eq_of_val_eq; rw [hq_val, h]; rfl
      have ecoef' : iota (absQM31 coef) = (if 8 + j.val / 28 = 8 then 2 else 1 : FieldInstance54.QM31) := by
        rw [ecoef]
        by_cases h8 : 8 + j.val / 28 = 8
        · rw [if_pos (hi_eq.mpr h8), if_pos h8]; rfl
        · rw [if_neg (fun h => h8 (hi_eq.mp h)), if_neg h8]; rfl
      obtain ⟨val, hval, cval2, eval2⟩ := qm31_add_refines raw1[(coverageDAddress j).val]! coef
        (craw1 _ haddr_lt) ccoef
      refine ⟨raw1.set (coverageDAddress j) val, ?_, semantic_set_canonical raw1 _ val craw1 cval2, ?_⟩
      · simp only [coverageDAction, ht, bind_ok, hit, ite_true, hcval, hinit, hpos, hcoef]
        change (do
          let cell ← Array.index_usize raw1 (coverageDAddress j)
          let value ← aspis_core.field.QM31.add cell coef
          Array.update raw1 (coverageDAddress j) value) = ok (raw1.set (coverageDAddress j) val)
        rw [I2.idx_ok29 raw1 (coverageDAddress j) haddr_lt, bind_ok, hval, bind_ok,
          guard_update_ok raw1 (coverageDAddress j) val haddr_lt]
      · intro k hk
        rw [semantic_set_readback raw1 (coverageDAddress j) val k hk]
        unfold coverageDTerm
        rw [if_pos (same.mp hit)]
        dsimp only
        by_cases hk0 : k = 0
        · have hne : k ≠ (coverageDAddress j).val := by omega
          rw [if_neg hne, if_pos hk0, semantic_set_readback raw 0#usize init k hk,
            if_pos (by change k = 0; exact hk0), einit, map_add, ecval', hk0]
        · rw [if_neg hk0]
          by_cases hka : k = (coverageDAddress j).val
          · rw [if_pos hka, if_pos ⟨hkpos, hka.trans haddr_val⟩, eval2, map_add, ecoef',
              semantic_set_readback raw 0#usize init (coverageDAddress j).val haddr_lt,
              if_neg (by change (coverageDAddress j).val ≠ 0; exact haddr_ne0), hka]
          · rw [if_neg hka, if_neg (fun ⟨_, h⟩ => hka (h.trans haddr_val.symm)),
              semantic_set_readback raw 0#usize init k hk,
              if_neg (by change k ≠ 0; exact hk0), add_zero]
    · have hk0 : j.val % 28 = 0 := by
        have : ¬ (0#usize).val < (coverageExtraRemainder j).val := hpos
        rw [hrem] at this; change ¬ 0 < j.val % 28 at this; omega
      refine ⟨raw1, ?_, craw1, ?_⟩
      · simp only [coverageDAction, ht, bind_ok, hit, ite_true, hcval, hinit, hpos, ite_false]
        rfl
      · intro k hk
        rw [semantic_set_readback raw 0#usize init k hk]
        unfold coverageDTerm
        rw [if_pos (same.mp hit)]
        dsimp only
        by_cases hkz : k = 0
        · rw [if_pos (by change k = 0; exact hkz), if_pos hkz, einit, map_add, ecval', hkz]
        · rw [if_neg (by change k ≠ 0; exact hkz), if_neg hkz, if_neg (by omega), add_zero]
  · refine ⟨raw, ?_, cr, ?_⟩
    · simp only [coverageDAction, ht, bind_ok, hit, ite_false]
    · intro k hk
      unfold coverageDTerm
      rw [if_neg (fun h => hit (same.mpr h)), add_zero]

theorem coverage_d_loop_model (platform : PlatformWord64)
    (row : Usize) (fuel : Nat) (j : Usize) (raw : SemanticCells)
    (hfuel : j.val + fuel = 56) (cr : SemanticCanonical raw) :
    ∃ out, indexedModel 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageDAction row) fuel raw j = ok out ∧
      SemanticCanonical out ∧
      ∀ k, k < 271 → iota (absQM31 out[k]!) =
        iota (absQM31 raw[k]!) + ∑ t ∈ Finset.range fuel, coverageDTerm row.val (j.val + t) k := by
  induction fuel generalizing j raw with
  | zero =>
    refine ⟨raw, by simp only [indexedModel], cr, ?_⟩
    intro k hk; simp
  | succ fuel ih =>
    have hj : j.val < 56 := by omega
    obtain ⟨raw1, hstep, craw1, eraw1⟩ := coverage_d_action_model platform row j hj raw cr
    have hnext := indexed_usize_progress platform 56 (by decide) j hj
    obtain ⟨out, hout, cout, eout⟩ := ih (Usize.wrapping_add j 1#usize) raw1 (by omega) craw1
    refine ⟨out, ?_, cout, ?_⟩
    · simp only [indexedModel, hj, ite_true, hstep, bind_ok, hout]
    · intro k hk
      rw [eout k hk, eraw1 k hk, Finset.sum_range_succ']
      simp only [hnext, Nat.add_zero]
      have hshift : ∑ t ∈ Finset.range fuel, coverageDTerm row.val (j.val + 1 + t) k =
          ∑ t ∈ Finset.range fuel, coverageDTerm row.val (j.val + (t + 1)) k := by
        apply Finset.sum_congr rfl; intro t _; ring_nf
      rw [hshift]
      abel

theorem qm31_zero_canon : ValueCanonical aspis_core.field.QM31.ZERO := by
  have hz0 : PVSourcePort.M31.Canonical 0#u32 := by unfold PVSourcePort.M31.Canonical; decide
  exact ⟨⟨by simpa only [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO] using hz0,
    by simpa only [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO] using hz0⟩,
    ⟨by simpa only [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO] using hz0,
    by simpa only [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO] using hz0⟩⟩

theorem array_repeat_read {A : Type} [Inhabited A] (n : Usize) (x : A) (k : Nat) (hk : k < n.val) :
    (Array.repeat n x)[k]! = x := by
  simp [Array.repeat, hk]

theorem coverage_d_semantics_model (platform : PlatformWord64) {Ch : Type}
    (c : PTOP.GuardModel.Public Ch) (row : Usize) :
    ∃ out, prover.guard3.coverage_d_semantics (Array.repeat 271#usize aspis_core.field.QM31.ZERO) row = ok out ∧
      SemanticCanonical out ∧
      ∀ k : Fin 271, iota (absQM31 out[k.val]!) = PTOP.GuardModel.semantics c 28 row.val k := by
  have hrep : ∀ k, k < 271 →
      (Array.repeat 271#usize aspis_core.field.QM31.ZERO)[k]! = aspis_core.field.QM31.ZERO :=
    fun k hk => array_repeat_read 271#usize aspis_core.field.QM31.ZERO k hk
  have czero : SemanticCanonical (Array.repeat 271#usize aspis_core.field.QM31.ZERO) := by
    intro k hk
    rw [hrep k hk]
    exact qm31_zero_canon
  obtain ⟨out, hout, cout, eout⟩ := coverage_d_loop_model platform row 56 0#usize _ (by change 0 + 56 = 56; rfl) czero
  refine ⟨out, ?_, cout, ?_⟩
  · rw [guard3_coverage_d_spec platform]; exact hout
  · intro k
    have hzero : iota (absQM31 (Array.repeat 271#usize aspis_core.field.QM31.ZERO)[k.val]!) = 0 := by
      rw [hrep k.val k.isLt]
      simp only [iota, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
      rfl
    rw [eout k.val k.isLt, hzero, zero_add]
    unfold PTOP.GuardModel.semantics
    rw [if_pos rfl]
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add]
    rw [← Fin.sum_univ_eq_sum_range (fun t => coverageDTerm row.val t k.val) 56]
    rfl

#print axioms coverage_cell_decode_model
#print axioms coverage_d_semantics_model
end PTOP.R2L.C
end
