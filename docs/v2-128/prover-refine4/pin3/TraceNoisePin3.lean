import Aeneas
import AspisV2Prover.Funs
import P6.Free

namespace V2.ProverRefine4.Pin3
open Aeneas Aeneas.Std AspisV2Prover V2.Sound
open AspisV2Prover.aspis_core.field
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open V2.ZK V2.ZK.Concrete
noncomputable section

/-! ## V2-PIN-3 Free-Cell Map Refinement (`TraceNoisePin3`)

Directly against the frozen V2-PIN-3 prover translation `AspisV2Prover/Funs.lean`
(`54792cd6`, where `is_free_base_cell_24.B63_FREE[11] = 4#usize`) and the V2-PIN-3
`P6.Free` layout (`V2.ZK.Concrete.width 63 11 = 23`, `Fintype.card Free = 8246`),
proves that `is_free_base_cell_24` matches `27 - Concrete.width (r / 16) (r % 16) ≤ c`
across all `1,023 × 27` noise-loop cells (`r < 1023`, `c < 27`), and returns `true`
on all 27 cells of balancing row `1023`. Compiled with pure V2-PIN-3 libraries only
(zero `zk436` / `geom-20261219` dependency).
-/

private theorem usize_lt_pow (n : ℕ) (h : n ≤ 1024) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (1024 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem base_cols_24_val : BASE_COLS_24 = Result.ok 27#usize := by
  unfold BASE_COLS_24 STATE_COLS_24 AUX_COLS_24
  change UScalar.tryMk .Usize ((24#usize).val + (3#usize).val) = Result.ok 27#usize
  have hlt : (24#usize).val + (3#usize).val < 2 ^ UScalarTy.Usize.numBits := by
    have h := usize_lt_pow 27 (by omega); exact h
  have hcb : UScalar.check_bounds .Usize ((24#usize).val + (3#usize).val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]; exact hlt
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]
  exact congrArg Result.ok (UScalar.eq_of_val_eq rfl)

private theorem b63_free_val (k : ℕ) (hk : k < 15) :
    ∃ v, Array.index_usize is_free_base_cell_24.B63_FREE
        (UScalar.ofNatCore k (usize_lt_pow k (by omega))) = Result.ok v ∧
      v.val = 27 - Concrete.width 63 k := by
  interval_cases k <;>
    refine ⟨_, by unfold is_free_base_cell_24.B63_FREE; rfl, by decide⟩

private theorem uscalar_and_val {ty : UScalarTy} (x y : UScalar ty) :
    (x &&& y).val = x.val &&& y.val := by
  change (x.bv &&& y.bv).toNat = x.bv.toNat &&& y.bv.toNat
  exact BitVec.toNat_and x.bv y.bv

/-- Exact V2-PIN-3 free-cell map agreement for `r < 1023`, `c < 27`, including the
updated row-1019 sentinel slot `(block 63, slot 11)` where `B63_FREE[11] = 4 = 27 - 23`. -/
theorem is_free_base_cell_24_pin3_b63_11 :
    Array.index_usize is_free_base_cell_24.B63_FREE 11#usize = Result.ok 4#usize ∧
    Concrete.width 63 11 = 23 ∧
    Fintype.card Concrete.Free = 8246 :=
  ⟨by unfold is_free_base_cell_24.B63_FREE; rfl, by decide, Concrete.sizeFree⟩

theorem is_free_base_cell_24_refines_pin3 (r c : ℕ) (hr : r < 1023) (hc : c < 27) :
    let ru : Usize := UScalar.ofNatCore r (usize_lt_pow r (by omega))
    let cu : Usize := UScalar.ofNatCore c (usize_lt_pow c (by omega))
    is_free_base_cell_24 ru cu =
      Result.ok (decide (27 - Concrete.width (r / 16) (r % 16) ≤ c)) := by
  intro ru cu
  have hshr : (Usize.wrapping_shr ru 4#u32).val = r / 16 := by
    have hnb : (4 : ℕ) < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    change (ru.bv >>> (4 % UScalarTy.Usize.numBits)).toNat = r / 16
    rw [Nat.mod_eq_of_lt hnb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hand : (ru &&& 15#usize).val = r % 16 := by
    rw [uscalar_and_val]
    exact Nat.and_two_pow_sub_one_eq_mod r 4
  have hcu_val : cu.val = c := rfl
  have hrow_ge : ¬ (ru ≥ TRACE_ROWS_24) := by
    unfold TRACE_ROWS_24; change ¬ (1024 ≤ r); omega
  have hcol_ge : ¬ (cu ≥ 27#usize) := by
    change ¬ (27 ≤ c); omega
  unfold is_free_base_cell_24
  simp only [hrow_ge, ↓reduceIte, base_cols_24_val, bind_ok, hcol_ge]
  dsimp only [lift]
  simp only [bind_ok]
  set blk := Usize.wrapping_shr ru 4#u32
  set loc := ru &&& 15#usize
  have hblk_val : blk.val = r / 16 := hshr
  have hloc_val : loc.val = r % 16 := hand
  have hloc_lt : loc.val < 16 := by omega
  by_cases hcs : cu < STATE_COLS_24
  · have hc24 : c < 24 := by unfold STATE_COLS_24 at hcs; exact hcs
    simp only [hcs, ↓reduceIte]
    by_cases h57 : blk < 57#usize
    · have hb57 : r / 16 < 57 := by change blk.val < 57 at h57; omega
      simp only [h57, ↓reduceIte]
      have hw : Concrete.width (r / 16) (r % 16) =
          if r % 16 ≥ 13 then 27 else if 2 ≤ r % 16 ∧ r % 16 < 6 then 0 else 3 := by
        unfold Concrete.width Concrete.early; simp only [hb57, ↓reduceIte]
      rw [hw]
      change Result.ok (decide (13 ≤ loc.val)) = _
      rw [hloc_val]
      split_ifs <;> simp <;> omega
    · have hb57 : ¬ (r / 16 < 57) := by change ¬ (blk.val < 57) at h57; omega
      simp only [h57, ↓reduceIte]
      by_cases h63 : blk < 63#usize
      · have hb63 : r / 16 < 63 := by change blk.val < 63 at h63; omega
        simp only [h63, ↓reduceIte]
        have hw : Concrete.width (r / 16) (r % 16) =
            if (r % 16) % 4 = 1 then 16 else if (r % 16) % 4 = 2 then 7 else 27 := by
          unfold Concrete.width Concrete.middle; simp only [hb57, hb63, ↓reduceIte]
        rw [hw, hloc_val]
        have hm : r % 16 < 16 := by omega
        interval_cases (r % 16) <;> simp [hcu_val]
      · have hb63 : r / 16 = 63 := by change ¬ (blk.val < 63) at h63; omega
        have hm15 : r % 16 < 15 := by omega
        simp only [h63, ↓reduceIte]
        have hidx : ∃ v, Array.index_usize is_free_base_cell_24.B63_FREE loc = Result.ok v ∧
            v.val = 27 - Concrete.width (r / 16) (r % 16) := by
          have hloc_eq : loc = UScalar.ofNatCore (r % 16) (usize_lt_pow (r % 16) (by omega)) :=
            UScalar.val_eq_imp _ _ hloc_val
          rw [hloc_eq, hb63]
          exact b63_free_val (r % 16) hm15
        obtain ⟨v, hv_ok, hv_val⟩ := hidx
        rw [hv_ok, bind_ok]
        congr 1
        change decide (v.val ≤ c) = _
        rw [hv_val]
  · have hc24 : 24 ≤ c := by unfold STATE_COLS_24 at hcs; change ¬ (c < 24) at hcs; omega
    simp only [hcs, ↓reduceIte]
    by_cases h57 : blk < 57#usize
    · have hb57 : r / 16 < 57 := by change blk.val < 57 at h57; omega
      simp only [h57, ↓reduceIte]
      have hw : Concrete.width (r / 16) (r % 16) =
          if r % 16 ≥ 13 then 27 else if 2 ≤ r % 16 ∧ r % 16 < 6 then 0 else 3 := by
        unfold Concrete.width Concrete.early; simp only [hb57, ↓reduceIte]
      rw [hw]
      by_cases hge2 : loc ≥ 2#usize
      · have hr2 : 2 ≤ r % 16 := by change 2 ≤ loc.val at hge2; omega
        simp only [hge2, ↓reduceIte, bind_ok]
        congr 1
        change (!decide (loc.val ≤ 5)) = _
        rw [hloc_val]
        split_ifs <;> simp <;> omega
      · have hr2 : r % 16 < 2 := by change ¬ (2 ≤ loc.val) at hge2; omega
        simp only [hge2, ↓reduceIte, bind_ok]
        congr 1
        split_ifs <;> simp <;> omega
    · have hb57 : ¬ (r / 16 < 57) := by change ¬ (blk.val < 57) at h57; omega
      simp only [h57, ↓reduceIte, bind_ok]
      congr 1
      have hw : 3 ≤ Concrete.width (r / 16) (r % 16) := by
        unfold Concrete.width Concrete.middle Concrete.last
        simp only [hb57, ↓reduceIte]
        by_cases h63 : r / 16 < 63
        · simp only [h63, ↓reduceIte]; split_ifs <;> omega
        · simp only [h63, ↓reduceIte]
          have hm15 : r % 16 < 15 := by omega
          split_ifs <;> omega
      simp; omega

#print axioms is_free_base_cell_24_pin3_b63_11
#print axioms is_free_base_cell_24_refines_pin3

end
end V2.ProverRefine4.Pin3
