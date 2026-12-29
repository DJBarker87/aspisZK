import nkwallet.join.ArithExactMasksNK
import nkwallet.join.ArithLogNK
import ArithCommitMath

/-!
# V2-PIN-8 Helper-Column, C2, Full-Trace, and Terminal Math (`ArithCommitMathNK`)

Ports `docs/v2-128/arith/ArithCommitMath.lean` onto V2-PIN-8 (`NKSPLIT`, `809` inactive rows,
`215` active rows, `Fin 430` active helper slots, `Fin 2362` spare slots, `FieldOrderNK.layoutNK`,
and 139-link `NKCopy` terminal):
- `jointVecNK_block01_eq_h12`: exact agreement of blocks `0` and `1` of `jointVecNK` with `a1, a2`.
- `c2Col10_eq_secondNK`: exact equality `c2Col10 a1 a2 = (realArithNK e₀ a t actOf).second (W.expansion i) rawP`.
- `fromCols_eq_fullTraceNK_lt29`: exact equality `V2.Prover7.fromCols cols c r = fullTraceNK pts fix u c r`
  for all `c < 29`.
- `terminalNK_congr_lt29`: `NKCopy.rowTermNK + NKCopy.helperTermNK` depends only on columns `< 29`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithCommitMathNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open V2.Coupling.Fifteen.Arith
open V2Model.NK.Rank
open V2.NKWallet.Arith
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.ArithExactMasksNK
open aspis_core.field.quintic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "e₀" => Cost2.v2EquivF_comp

private theorem scatterNK_eq_single {n : ℕ} (idx : Fin n → Fin 3072) (v : Fin n → F) (j : Fin 3072) :
    scatterNK idx v j = ∑ k : Fin n, if j = idx k then v k else 0 := by
  simp only [scatterNK, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

private theorem logical_block_nk (b : Fin 3) (j : Fin 1024) :
    logical (atCol b j) = ⟨1024 * b.val + (Payment.swapDigits j).val, by omega⟩ := by
  apply Fin.ext
  unfold logical atCol
  dsimp only
  have hdiv : (1024 * b.val + j.val) / 1024 = b.val := by omega
  have hmod : (1024 * b.val + j.val) % 1024 = j.val := by omega
  simp only [hdiv, hmod]

private theorem swap_1023_nk : Payment.swapDigits (1023 : Fin 1024) = 1023 := by decide

private theorem inactiveNK_iff_mask (j : Fin 1024) :
    inactiveBoolNK j.val = !isActiveMask24NK (Payment.swapDigits j).val := by
  have h := inactivePhysNK_eq_not_active (Payment.swapDigits j)
  unfold inactivePhysNK at h
  rw [Payment.involution] at h
  exact h

private theorem readRow_rustActiveRowNK (k : Fin 215) :
    Payment.Pin3.readRow (rustActiveRowNK k) = (Payment.swapDigits (rustActiveIdxNK k)).val := by
  unfold Payment.Pin3.readRow rustActiveRowNK
  have hperm : Payment.perm.symm (Payment.number.symm (rustActiveIdxNK k)) =
      Payment.number.symm (Payment.swapDigits (rustActiveIdxNK k)) := by
    apply Payment.perm.injective
    rw [Equiv.apply_symm_apply, ZK3.P15.perm_number_symm, Payment.involution]
  rw [hperm, Equiv.apply_symm_apply]

private theorem activeColNK_inj : Function.Injective activeColNK := by
  intro k1 k2 heq
  have hv := congrArg Fin.val heq
  simp only [activeColNK] at hv
  have h1 := (V2.ZK5.Concrete.column_spec (fun j => !inactiveBoolNK j) (k1.val % 215)).1
  have h2 := (V2.ZK5.Concrete.column_spec (fun j => !inactiveBoolNK j) (k2.val % 215)).1
  have hdiv : k1.val / 215 = k2.val / 215 := by omega
  have hcol : V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) (k1.val % 215) =
      V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) (k2.val % 215) := by omega
  have hmod : (⟨k1.val % 215, Nat.mod_lt _ (by decide)⟩ : Fin 215) =
      ⟨k2.val % 215, Nat.mod_lt _ (by decide)⟩ :=
    rustActiveIdxNK_inj (Fin.ext hcol)
  have hm := congrArg Fin.val hmod
  dsimp only at hm
  exact Fin.ext (by omega)

/-- Exact agreement of blocks 0 and 1 of `jointVecNK` with `a1` and `a2`
(the coefficient arrays committed in C2) under `FieldOrderNK.layoutNK`. -/
theorem jointVecNK_block01_eq_h12
    (H : V2.MultiRho3.Hash) (a : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H a (H (List.ofFn a.bytes)) s (i, j))))
    (act : V F 430)
    (h1_rows h2_rows a1 a2 : Array Quintic 1024#usize)
    (hh1_inact : ∀ r : Fin 1024, isActiveMask24NK r.val = false →
      absF (h1_rows.val[r.val]'(by rw [h1_rows.property]; exact r.isLt)) =
        if r.val = 1023 then
          (drawAt H a s i ⟨r.val, by omega⟩).get (allRowsNK H a s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H a s i ⟨t.val, by omega⟩).get (allRowsNK H a s i ok _)
        else (drawAt H a s i ⟨r.val, by omega⟩).get (allRowsNK H a s i ok _))
    (hh2_inact : ∀ r : Fin 1024, isActiveMask24NK r.val = false →
      absF (h2_rows.val[r.val]'(by rw [h2_rows.property]; exact r.isLt)) =
        if r.val = 1023 then
          (drawAt H a s i ⟨1024 + r.val, by omega⟩).get (allRowsNK H a s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H a s i ⟨1024 + t.val, by omega⟩).get (allRowsNK H a s i ok _)
        else (drawAt H a s i ⟨1024 + r.val, by omega⟩).get (allRowsNK H a s i ok _))
    (hh_act : ∀ k : Fin 430,
      if h : k.val < 215 then
        let r := Payment.Pin3.readRow (rustActiveRowNK ⟨k.val, h⟩)
        absF (h1_rows.val[r]'(by rw [h1_rows.property]; exact (Payment.number _).isLt)) = act k
      else
        let r := Payment.Pin3.readRow (rustActiveRowNK ⟨k.val - 215, by omega⟩)
        absF (h2_rows.val[r]'(by rw [h2_rows.property]; exact (Payment.number _).isLt)) = act k)
    (ha1 : ∀ j : Fin 1024, a1.val[j.val]'(by rw [a1.property]; exact j.isLt) =
      h1_rows.val[(Payment.swapDigits j).val]'(by rw [h1_rows.property]; exact (Payment.swapDigits j).isLt))
    (ha2 : ∀ j : Fin 1024, a2.val[j.val]'(by rw [a2.property]; exact j.isLt) =
      h2_rows.val[(Payment.swapDigits j).val]'(by rw [h2_rows.property]; exact (Payment.swapDigits j).isLt)) :
    let raw := fun k => expansionWord H a (H (List.ofFn a.bytes)) s (i, k)
    (∀ j : Fin 1024, jointVecNK e₀ (layoutNK raw) act (atCol 0 j) =
      absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt))) ∧
    (∀ j : Fin 1024, jointVecNK e₀ (layoutNK raw) act (atCol 1 j) =
      absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt))) := by
  intro raw
  let pts : V2.ZK5.Concrete.Points := defaultPointsNK
  have haux : ∀ (b : Fin 2) (j : Fin 1024),
      jointVecNK e₀ (layoutNK raw) act (atCol ⟨b.val, by omega⟩ j) =
        if b.val = 0 then absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt))
        else absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt)) := by
    intro b j
    rw [← jointVecNK_eq e₀ pts (layoutNK raw) act]
    unfold togetherNK
    simp only [Pi.add_apply, scatterNK_eq_single]
    have hmask0 : (∑ k : Fin 280, if atCol ⟨b.val, by omega⟩ j = V2.ZK5.Concrete.maskCol k then
        (V2.NKWallet.Mask.RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))).val.2 k else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have hge : 2048 ≤ (V2.ZK5.Concrete.maskCol k).val := by
        unfold V2.ZK5.Concrete.maskCol; split_ifs <;> simp
      have hne : atCol ⟨b.val, by omega⟩ j ≠ V2.ZK5.Concrete.maskCol k := by
        intro eq; have hv := congrArg Fin.val eq; simp [atCol] at hv; omega
      rw [ite_eq_right hne]
    rw [hmask0, add_zero]
    by_cases hin : inactiveBoolNK j.val = true
    · have hact0 : (∑ k : Fin 430, if atCol ⟨b.val, by omega⟩ j = activeColNK k then act k else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hne : atCol ⟨b.val, by omega⟩ j ≠ activeColNK k := by
          intro eq; have hv := congrArg Fin.val eq
          have hspec := (V2.ZK5.Concrete.column_spec (fun m => !inactiveBoolNK m) (k.val % 215)).1
          simp only [atCol, activeColNK] at hv
          have hj_eq : j.val = V2.ZK5.Concrete.column (fun m => !inactiveBoolNK m) (k.val % 215) := by omega
          have hfa := rustActiveIdxNK_active ⟨k.val % 215, Nat.mod_lt _ (by decide)⟩
          simp only [rustActiveIdxNK] at hfa
          rw [← hj_eq, hin] at hfa; cases hfa
        rw [ite_eq_right hne]
      rw [hact0, add_zero]
      obtain ⟨idx, hidx⟩ := V2.ZK5.Concrete.member inactiveCountNK j.isLt hin
      let k0 : Fin 2362 := ⟨809 * b.val + idx.val, by omega⟩
      have hsp_eq : atCol ⟨b.val, by omega⟩ j = spareColNK k0 := by
        apply Fin.ext
        unfold atCol spareColNK
        by_cases hb0 : b.val = 0
        · rw [dite_eq_left (by simp only [k0, hb0]; omega)]
          simp only [k0, hb0, mul_zero, zero_add, Nat.div_eq_of_lt idx.isLt, Nat.mod_eq_of_lt idx.isLt, hidx]
        · have hb1 : b.val = 1 := by omega
          rw [dite_eq_left (by simp only [k0, hb1]; omega)]
          have hdiv : (809 * 1 + idx.val) / 809 = 1 := by omega
          have hmod : (809 * 1 + idx.val) % 809 = idx.val := by omega
          simp only [k0, hb1, hdiv, hmod, hidx]
      rw [Finset.sum_eq_single k0]
      · rw [ite_eq_left hsp_eq, correctedNK_spare_eq_drawNK H a s i ok pts k0]
        have hdiv : (spareColNK k0).val / 1024 = b.val := by rw [← hsp_eq]; simp [atCol]; omega
        have hmod : (spareColNK k0).val % 1024 = j.val := by rw [← hsp_eq]; simp [atCol]
        have hcr : V2.NKWallet.Arith.correctionRowNK ⟨(spareColNK k0).val / 1024,
            by have := (spareColNK k0).isLt; omega⟩ = 1023 := by
          unfold V2.NKWallet.Arith.correctionRowNK; exact ite_eq_left (by dsimp only; omega)
        have hlog : logical (spareColNK k0) = ⟨1024 * b.val + (Payment.swapDigits j).val, by omega⟩ := by
          rw [← hsp_eq]; exact logical_block_nk ⟨b.val, by omega⟩ j
        have h1023_iff : (j.val = 1023) ↔ ((Payment.swapDigits j).val = 1023) := by
          constructor
          · intro h; have : j = 1023 := Fin.ext h; subst this; decide
          · intro h; have : Payment.swapDigits j = 1023 := Fin.ext h
            have := congrArg Payment.swapDigits this
            rw [Payment.involution, swap_1023_nk] at this; exact congrArg Fin.val this
        have hcond : ((spareColNK k0).val % 1024 = 1023) ↔ ((Payment.swapDigits j).val = 1023) := by
          rw [hmod]; exact h1023_iff
        have hmask_fa : isActiveMask24NK (Payment.swapDigits j).val = false := by
          have h1 := inactiveNK_iff_mask j
          rw [hin] at h1
          cases ha : isActiveMask24NK (Payment.swapDigits j).val
          · rfl
          · rw [ha] at h1; cases h1
        dsimp only; rw [hcr]
        by_cases hb0 : b.val = 0
        · rw [ite_eq_left hb0, ha1 j, hh1_inact (Payment.swapDigits j) hmask_fa]
          by_cases h1023 : (Payment.swapDigits j).val = 1023
          · rw [ite_eq_left (hcond.mpr h1023), ite_eq_left h1023]
            simp only [hlog, hdiv, hb0, mul_zero, zero_add]
          · rw [ite_eq_right (mt hcond.mp h1023), ite_eq_right h1023]
            simp only [hlog, hb0, mul_zero, zero_add]
        · have hb1 : b.val = 1 := by omega
          rw [ite_eq_right hb0, ha2 j, hh2_inact (Payment.swapDigits j) hmask_fa]
          by_cases h1023 : (Payment.swapDigits j).val = 1023
          · rw [ite_eq_left (hcond.mpr h1023), ite_eq_left h1023]
            simp only [hlog, hdiv, hb1, mul_one]
          · rw [ite_eq_right (mt hcond.mp h1023), ite_eq_right h1023]
            simp only [hlog, hb1, mul_one]
      · intro k _ hne; rw [ite_eq_right (fun h => hne (spareColNK_inj (h.symm.trans hsp_eq)))]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · have hact_b : (!inactiveBoolNK j.val) = true := by simp [hin]
      have hsp0 : (∑ k : Fin 2362, if atCol ⟨b.val, by omega⟩ j = spareColNK k then
          (V2.NKWallet.Mask.RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))).val.1 k else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hne : atCol ⟨b.val, by omega⟩ j ≠ spareColNK k := by
          intro eq; have hv := congrArg Fin.val eq
          by_cases hk : k.val < 1618
          · simp only [atCol, spareColNK, dite_eq_left hk] at hv
            have hspec := (V2.ZK5.Concrete.column_spec inactiveBoolNK (k.val % 809)).1
            have hj_eq : j.val = V2.ZK5.Concrete.column inactiveBoolNK (k.val % 809) := by omega
            have hmem := inactive_col_is_inactive_nk ⟨k.val % 809, Nat.mod_lt _ (by decide)⟩
            rw [← hj_eq] at hmem; exact hin hmem
          · simp only [atCol, spareColNK, dite_eq_right hk, V2.ZK5.Concrete.spareIndex] at hv; omega
        rw [ite_eq_right hne]
      rw [hsp0, zero_add]
      have hactCount : ((List.range 1024).filter (fun m => !inactiveBoolNK m)).length = 215 := by decide
      obtain ⟨idx, hidx⟩ := V2.ZK5.Concrete.member hactCount j.isLt hact_b
      let k0 : Fin 430 := ⟨215 * b.val + idx.val, by omega⟩
      have hact_eq : atCol ⟨b.val, by omega⟩ j = activeColNK k0 := by
        apply Fin.ext
        have hdiv : k0.val / 215 = b.val := by simp only [k0]; omega
        have hmod : k0.val % 215 = idx.val := by simp only [k0]; omega
        simp only [atCol, activeColNK, hdiv, hmod, hidx]
      rw [Finset.sum_eq_single k0]
      · rw [ite_eq_left hact_eq]
        have hridx : rustActiveIdxNK idx = j := Fin.ext hidx
        have hread := readRow_rustActiveRowNK idx
        rw [hridx] at hread
        have hget_idx : ∀ (l : List Quintic) {m n : ℕ} (hm : m < l.length) (hn : n < l.length),
            m = n → l[m]'hm = l[n]'hn := fun _ _ _ _ _ h => by subst h; rfl
        have hka := hh_act k0
        by_cases hb0 : b.val = 0
        · have hklt : k0.val < 215 := by simp only [k0, hb0]; omega
          rw [dite_eq_left hklt] at hka
          have hidx_eq : (⟨k0.val, hklt⟩ : Fin 215) = idx := Fin.ext (by simp [k0, hb0])
          rw [hidx_eq] at hka
          rw [ite_eq_left hb0, ha1 j, ← hka]
          exact congrArg absF (hget_idx h1_rows.val _ _ hread)
        · have hb1 : b.val = 1 := by omega
          have hknlt : ¬ k0.val < 215 := by simp only [k0, hb1]; omega
          rw [dite_eq_right hknlt] at hka
          have hidx_eq : (⟨k0.val - 215, by omega⟩ : Fin 215) = idx := Fin.ext (by simp [k0, hb1])
          rw [hidx_eq] at hka
          rw [ite_eq_right hb0, ha2 j, ← hka]
          exact congrArg absF (hget_idx h2_rows.val _ _ hread)
      · intro k _ hne; rw [ite_eq_right (fun h => hne (activeColNK_inj (h.symm.trans hact_eq)))]
      · intro h; exact absurd (Finset.mem_univ k0) h
  exact ⟨fun j => by simpa using haux 0 j, fun j => by simpa using haux 1 j⟩

/-- Exact equality `c2Col10 a1 a2 = (realArithNK e₀ a t actOf).second (W.expansion i) rawP`. -/
theorem c2Col10_eq_secondNK
    (H : V2.MultiRho3.Hash) (a : V2.ZK3.Campaign.Seeded.Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFnNK) (rawP : Prefix)
    (a1 a2 : Array Quintic 1024#usize)
    (h0 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ rawP)) (atCol 0 j) =
        absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)))
    (h1 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ rawP)) (atCol 1 j) =
        absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt))) :
    let W := permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
    c2Col10 a1 a2 = (realArithNK e₀ a t actOf).second (W.expansion i) rawP := by
  intro W
  funext c j
  unfold c2Col10 realArithNK
  dsimp only
  rw [V2.ZK3.Campaign.Seeded.Online.Wire.coeffs, face, Equiv.apply_symm_apply]
  have hW : W.expansion i = layoutNK (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)) := rfl
  rw [hW]
  by_cases hc : c.val < 5
  · rw [dite_eq_left hc]
    have hdiv : (⟨c.val / 5, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
    have hmod : (⟨c.val % 5, by omega⟩ : Fin 5) = ⟨c.val, hc⟩ := Fin.ext (by dsimp; omega)
    rw [hdiv, hmod, h0 j]
    change absM31 _ = Payload.quinticBasis (absF (a1.val[j.val]'_)) ⟨c.val, hc⟩
    rw [quinticBasis_absF]
  · rw [dite_eq_right hc]
    have hdiv : (⟨c.val / 5, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
    have hmod : (⟨c.val % 5, by omega⟩ : Fin 5) = ⟨c.val - 5, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hdiv, hmod, h1 j]
    change absM31 _ = Payload.quinticBasis (absF (a2.val[j.val]'_)) ⟨c.val - 5, by omega⟩
    rw [quinticBasis_absF]

/-- Exact equality `V2.Prover7.fromCols cols c r = fullTraceNK pts fix u c r` for all
columns `c < 29` (the 27 base columns and both helper columns `h1, h2`). -/
theorem fromCols_eq_fullTraceNK_lt29
    (H : V2.MultiRho3.Hash) (a : V2.ZK3.Campaign.Seeded.Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFnNK) (rawP : Prefix) (pts : V2.ZK5.Concrete.Points)
    (cols : f5w24_prover.ColumnsRef)
    (a1 a2 : Array Quintic 1024#usize)
    (hbase_row : ∀ (c : Fin 27) (r : Fin 1024),
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      absM31 ((cols.base.val[c.val]'(by rw [cols.base.property]; exact c.isLt)).val[r.val]'(by
        rw [(cols.base.val[c.val]'(by rw [cols.base.property]; exact c.isLt)).property]; exact r.isLt)) =
        (V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK raw)) + t) c (Payment.rowOrder r))
    (ha1_row : ∀ j : Fin 1024, a1.val[j.val]'(by rw [a1.property]; exact j.isLt) =
      cols.h1.val[(Payment.swapDigits j).val]'(by rw [cols.h1.property]; exact (Payment.swapDigits j).isLt))
    (ha2_row : ∀ j : Fin 1024, a2.val[j.val]'(by rw [a2.property]; exact j.isLt) =
      cols.h2.val[(Payment.swapDigits j).val]'(by rw [cols.h2.property]; exact (Payment.swapDigits j).isLt))
    (hj0 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ rawP)) (atCol 0 j) =
        absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)))
    (hj1 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ rawP)) (atCol 1 j) =
        absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt)))
    (c : IOP.Col) (hc : c.val < 29) (r : IOP.Row) :
    let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
    let act := actOf (X (layoutNK raw)) (copyCh e₀ rawP)
    let fix := realFixedNK e₀ t (X (layoutNK raw)) rawP act
    let u := V2.NKWallet.Mask.RealArithNK.correctedNK pts (takeNK (Ydraw e₀ (layoutNK raw)))
    V2.Prover7.fromCols cols c r = fullTraceNK pts fix u c r := by
  intro raw act fix u
  unfold V2.Prover7.fromCols fullTraceNK colsEval
  have hord : Payment.rowOrder.symm r = Payment.swapDigits (Payment.number r) := by
    apply Payment.rowOrder.injective
    rw [Equiv.apply_symm_apply]
    apply Payment.number.injective
    apply Fin.ext
    symm; rw [Payment.rowNumber]
    exact congrArg Fin.val (Payment.involution (Payment.number r))
  by_cases hc27 : c.val < 27
  · rw [dite_eq_left hc27, ite_eq_left hc27]
    simp only [fix, realFixedNK, V2.NKWallet.Mask.RealArithNK.realTraceNK, dite_eq_left hc27]
    rw [hbase_row ⟨c.val, hc27⟩ (Payment.rowOrder.symm r), Equiv.apply_symm_apply]
  · rw [dite_eq_right hc27, ite_eq_right hc27]
    by_cases hc28 : c.val = 27
    · rw [ite_eq_left hc28, ite_eq_left hc28]
      rw [hord, ← ha1_row (Payment.number r), ← hj0 (Payment.number r),
        ← jointVecNK_eq e₀ pts (layoutNK raw) act]
      unfold togetherNK
      simp only [Pi.add_apply]
      have hmask0 : scatterNK V2.ZK5.Concrete.maskCol u.val.2 (atCol 0 (Payment.number r)) = 0 := by
        rw [scatterNK_eq_single]
        apply Finset.sum_eq_zero; intro k _
        have hge : 2048 ≤ (V2.ZK5.Concrete.maskCol k).val := by
          unfold V2.ZK5.Concrete.maskCol; split_ifs <;> simp
        rw [ite_eq_right (fun h => by have := congrArg Fin.val h; simp [atCol] at this; omega)]
      have hfix27 : fix.t 27 r = scatterNK activeColNK act (atCol 0 (Payment.number r)) := by
        simp only [fix, realFixedNK, V2.NKWallet.Mask.RealArithNK.realTraceNK]
        rw [dite_eq_right (by decide : ¬ (27 : IOP.Col).val < 27),
          ite_eq_left (by decide : (27 : IOP.Col).val = 27)]
        rfl
      rw [hmask0, add_zero, ← hfix27, add_comm]
      apply congrArg (fix.t 27 r + ·)
      rw [scatterNK_eq_single]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 2362 => k.val < 809)]
      have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin 2362 => ¬ k.val < 809),
          if atCol 0 (Payment.number r) = spareColNK k then u.val.1 k else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hge : 809 ≤ k.val := by simp only [Finset.mem_filter] at hk; omega
        have hne : atCol 0 (Payment.number r) ≠ spareColNK k := by
          intro eq; have hv := congrArg Fin.val eq
          by_cases hk2 : k.val < 1618
          · simp only [atCol, spareColNK, dite_eq_left hk2] at hv
            have hd : k.val / 809 = 1 := by omega
            have hlt := (Payment.number r).isLt
            omega
          · simp only [atCol, spareColNK, dite_eq_right hk2, V2.ZK5.Concrete.spareIndex] at hv
            have hlt := (Payment.number r).isLt
            omega
        rw [ite_eq_right hne]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin 809)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro k hk
        have hlt : k.val < 809 := (Finset.mem_filter.mp hk).2
        have hiff : (atCol 0 (Payment.number r) = spareColNK k) ↔
            ((Payment.number r).val = V2.ZK5.Concrete.column inactiveBoolNK k.val) := by
          simp only [Fin.ext_iff, atCol, spareColNK, dite_eq_left (show k.val < 1618 by omega),
            Fin.val_zero, mul_zero, zero_add, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        exact if_congr hiff rfl rfl
    · have hc29 : c.val = 28 := by omega
      rw [ite_eq_right hc28, ite_eq_right hc28, ite_eq_left hc29, ite_eq_left hc29]
      rw [hord, ← ha2_row (Payment.number r), ← hj1 (Payment.number r),
        ← jointVecNK_eq e₀ pts (layoutNK raw) act]
      unfold togetherNK
      simp only [Pi.add_apply]
      have hmask0 : scatterNK V2.ZK5.Concrete.maskCol u.val.2 (atCol 1 (Payment.number r)) = 0 := by
        rw [scatterNK_eq_single]
        apply Finset.sum_eq_zero; intro k _
        have hge : 2048 ≤ (V2.ZK5.Concrete.maskCol k).val := by
          unfold V2.ZK5.Concrete.maskCol; split_ifs <;> simp
        rw [ite_eq_right (fun h => by have := congrArg Fin.val h; simp [atCol] at this; omega)]
      have hfix28 : fix.t 28 r = scatterNK activeColNK act (atCol 1 (Payment.number r)) := by
        simp only [fix, realFixedNK, V2.NKWallet.Mask.RealArithNK.realTraceNK]
        rw [dite_eq_right (by decide : ¬ (28 : IOP.Col).val < 27),
          ite_eq_right (by decide : (28 : IOP.Col).val ≠ 27),
          ite_eq_left (by decide : (28 : IOP.Col).val = 28)]
        rfl
      rw [hmask0, add_zero, ← hfix28, add_comm]
      apply congrArg (fix.t 28 r + ·)
      rw [scatterNK_eq_single]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 2362 => 809 ≤ k.val ∧ k.val < 1618)]
      have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin 2362 => ¬ (809 ≤ k.val ∧ k.val < 1618)),
          if atCol 1 (Payment.number r) = spareColNK k then u.val.1 k else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hout : k.val < 809 ∨ 1618 ≤ k.val := by simp only [Finset.mem_filter] at hk; omega
        have hne : atCol 1 (Payment.number r) ≠ spareColNK k := by
          intro eq; have hv := congrArg Fin.val eq
          rcases hout with hlt1 | hge2
          · simp only [atCol, spareColNK, dite_eq_left (show k.val < 1618 by omega)] at hv
            have hd : k.val / 809 = 0 := Nat.div_eq_of_lt hlt1
            have hspec := (V2.ZK5.Concrete.column_spec inactiveBoolNK (k.val % 809)).1
            rw [hd] at hv; omega
          · simp only [atCol, spareColNK, dite_eq_right (show ¬ k.val < 1618 by omega),
              V2.ZK5.Concrete.spareIndex] at hv
            have hlt := (Payment.number r).isLt
            omega
        rw [ite_eq_right hne]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun k hk => (⟨k.val - 809, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin 809)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h; dsimp only at hv
        exact Fin.ext (by omega)
      · intro j _; exact ⟨⟨809 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
      · intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        have hiff : (atCol 1 (Payment.number r) = spareColNK k) ↔
            ((Payment.number r).val = V2.ZK5.Concrete.column inactiveBoolNK (k.val - 809)) := by
          simp only [Fin.ext_iff, atCol, spareColNK, dite_eq_left (show k.val < 1618 by omega), Fin.val_one]
          have hd : k.val / 809 = 1 := by omega
          have hm : k.val % 809 = k.val - 809 := by omega
          rw [hd, hm]; omega
        refine if_congr hiff ?_ rfl
        exact congrArg u.val.1 (Fin.ext (by dsimp; omega))

/-- `NKCopy.rowTermNK + NKCopy.helperTermNK` depends only on columns `0..28`, so agreement
of two traces on columns `< 29` implies equality of the 139-link terminal value. -/
theorem terminalNK_congr_lt29 (s : Payment.Statement) (t₁ t₂ : IOP.Trace F)
    (heq : ∀ c : IOP.Col, c.val < 29 → ∀ r : IOP.Row, t₁ c r = t₂ c r)
    (z : IOP.Challenges F) (θ : F) (y : Payment.Point) (μ : F) (x : Payment.Point) :
    rowTermNK s t₁ z θ y x + helperTermNK t₁ μ x =
      rowTermNK s t₂ z θ y x + helperTermNK t₂ μ x := by
  have hop : ∀ (i : Fin 4) (c : IOP.Col), c.val < 29 →
      Payment.openedAt t₁ x i c = Payment.openedAt t₂ x i c := by
    intro i c hc
    unfold Payment.openedAt
    apply Finset.sum_congr rfl; intro r _
    rw [heq c hc r]
  have hslot : ∀ (s0 : Payment.Edge → Payment.Endpoint) (j : ℕ) (ch : F × F),
      atSlotNK s x (Payment.openedAt t₁ x) s0 j ch =
        atSlotNK s x (Payment.openedAt t₂ x) s0 j ch := by
    intro s0 j ch
    unfold atSlotNK; dsimp only
    refine Prod.ext (congrArg (ch.2 - ·) (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_)) rfl
    have hbase : (fun (c : Fin 27) (_ : IOP.Row) => Payment.openedAt t₁ x 0 (IOP.baseCol c)) =
        (fun (c : Fin 27) (_ : IOP.Row) => Payment.openedAt t₂ x 0 (IOP.baseCol c)) := by
      funext c _; exact hop 0 (IOP.baseCol c) (by simp [IOP.baseCol]; omega)
    exact congrArg (fun fn => Polynomial.eval ch.1 (Payment.patternNK fn i (s0 (Payment.edgeNK i)))) hbase
  have hpt : atPointNK s z x (Payment.openedAt t₁ x) =
      atPointNK s z x (Payment.openedAt t₂ x) := by
    funext j; unfold atPointNK
    have hst (k : Fin 4) : (fun m => Payment.openedAt t₁ x k (IOP.baseCol ⟨m % 27, by omega⟩)) =
        (fun m => Payment.openedAt t₂ x k (IOP.baseCol ⟨m % 27, by omega⟩)) := by
      funext m; exact hop k _ (by simp [IOP.baseCol]; omega)
    dsimp only; simp only [hst]
    split_ifs
    · rfl
    · rfl
    · unfold helperAtNK
      rw [hslot, hslot, hslot, hslot, hop 0 27 (by decide)]
    · unfold helperAtNK
      rw [hslot, hslot, hslot, hslot, hop 0 28 (by decide)]
  unfold rowTermNK helperTermNK
  rw [hpt, hop 0 27 (by decide), hop 0 28 (by decide)]

#print axioms jointVecNK_block01_eq_h12
#print axioms c2Col10_eq_secondNK
#print axioms fromCols_eq_fullTraceNK_lt29
#print axioms terminalNK_congr_lt29
end V2.NKWallet.Join.ArithCommitMathNK
