import ArithExactMasks
import ArithLog
import Evaluation7
import B12HelperRows

noncomputable section
namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.R3.FieldOrder V2.Helper3 V2.MultiRho3
open aspis_core.field aspis_core.field.quintic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Trial.model Trial.pointsOf Online.next
  fullMerkleLayer sumcheckTrace drawAt

/-! ### 1. Exact `F` / `Quintic` byte encoding agreement -/

def encF (x : F) : Bytes :=
  (List.ofFn (fun k : Fin 5 => le32 (Payload.quinticBasis x k).val)).flatten

theorem quinticBasis_absF (q : Quintic) (k : Fin 5) :
    Payload.quinticBasis (absF q) k = absM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := by
  have hbasis : ∀ {f : Polynomial M} (h : f ≠ 0) {n : ℕ} (d : f.natDegree = n) (x : Fin n → M),
      (Payload.basis h d).symm x =
        ∑ i : Fin n, algebraMap M (AdjoinRoot f) (x i) * AdjoinRoot.root f ^ i.val := by
    intro f h n d x
    let b := AdjoinRoot.powerBasis h
    have eq : b.dim = n := (AdjoinRoot.powerBasis_dim h).trans d
    let e := finCongr eq
    change b.basis.equivFun.symm (fun i => x (e i)) = _
    rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro i _
    rw [PowerBasis.basis_eq_pow, Algebra.smul_def]; rfl
  have hpb : Payload.quinticBasis (absF q) = fun r : Fin 5 => absM31 (ProverRefine2.limb q r.val) := by
    apply Payload.quinticBasis.symm.injective
    rw [Equiv.symm_apply_apply, Payload.quinticBasis, hbasis]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
      pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    unfold absF eval5; simp only [← add_assoc]
  rw [congrFun hpb k]; unfold ProverRefine2.limb
  rw [List.getElem?_eq_getElem (by rw [q.property]; exact k.isLt)]; rfl

theorem quinticBytes_eq_encF (q : Quintic) (hq : CanonF q) :
    quinticBytes q = encF (absF q) := by
  have hlimb : ∀ k : Fin 5,
      (Payload.quinticBasis (absF q) k).val =
        (q.val[k.val]'(by rw [q.property]; exact k.isLt)).val := by
    intro k
    rw [quinticBasis_absF]
    have hc : CanonM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := by
      have hl : q.val[k.val]'(by rw [q.property]; exact k.isLt) = ProverRefine2.limb q k.val := by
        unfold ProverRefine2.limb
        rw [List.getElem?_eq_getElem (by rw [q.property]; exact k.isLt)]; rfl
      rw [hl]; fin_cases k
      · exact hq.1
      · exact hq.2.1
      · exact hq.2.2.1
      · exact hq.2.2.2.1
      · exact hq.2.2.2.2
    unfold absM31; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  have hqb : quinticBytes q =
      (List.ofFn (fun k : Fin 5 =>
        le32 (q.val[k.val]'(by rw [q.property]; exact k.isLt)).val)).flatten := by
    unfold quinticBytes ProverRefine2.limb
    have hl : q.val.length = 5 := q.property
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
      List.getElem?_eq_getElem (by omega : 0 < q.val.length),
      List.getElem?_eq_getElem (by omega : 1 < q.val.length),
      List.getElem?_eq_getElem (by omega : 2 < q.val.length),
      List.getElem?_eq_getElem (by omega : 3 < q.val.length),
      List.getElem?_eq_getElem (by omega : 4 < q.val.length),
      Option.getD_some]
  rw [hqb, encF]
  congr 1; apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, hlimb]

theorem flatten_encF_eq_words {m : ℕ} (f : Fin m → F) :
    (List.ofFn (fun j : Fin m => encF (f j))).flatten =
      (List.ofFn (fun k : Fin (5 * m) =>
        le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 k.val) (f ⟨k.val / 5, by omega⟩)).val)).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    have hsplit : (List.ofFn (fun k : Fin (5 * (m + 1)) =>
        le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 k.val) (f ⟨k.val / 5, by omega⟩)).val)) =
      (List.ofFn (fun k : Fin 5 =>
        le32 (Concrete.Fibre.Base.proj k (f 0)).val)) ++
      (List.ofFn (fun k : Fin (5 * m) =>
        le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 k.val) (f ⟨k.val / 5 + 1, by omega⟩)).val)) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have hi_lt : i < 5 * (m + 1) := by rw [List.length_ofFn] at h1; exact h1
      rw [List.getElem_ofFn, List.getElem_append]
      by_cases hi : i < 5
      · rw [dite_eq_left (by simpa using hi), List.getElem_ofFn]
        have hd : i / 5 = 0 := Nat.div_eq_of_lt hi
        have hf : Fin.ofNat 5 i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
        simp only [hd, hf]; rfl
      · rw [dite_eq_right (by simpa using hi), List.getElem_ofFn]
        simp only [List.length_ofFn]
        have hf : Fin.ofNat 5 i = Fin.ofNat 5 (i - 5) := Fin.ext (by
          change i % 5 = (i - 5) % 5; omega)
        have hd : (⟨i / 5, by omega⟩ : Fin (m + 1)) = ⟨(i - 5) / 5 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hf, hd]
    rw [hsplit, List.flatten_append, ih (fun j => f j.succ)]
    rfl

/-! ### 2. Exact C2 columns (`a1`, `a2`) and `fromCols = fullTrace` -/

private theorem scatter_eq_single' {n : ℕ} (idx : Fin n → Fin 3072) (v : Fin n → F) (j : Fin 3072) :
    scatter idx v j = ∑ k : Fin n, if j = idx k then v k else 0 := by
  simp only [scatter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero]

private theorem logical_block'' (b : Fin 3) (j : Fin 1024) :
    logical (atCol b j) = ⟨1024 * b.val + (Payment.swapDigits j).val, by omega⟩ := by
  apply Fin.ext
  unfold logical atCol
  have hdiv : (1024 * b.val + j.val) / 1024 = b.val := by omega
  have hmod : (1024 * b.val + j.val) % 1024 = j.val := by omega
  dsimp only
  rw [hdiv]
  congr 1
  have hfin : (⟨(1024 * b.val + j.val) % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = j :=
    Fin.ext hmod
  rw [hfin]

private theorem swap_1023'' : Payment.swapDigits (1023 : Fin 1024) = 1023 := by decide

private theorem inactive_iff_mask'' (j : Fin 1024) :
    Concrete.inactive j.val = !isActiveMask24 (Payment.swapDigits j).val := by
  have h := V2.ProverRefine4.isActiveMask24_eq_not_inactive j.val j.isLt
  change Concrete.inactive j.val = !isActiveMask24 (Concrete.row j.val)
  rw [h, Bool.not_not]

private theorem readRow_rustActiveRow (k : Fin 213) :
    Payment.Pin3.readRow (V2.Helper3.rustActiveRow k) = (Payment.swapDigits (V2.Helper3.rustActiveIdx k)).val := by
  unfold Payment.Pin3.readRow V2.Helper3.rustActiveRow
  have hperm : Payment.perm.symm (Payment.number.symm (V2.Helper3.rustActiveIdx k)) =
      Payment.number.symm (Payment.swapDigits (V2.Helper3.rustActiveIdx k)) := by
    apply Payment.perm.injective
    rw [Equiv.apply_symm_apply, ZK3.P15.perm_number_symm, Payment.involution]
  rw [hperm, Equiv.apply_symm_apply]

private theorem active_inj : Function.Injective activeCol := by
  intro k1 k2 heq
  have hv := congrArg Fin.val heq
  simp only [activeCol] at hv
  have h1 := (Concrete.column_spec (fun j => !Concrete.inactive j) (k1.val % 213)).1
  have h2 := (Concrete.column_spec (fun j => !Concrete.inactive j) (k2.val % 213)).1
  have hdiv : k1.val / 213 = k2.val / 213 := by omega
  have hcol : Concrete.column (fun j => !Concrete.inactive j) (k1.val % 213) =
      Concrete.column (fun j => !Concrete.inactive j) (k2.val % 213) := by omega
  have hmod : (⟨k1.val % 213, Nat.mod_lt _ (by decide)⟩ : Fin 213) =
      ⟨k2.val % 213, Nat.mod_lt _ (by decide)⟩ :=
    rustActiveIdx_inj (Fin.ext hcol)
  have hm := congrArg Fin.val hmod
  dsimp only at hm
  exact Fin.ext (by omega)

/-- Exact agreement of blocks 0 and 1 of `jointVec` with `a1` and `a2`
(the coefficient arrays committed in C2). -/
theorem jointVec_block01_eq_h12
    (H : V2.MultiRho3.Hash) (a : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layout (fun j => expansionWord H a (H (List.ofFn a.bytes)) s (i, j))))
    (act : V F 426)
    (h1_rows h2_rows a1 a2 : Array Quintic 1024#usize)
    (hh1_inact : ∀ r : Fin 1024, isActiveMask24 r.val = false →
      absF (h1_rows.val[r.val]'(by rw [h1_rows.property]; exact r.isLt)) =
        if r.val = 1023 then
          (drawAt H a s i ⟨r.val, by omega⟩).get (allRows H a s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24 t.val),
              (drawAt H a s i ⟨t.val, by omega⟩).get (allRows H a s i ok _)
        else (drawAt H a s i ⟨r.val, by omega⟩).get (allRows H a s i ok _))
    (hh2_inact : ∀ r : Fin 1024, isActiveMask24 r.val = false →
      absF (h2_rows.val[r.val]'(by rw [h2_rows.property]; exact r.isLt)) =
        if r.val = 1023 then
          (drawAt H a s i ⟨1024 + r.val, by omega⟩).get (allRows H a s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24 t.val),
              (drawAt H a s i ⟨1024 + t.val, by omega⟩).get (allRows H a s i ok _)
        else (drawAt H a s i ⟨1024 + r.val, by omega⟩).get (allRows H a s i ok _))
    (hh_act : ∀ k : Fin 426,
      if h : k.val < 213 then
        let r := Payment.Pin3.readRow (V2.Helper3.rustActiveRow ⟨k.val, h⟩)
        absF (h1_rows.val[r]'(by rw [h1_rows.property]; exact (Payment.number _).isLt)) = act k
      else
        let r := Payment.Pin3.readRow (V2.Helper3.rustActiveRow ⟨k.val - 213, by omega⟩)
        absF (h2_rows.val[r]'(by rw [h2_rows.property]; exact (Payment.number _).isLt)) = act k)
    (ha1 : ∀ j : Fin 1024, a1.val[j.val]'(by rw [a1.property]; exact j.isLt) =
      h1_rows.val[(Payment.swapDigits j).val]'(by rw [h1_rows.property]; exact (Payment.swapDigits j).isLt))
    (ha2 : ∀ j : Fin 1024, a2.val[j.val]'(by rw [a2.property]; exact j.isLt) =
      h2_rows.val[(Payment.swapDigits j).val]'(by rw [h2_rows.property]; exact (Payment.swapDigits j).isLt)) :
    let raw := fun k => expansionWord H a (H (List.ofFn a.bytes)) s (i, k)
    (∀ j : Fin 1024, jointVec e₀ (layout raw) act (atCol 0 j) =
      absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt))) ∧
    (∀ j : Fin 1024, jointVec e₀ (layout raw) act (atCol 1 j) =
      absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt))) := by
  intro raw
  let pts : Points := defaultPoints
  have haux : ∀ (b : Fin 2) (j : Fin 1024),
      jointVec e₀ (layout raw) act (atCol ⟨b.val, by omega⟩ j) =
        if b.val = 0 then absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt))
        else absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt)) := by
    intro b j
    rw [← jointVecEq e₀ pts (layout raw) act]
    unfold together
    simp only [Pi.add_apply, scatter_eq_single']
    have hmask0 : (∑ k : Fin 280, if atCol ⟨b.val, by omega⟩ j = maskCol k then
        (Concrete.corrected pts (PrivateDraws.take (Ydraw e₀ (layout raw)))).val.2 k else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have hge : 2048 ≤ (maskCol k).val := by unfold maskCol; split_ifs <;> simp
      have hne : atCol ⟨b.val, by omega⟩ j ≠ maskCol k := by
        intro eq; have hv := congrArg Fin.val eq; simp [atCol] at hv; omega
      rw [ite_eq_right hne]
    rw [hmask0, add_zero]
    by_cases hin : Concrete.inactive j.val = true
    · -- Inactive column: active scatter is 0, spare scatter is `corrected_spare_eq`
      have hact0 : (∑ k : Fin 426, if atCol ⟨b.val, by omega⟩ j = activeCol k then act k else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hne : atCol ⟨b.val, by omega⟩ j ≠ activeCol k := by
          intro eq; have hv := congrArg Fin.val eq
          have hspec := (Concrete.column_spec (fun m => !Concrete.inactive m) (k.val % 213)).1
          simp only [atCol, activeCol] at hv
          have hj_eq : j.val = Concrete.column (fun m => !Concrete.inactive m) (k.val % 213) := by omega
          have hfa := V2.Helper3.rustActiveIdx_active ⟨k.val % 213, Nat.mod_lt _ (by decide)⟩
          simp only [V2.Helper3.rustActiveIdx] at hfa
          rw [← hj_eq, hin] at hfa; cases hfa
        rw [ite_eq_right hne]
      rw [hact0, add_zero]
      obtain ⟨idx, hidx⟩ := Concrete.member Concrete.inactiveSize j.isLt hin
      let k0 : Fin 2366 := ⟨811 * b.val + idx.val, by omega⟩
      have hsp_eq : atCol ⟨b.val, by omega⟩ j = spareCol k0 := by
        apply Fin.ext
        unfold atCol spareCol
        by_cases hb0 : b.val = 0
        · rw [dite_eq_left (by simp only [k0, hb0]; omega)]
          simp only [k0, hb0, mul_zero, zero_add, Nat.div_eq_of_lt idx.isLt, Nat.mod_eq_of_lt idx.isLt, hidx]
        · have hb1 : b.val = 1 := by omega
          rw [dite_eq_left (by simp only [k0, hb1]; omega)]
          have hdiv : (811 * 1 + idx.val) / 811 = 1 := by omega
          have hmod : (811 * 1 + idx.val) % 811 = idx.val := by omega
          simp only [k0, hb1, hdiv, hmod, hidx]
      rw [Finset.sum_eq_single k0]
      · rw [ite_eq_left hsp_eq, corrected_spare_eq H a s i ok pts k0]
        have hdiv : (spareCol k0).val / 1024 = b.val := by rw [← hsp_eq]; simp [atCol]; omega
        have hmod : (spareCol k0).val % 1024 = j.val := by rw [← hsp_eq]; simp [atCol]
        have hcr : Concrete.correctionRow ⟨(spareCol k0).val / 1024, by have := (spareCol k0).isLt; omega⟩ = 1023 := by
          unfold Concrete.correctionRow; exact ite_eq_left (by dsimp only; omega)
        have hlog : logical (spareCol k0) = ⟨1024 * b.val + (Payment.swapDigits j).val, by omega⟩ := by
          rw [← hsp_eq]; exact logical_block'' ⟨b.val, by omega⟩ j
        have h1023_iff : (j.val = 1023) ↔ ((Payment.swapDigits j).val = 1023) := by
          constructor
          · intro h; have : j = 1023 := Fin.ext h; subst this; decide
          · intro h; have : Payment.swapDigits j = 1023 := Fin.ext h
            have := congrArg Payment.swapDigits this
            rw [Payment.involution, swap_1023''] at this; exact congrArg Fin.val this
        have hcond : ((spareCol k0).val % 1024 = 1023) ↔ ((Payment.swapDigits j).val = 1023) := by
          rw [hmod]; exact h1023_iff
        have hmask_fa : isActiveMask24 (Payment.swapDigits j).val = false := by
          have h1 := inactive_iff_mask'' j
          rw [hin] at h1
          cases ha : isActiveMask24 (Payment.swapDigits j).val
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
      · intro k _ hne; rw [ite_eq_right (fun h => hne (spare_inj (h.symm.trans hsp_eq)))]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · -- Active column: spare scatter is 0, active scatter is `act k0`
      have hact_b : (!Concrete.inactive j.val) = true := by simp [hin]
      have hsp0 : (∑ k : Fin 2366, if atCol ⟨b.val, by omega⟩ j = spareCol k then
          (Concrete.corrected pts (PrivateDraws.take (Ydraw e₀ (layout raw)))).val.1 k else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hne : atCol ⟨b.val, by omega⟩ j ≠ spareCol k := by
          intro eq; have hv := congrArg Fin.val eq
          by_cases hk : k.val < 1622
          · simp only [atCol, spareCol, dite_eq_left hk] at hv
            have hspec := (Concrete.column_spec Concrete.inactive (k.val % 811)).1
            have hj_eq : j.val = Concrete.column Concrete.inactive (k.val % 811) := by omega
            have hmem := inactive_col_is_inactive ⟨k.val % 811, Nat.mod_lt _ (by decide)⟩
            rw [← hj_eq] at hmem; exact hin hmem
          · simp only [atCol, spareCol, dite_eq_right hk, Concrete.spareIndex] at hv; omega
        rw [ite_eq_right hne]
      rw [hsp0, zero_add]
      obtain ⟨idx, hidx⟩ := Concrete.member Concrete.activeSize j.isLt hact_b
      let k0 : Fin 426 := ⟨213 * b.val + idx.val, by omega⟩
      have hact_eq : atCol ⟨b.val, by omega⟩ j = activeCol k0 := by
        apply Fin.ext
        have hdiv : k0.val / 213 = b.val := by simp only [k0]; omega
        have hmod : k0.val % 213 = idx.val := by simp only [k0]; omega
        simp only [atCol, activeCol, hdiv, hmod, hidx]
      rw [Finset.sum_eq_single k0]
      · rw [ite_eq_left hact_eq]
        have hridx : V2.Helper3.rustActiveIdx idx = j := Fin.ext hidx
        have hread := readRow_rustActiveRow idx
        rw [hridx] at hread
        have hget_idx : ∀ (l : List Quintic) {m n : ℕ} (hm : m < l.length) (hn : n < l.length),
            m = n → l[m]'hm = l[n]'hn := fun _ _ _ _ _ h => by subst h; rfl
        have hka := hh_act k0
        by_cases hb0 : b.val = 0
        · have hklt : k0.val < 213 := by simp only [k0, hb0]; omega
          rw [dite_eq_left hklt] at hka
          have hidx_eq : (⟨k0.val, hklt⟩ : Fin 213) = idx := Fin.ext (by simp [k0, hb0])
          rw [hidx_eq] at hka
          rw [ite_eq_left hb0, ha1 j, ← hka]
          exact congrArg absF (hget_idx h1_rows.val _ _ hread)
        · have hb1 : b.val = 1 := by omega
          have hknlt : ¬ k0.val < 213 := by simp only [k0, hb1]; omega
          rw [dite_eq_right hknlt] at hka
          have hidx_eq : (⟨k0.val - 213, by omega⟩ : Fin 213) = idx := Fin.ext (by simp [k0, hb1])
          rw [hidx_eq] at hka
          rw [ite_eq_right hb0, ha2 j, ← hka]
          exact congrArg absF (hget_idx h2_rows.val _ _ hread)
      · intro k _ hne; rw [ite_eq_right (fun h => hne (active_inj (h.symm.trans hact_eq)))]
      · intro h; exact absurd (Finset.mem_univ k0) h
  exact ⟨fun j => by simpa using haux 0 j, fun j => by simpa using haux 1 j⟩

/-- Exact equality `c2Col10 a1 a2 = (realArith e₀ a t actOf).second (W.expansion i) raw`
whenever `a1, a2` satisfy `jointVec_block01_eq_h12` for `act = actOf (X (W.expansion i)) (copyCh e₀ raw)`. -/
theorem c2Col10_eq_second
    (H : V2.MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFn) (rawP : Prefix)
    (a1 a2 : Array Quintic 1024#usize)
    (h0 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 0 j) =
        absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)))
    (h1 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 1 j) =
        absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt))) :
    let W := permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
    c2Col10 a1 a2 = (realArith e₀ a t actOf).second (W.expansion i) rawP := by
  intro W
  funext c j
  unfold c2Col10 realArith
  dsimp only
  rw [Online.Wire.coeffs, face, Equiv.apply_symm_apply]
  have hW : W.expansion i = layout (fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)) := rfl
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

/-- Exact equality `V2.Prover7.fromCols cols c r = fullTrace pts fix u c r` for all
columns `c < 29` (the 27 base columns and both helper columns `h1, h2`). -/
theorem fromCols_eq_fullTrace_lt29
    (H : V2.MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFn) (rawP : Prefix) (pts : Points)
    (cols : f5w24_prover.ColumnsRef)
    (a1 a2 : Array Quintic 1024#usize)
    (hbase_row : ∀ (c : Fin 27) (r : Fin 1024),
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      absM31 ((cols.base.val[c.val]'(by rw [cols.base.property]; exact c.isLt)).val[r.val]'(by
        rw [(cols.base.val[c.val]'(by rw [cols.base.property]; exact c.isLt)).property]; exact r.isLt)) =
        (freeMap (X (layout raw)) + t) c (Payment.rowOrder r))
    (ha1_row : ∀ j : Fin 1024, a1.val[j.val]'(by rw [a1.property]; exact j.isLt) =
      cols.h1.val[(Payment.swapDigits j).val]'(by rw [cols.h1.property]; exact (Payment.swapDigits j).isLt))
    (ha2_row : ∀ j : Fin 1024, a2.val[j.val]'(by rw [a2.property]; exact j.isLt) =
      cols.h2.val[(Payment.swapDigits j).val]'(by rw [cols.h2.property]; exact (Payment.swapDigits j).isLt))
    (hj0 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 0 j) =
        absF (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)))
    (hj1 : ∀ j : Fin 1024,
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 1 j) =
        absF (a2.val[j.val]'(by rw [a2.property]; exact j.isLt)))
    (c : IOP.Col) (hc : c.val < 29) (r : IOP.Row) :
    let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
    let act := actOf (X (layout raw)) (copyCh e₀ rawP)
    let fix := realFixed e₀ t (X (layout raw)) rawP act
    let u := Concrete.corrected pts (PrivateDraws.take (Ydraw e₀ (layout raw)))
    V2.Prover7.fromCols cols c r = fullTrace pts fix u c r := by
  intro raw act fix u
  unfold V2.Prover7.fromCols fullTrace colsEval
  have hord : Payment.rowOrder.symm r = Payment.swapDigits (Payment.number r) := by
    apply Payment.rowOrder.injective
    rw [Equiv.apply_symm_apply]
    apply Payment.number.injective
    apply Fin.ext
    symm; rw [Payment.rowNumber]
    exact congrArg Fin.val (Payment.involution (Payment.number r))
  by_cases hc27 : c.val < 27
  · rw [dite_eq_left hc27, ite_eq_left hc27]
    simp only [fix, realFixed, realTrace, dite_eq_left hc27]
    rw [hbase_row ⟨c.val, hc27⟩ (Payment.rowOrder.symm r), Equiv.apply_symm_apply]
  · rw [dite_eq_right hc27, ite_eq_right hc27]
    by_cases hc28 : c.val = 27
    · rw [ite_eq_left hc28, ite_eq_left hc28]
      rw [hord, ← ha1_row (Payment.number r), ← hj0 (Payment.number r),
        ← jointVecEq e₀ pts (layout raw) act]
      unfold together
      simp only [Pi.add_apply]
      have hmask0 : scatter maskCol u.val.2 (atCol 0 (Payment.number r)) = 0 := by
        rw [scatter_eq_single']
        apply Finset.sum_eq_zero; intro k _
        have hge : 2048 ≤ (maskCol k).val := by unfold maskCol; split_ifs <;> simp
        rw [ite_eq_right (fun h => by have := congrArg Fin.val h; simp [atCol] at this; omega)]
      have hfix27 : fix.t 27 r = scatter activeCol act (atCol 0 (Payment.number r)) := by
        simp only [fix, realFixed, realTrace]
        rw [dite_eq_right (by decide : ¬ (27 : IOP.Col).val < 27),
          ite_eq_left (by decide : (27 : IOP.Col).val = 27)]
      rw [hmask0, add_zero, ← hfix27, add_comm]
      apply congrArg (fix.t 27 r + ·)
      rw [scatter_eq_single']
      have hsp_split : (∑ k : Fin 2366, if atCol 0 (Payment.number r) = spareCol k then u.val.1 k else 0) =
          ∑ j : Fin 811, if (Payment.number r).val = Concrete.column Concrete.inactive j.val then
            u.val.1 ⟨j.val, by omega⟩ else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 2366 => k.val < 811)]
        have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin 2366 => ¬ k.val < 811),
            if atCol 0 (Payment.number r) = spareCol k then u.val.1 k else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hge : 811 ≤ k.val := by simp only [Finset.mem_filter] at hk; omega
          have hne : atCol 0 (Payment.number r) ≠ spareCol k := by
            intro eq; have hv := congrArg Fin.val eq
            by_cases hk2 : k.val < 1622
            · simp only [atCol, spareCol, dite_eq_left hk2] at hv
              have hd : k.val / 811 = 1 := by omega
              have hlt := (Payment.number r).isLt
              omega
            · simp only [atCol, spareCol, dite_eq_right hk2, Concrete.spareIndex] at hv
              have hlt := (Payment.number r).isLt
              omega
          rw [ite_eq_right hne]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin 811)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
        · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
        · intro k hk
          have hlt : k.val < 811 := (Finset.mem_filter.mp hk).2
          have hiff : (atCol 0 (Payment.number r) = spareCol k) ↔
              ((Payment.number r).val = Concrete.column Concrete.inactive k.val) := by
            simp only [Fin.ext_iff, atCol, spareCol, dite_eq_left (show k.val < 1622 by omega),
              Fin.val_zero, mul_zero, zero_add, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
          exact if_congr hiff rfl rfl
      exact hsp_split
    · have hc29 : c.val = 28 := by omega
      rw [ite_eq_right hc28, ite_eq_right hc28, ite_eq_left hc29, ite_eq_left hc29]
      rw [hord, ← ha2_row (Payment.number r), ← hj1 (Payment.number r),
        ← jointVecEq e₀ pts (layout raw) act]
      unfold together
      simp only [Pi.add_apply]
      have hmask0 : scatter maskCol u.val.2 (atCol 1 (Payment.number r)) = 0 := by
        rw [scatter_eq_single']
        apply Finset.sum_eq_zero; intro k _
        have hge : 2048 ≤ (maskCol k).val := by unfold maskCol; split_ifs <;> simp
        rw [ite_eq_right (fun h => by have := congrArg Fin.val h; simp [atCol] at this; omega)]
      have hfix28 : fix.t 28 r = scatter activeCol act (atCol 1 (Payment.number r)) := by
        simp only [fix, realFixed, realTrace]
        rw [dite_eq_right (by decide : ¬ (28 : IOP.Col).val < 27),
          ite_eq_right (by decide : (28 : IOP.Col).val ≠ 27),
          ite_eq_left (by decide : (28 : IOP.Col).val = 28)]
      rw [hmask0, add_zero, ← hfix28, add_comm]
      apply congrArg (fix.t 28 r + ·)
      rw [scatter_eq_single']
      have hsp_split : (∑ k : Fin 2366, if atCol 1 (Payment.number r) = spareCol k then u.val.1 k else 0) =
          ∑ j : Fin 811, if (Payment.number r).val = Concrete.column Concrete.inactive j.val then
            u.val.1 ⟨811 + j.val, by omega⟩ else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 2366 => 811 ≤ k.val ∧ k.val < 1622)]
        have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin 2366 => ¬ (811 ≤ k.val ∧ k.val < 1622)),
            if atCol 1 (Payment.number r) = spareCol k then u.val.1 k else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hout : k.val < 811 ∨ 1622 ≤ k.val := by simp only [Finset.mem_filter] at hk; omega
          have hne : atCol 1 (Payment.number r) ≠ spareCol k := by
            intro eq; have hv := congrArg Fin.val eq
            rcases hout with hlt1 | hge2
            · simp only [atCol, spareCol, dite_eq_left (show k.val < 1622 by omega)] at hv
              have hd : k.val / 811 = 0 := Nat.div_eq_of_lt hlt1
              have hspec := (Concrete.column_spec Concrete.inactive (k.val % 811)).1
              rw [hd] at hv; omega
            · simp only [atCol, spareCol, dite_eq_right (show ¬ k.val < 1622 by omega), Concrete.spareIndex] at hv
              have hlt := (Payment.number r).isLt
              omega
          rw [ite_eq_right hne]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k.val - 811, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin 811)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext (by omega)
        · intro j _; exact ⟨⟨811 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
        · intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          have hiff : (atCol 1 (Payment.number r) = spareCol k) ↔
              ((Payment.number r).val = Concrete.column Concrete.inactive (k.val - 811)) := by
            simp only [Fin.ext_iff, atCol, spareCol, dite_eq_left (show k.val < 1622 by omega), Fin.val_one]
            have hd : k.val / 811 = 1 := by omega
            have hm : k.val % 811 = k.val - 811 := by omega
            rw [hd, hm]; omega
          refine if_congr hiff ?_ rfl
          exact congrArg u.val.1 (Fin.ext (by dsimp; omega))
      exact hsp_split

/-- `V2.Prover7.terminal` depends only on columns `0..28`, so agreement of two traces
on columns `< 29` implies equality of `rowTerm + helperTerm`. -/
theorem terminal_congr_lt29 (s : Payment.Statement) (t₁ t₂ : IOP.Trace F)
    (heq : ∀ c : IOP.Col, c.val < 29 → ∀ r : IOP.Row, t₁ c r = t₂ c r)
    (z : IOP.Challenges F) (θ : F) (y : Payment.Point) (μ : F) (x : Payment.Point) :
    Payment.Pin3.rowTerm s t₁ z θ y x + Payment.Pin3.helperTerm t₁ μ x =
      Payment.Pin3.rowTerm s t₂ z θ y x + Payment.Pin3.helperTerm t₂ μ x := by
  have hop : ∀ (i : Fin 4) (c : IOP.Col), c.val < 29 →
      Payment.openedAt t₁ x i c = Payment.openedAt t₂ x i c := by
    intro i c hc
    unfold Payment.openedAt
    apply Finset.sum_congr rfl; intro r _
    rw [heq c hc r]
  have hslot : ∀ (s0 : Payment.Edge → Payment.Endpoint) (j : ℕ) (ch : F × F),
      Payment.Pin3.atSlot s x (Payment.openedAt t₁ x) s0 j ch =
        Payment.Pin3.atSlot s x (Payment.openedAt t₂ x) s0 j ch := by
    intro s0 j ch
    unfold Payment.Pin3.atSlot; dsimp only
    refine Prod.ext (congrArg (ch.2 - ·) (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_)) rfl
    have hbase : (fun (c : Fin 27) (_ : IOP.Row) => Payment.openedAt t₁ x 0 (IOP.baseCol c)) =
        (fun (c : Fin 27) (_ : IOP.Row) => Payment.openedAt t₂ x 0 (IOP.baseCol c)) := by
      funext c _; exact hop 0 (IOP.baseCol c) (by simp [IOP.baseCol]; omega)
    exact congrArg (fun fn => Polynomial.eval ch.1 (Payment.Pin3.pattern fn i (s0 (Payment.Pin3.edge i)))) hbase
  have hpt : Payment.Pin3.atPoint s z x (Payment.openedAt t₁ x) =
      Payment.Pin3.atPoint s z x (Payment.openedAt t₂ x) := by
    funext j; unfold Payment.Pin3.atPoint
    have hst (k : Fin 4) : (fun m => Payment.openedAt t₁ x k (IOP.baseCol ⟨m % 27, by omega⟩)) =
        (fun m => Payment.openedAt t₂ x k (IOP.baseCol ⟨m % 27, by omega⟩)) := by
      funext m; exact hop k _ (by simp [IOP.baseCol]; omega)
    dsimp only; simp only [hst]
    split_ifs
    · rfl
    · rfl
    · unfold Payment.Pin3.helperAt
      rw [hslot, hslot, hslot, hslot, hop 0 27 (by decide)]
    · unfold Payment.Pin3.helperAt
      rw [hslot, hslot, hslot, hslot, hop 0 28 (by decide)]
  unfold Payment.Pin3.rowTerm Payment.Pin3.helperTerm
  rw [hpt, hop 0 27 (by decide), hop 0 28 (by decide)]

#print axioms quinticBasis_absF
#print axioms quinticBytes_eq_encF
#print axioms flatten_encF_eq_words
#print axioms jointVec_block01_eq_h12
#print axioms c2Col10_eq_second
#print axioms fromCols_eq_fullTrace_lt29
#print axioms terminal_congr_lt29
end V2.Coupling.Fifteen.Arith
