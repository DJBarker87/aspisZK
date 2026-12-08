import R2LGlueMaskCellPred
import ComposeArithmetic25P
import FieldInstanceVb

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis
open PTOP.TraceModelP PTOP.TracePhysP PTOP.TracePhysLayoutP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic25P
open PTOP.LateRowsPivot PTOP.LinkModelPivot
private def eligible1008Bool (k c : Nat) : Bool :=
  !(((k == 6 && 3 ≤ c && c < 13) || (k == 7 && 2 ≤ c && c < 16) || (k == 10 && 10 ≤ c && c < 16))) &&
  !(((k < 6 || k == 8 || k == 12 || k == 14) && c ≤ 10) ||
    (k == 6 && c < 3) || (k == 7 && c < 2) || (k == 9 && c ≤ 10) || (k == 10 && c < 10))

private theorem eligible1008_iff :
    ∀ k : Fin 16, ∀ c : Fin 16,
      eligible1008Bool k.val c.val = true ↔
        (¬ ((1008 + k.val = 1014 ∧ 3 ≤ c.val ∧ c.val < 13) ∨
            (1008 + k.val = 1015 ∧ 2 ≤ c.val ∧ c.val < 16) ∨
            (1008 + k.val = 1018 ∧ 10 ≤ c.val ∧ c.val < 16)) ∧
         ¬ (((k.val < 6 ∨ k.val = 8 ∨ k.val = 12 ∨ k.val = 14) ∧ c.val ≤ 10) ∨
            (k.val = 6 ∧ c.val < 3) ∨ (k.val = 7 ∧ c.val < 2) ∨
            (k.val = 9 ∧ c.val ≤ 10) ∨ (k.val = 10 ∧ c.val < 10))) := by
  decide

attribute [local instance] Classical.propDecidable Classical.decEq

/-!
# Emitted ↔ Model Mask Cell Order, Active Row Masks, Dependent Rows, and Padding Order

Establishes the exact combinatorial and order identifications between the frozen `pin3`
emitted prover and the privacy model (`Compile.compiledSourceModel`):
1. `forestCellFreeNat_iff_eligible`: `forestCellFreeNat r c = true ↔ TraceLinkP.eligible r c`.
2. `copy_active_row_masks_eq_model` and `copyActiveMask_eq_decide_not_allInactive`: exact 64-word
   bitmask equality between `COPY_ACTIVE_ROW_MASKS` and `R0P.copyActiveRowMasks` / `allInactive`.
3. `emittedMaskCell` vs `modelMaskCell` (`Fin 3773 → Fin 16 × Fin 1024`): proved IDENTICAL.
4. `emittedPaddingRow` vs `modelPaddingRow` (`Fin 809 → Fin 1024`): proved IDENTICAL.
5. `emittedDepRow` vs `TraceModelP.depR` (`Fin 16 → Fin 1024`): proved IDENTICAL.
6. `rowIndex39_physicalRow`: `I3.rowIndex39 (TraceModelP.physicalRow j) = j.val`.
-/

/-! ## 1. Uniqueness of strictly increasing `Fin n → Nat` with the same range -/

theorem strictMono_eq_of_range_eq {n : Nat} {f g : Fin n → Nat}
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : ∀ x, (∃ i, f i = x) ↔ (∃ j, g j = x)) :
    f = g := by
  funext i
  suffices ∀ m (hm : m < n), f ⟨m, hm⟩ = g ⟨m, hm⟩ from this i.val i.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hle1 : g ⟨m, hm⟩ ≤ f ⟨m, hm⟩ := by
      obtain ⟨k, hk⟩ := (hrange (f ⟨m, hm⟩)).mp ⟨⟨m, hm⟩, rfl⟩
      by_cases hkm : k.val < m
      · have hfk : f k = g k := ih k.val hkm k.isLt
        have hlt : f k < f ⟨m, hm⟩ := hf (show k < ⟨m, hm⟩ from hkm)
        omega
      · have hmk : (⟨m, hm⟩ : Fin n) ≤ k := Nat.le_of_not_lt hkm
        have hgle : g ⟨m, hm⟩ ≤ g k := hg.monotone hmk
        omega
    have hle2 : f ⟨m, hm⟩ ≤ g ⟨m, hm⟩ := by
      obtain ⟨k, hk⟩ := (hrange (g ⟨m, hm⟩)).mpr ⟨⟨m, hm⟩, rfl⟩
      by_cases hkm : k.val < m
      · have hfk : f k = g k := ih k.val hkm k.isLt
        have hlt : g k < g ⟨m, hm⟩ := hg (show k < ⟨m, hm⟩ from hkm)
        omega
      · have hmk : (⟨m, hm⟩ : Fin n) ≤ k := Nat.le_of_not_lt hkm
        have hfle : f ⟨m, hm⟩ ≤ f k := hf.monotone hmk
        omega
    omega

/-! ## 2. Mask cell predicate equality (`forestCellFreeNat` ↔ `TraceLinkP.eligible`) -/

private theorem valueFee_eq_eligible1008Bool :
    ∀ k : Fin 16, ∀ c : Fin 16,
      (!valueFeeAuxUsedNat (1008 + k.val) c.val) = eligible1008Bool k.val c.val := by
  decide

theorem forestCellFreeNat_iff_eligible (r c : Nat) (hr : r < 1024) (hc : c < 16) :
    forestCellFreeNat r c = true ↔ TraceLinkP.eligible r c := by
  unfold forestCellFreeNat forestPathAuxUsedNat TraceLinkP.eligible
  by_cases h912 : r < 912
  · simp only [h912, ↓reduceIte, decide_eq_true_eq, hr, hc, true_and]
    constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2
  · by_cases h1008 : r < 1008
    · simp only [h912, h1008, ↓reduceIte, hr, hc, true_and]
      have hnotp : ¬ ((r = 1014 ∧ 3 ≤ c ∧ c < 13) ∨ (r = 1015 ∧ 2 ≤ c ∧ True) ∨
          (r = 1018 ∧ 10 ≤ c ∧ True)) := by omega
      rw [and_iff_right hnotp]
      have hmod : r % 16 < 16 := Nat.mod_lt r (by decide)
      have h4 : r % 4 = (r % 16) % 4 := by omega
      rw [h4]
      generalize hm : r % 16 = m at hmod ⊢
      by_cases hc8 : c ≤ 8
      · have hd : decide (c ≤ 8) = true := decide_eq_true hc8
        interval_cases m <;> simp [hd] <;> omega
      · have hd : decide (c ≤ 8) = false := decide_eq_false hc8
        interval_cases m <;> simp [hd] <;> omega
    · simp only [h912, h1008, ↓reduceIte, hr, hc, true_and]
      have hk : r - 1008 < 16 := by omega
      have hr_eq : r = 1008 + (r - 1008) := by omega
      generalize hkd : r - 1008 = k at hk hr_eq ⊢
      subst hr_eq
      have hvf := valueFee_eq_eligible1008Bool ⟨k, hk⟩ ⟨c, hc⟩
      dsimp only at hvf
      rw [hvf]
      simpa only [Nat.add_sub_cancel_left, hc] using eligible1008_iff ⟨k, hk⟩ ⟨c, hc⟩

/-! ## 3. Active row bitmasks (`COPY_ACTIVE_ROW_MASKS` = `R0P.copyActiveRowMasks`) -/

private theorem copy_active_row_masks_list_eq :
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.map (fun x => x.val) =
      (List.finRange 64).map R0P.copyActiveRowMasks := by
  unfold aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS R0P.copyActiveRowMasks
  decide

theorem copy_active_row_masks_eq_model (k : Fin 64) :
    (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[k.val]!).val =
      R0P.copyActiveRowMasks k := by
  have hlen : aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.length = 64 :=
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.property
  have hk : k.val < aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.length := by omega
  have hget := congrArg (fun l => l[k.val]?) copy_active_row_masks_list_eq
  have hl : (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.map (fun x => x.val))[k.val]? =
      some (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[k.val]'hk).val := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
  have hr : ((List.finRange 64).map R0P.copyActiveRowMasks)[k.val]? =
      some (R0P.copyActiveRowMasks k) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)]
    simp [List.getElem_finRange]
  rw [hl, hr, Option.some.injEq] at hget
  rw [getElem!_pos aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val k.val hk]
  exact hget

theorem copyActiveMask_eq_decide_copyActiveRow (i : Fin 1024) :
    Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) =
      decide (R0P.CopyActiveRow i) := by
  have hk : i.val / 16 < 64 := by omega
  have hmask := copy_active_row_masks_eq_model ⟨i.val / 16, hk⟩
  dsimp only at hmask
  rw [hmask]
  unfold R0P.CopyActiveRow
  cases (R0P.copyActiveRowMasks ⟨i.val / 16, hk⟩).testBit (i.val % 16) <;> rfl

private theorem copyActiveRowMasks_zero_val :
    R0P.copyActiveRowMasks ⟨0, by decide⟩ = 6144 := by
  unfold R0P.copyActiveRowMasks
  rfl

private theorem not_copyActiveRow_zero : ¬ R0P.CopyActiveRow 0 := by
  unfold R0P.CopyActiveRow
  change ¬ (R0P.copyActiveRowMasks ⟨0, by decide⟩).testBit 0 = true
  rw [copyActiveRowMasks_zero_val]
  decide

abbrev modelPivot : Fin 10 → Bool := TraceModelP.physicalRow 0

abbrev modelInactiveCode : Finset (Fin 10 → Bool) :=
  R0P.copyInactiveRows.image TraceModelP.physicalRow

theorem allInactive_of_inactive_eq {F E Ch : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot) :
    allInactive modelPivot g = modelInactiveCode := by
  unfold allInactive
  rw [hg]
  have hmem : modelPivot ∈ modelInactiveCode := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_copyActiveRow_zero⟩, rfl⟩
  exact Finset.insert_erase hmem

theorem copyActiveMask_eq_decide_not_allInactive {F E Ch : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot) (i : Fin 1024) :
    Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) =
      decide (TracePhysP.physEquiv i ∉ allInactive modelPivot g) := by
  rw [copyActiveMask_eq_decide_copyActiveRow i, allInactive_of_inactive_eq g hg]
  have hiff : R0P.CopyActiveRow i ↔ TracePhysP.physEquiv i ∉ modelInactiveCode := by
    unfold modelInactiveCode R0P.copyInactiveRows
    change R0P.CopyActiveRow i ↔ TraceModelP.physicalRow i ∉
      (Finset.univ.filter (fun b : Fin 1024 => ¬ R0P.CopyActiveRow b)).image TraceModelP.physicalRow
    rw [Finset.mem_image]
    constructor
    · intro hact ⟨b, hb, hbeq⟩
      have hbi : b = i := TracePhysP.physEquiv.injective hbeq
      subst hbi
      exact (Finset.mem_filter.mp hb).2 hact
    · intro hnot
      by_contra hna
      exact hnot ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩, rfl⟩
  exact decide_eq_decide.mpr hiff

/-! ## 4. Explicit cell list (`emittedMaskCellsList`) and order equality (`emittedMaskCell = modelMaskCell`) -/

/-- Exact column-major, row-increasing list of the 3773 relation-free mask cells
produced by `pool_v1_pair_forest_relation_free_mask_cells_v1`. -/
def emittedMaskCellsList : List (Fin 16 × Fin 1024) :=
  (List.finRange 16).flatMap fun c =>
    ((List.finRange 1024).filter fun r => forestCellFreeNat r.val c.val).map fun r => (c, r)

private theorem countP_mod16_ge13 (k : Nat) :
    (List.range (16 * k)).countP (fun r => decide (r % 16 ≥ 13)) = 3 * k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : List.range (16 * (m + 1)) = List.range (16 * m) ++ List.range' (16 * m) 16 := by
      rw [show 16 * (m + 1) = 16 * m + 16 by omega, List.range_add, List.range'_eq_map_range]
    rw [hsplit, List.countP_append, ih]
    have h16 : (List.range' (16 * m) 16).countP (fun r => decide (r % 16 ≥ 13)) = 3 := by
      rw [List.range'_eq_map_range, List.countP_map]
      simp only [Function.comp_def]
      have hcongr : ∀ x ∈ List.range 16,
          (decide ((16 * m + x) % 16 ≥ 13) = true ↔ decide (x % 16 ≥ 13) = true) := by
        intro x _
        have : (16 * m + x) % 16 = x % 16 := by omega
        rw [this]
      rw [List.countP_congr hcongr]
      decide
    omega

private theorem countP_path_aux_16 (base c : Nat) (hbase : base % 16 = 0) :
    (List.range' base 16).countP (fun r => !forestPathAuxUsedNat r c) =
      if c > 8 then 12 else 8 := by
  rw [List.range'_eq_map_range, List.countP_map]
  simp only [Function.comp_def]
  have hcongr : ∀ x ∈ List.range 16,
      ((!forestPathAuxUsedNat (base + x) c) = true ↔ (!forestPathAuxUsedNat x c) = true) := by
    intro x _
    unfold forestPathAuxUsedNat
    have : (base + x) % 16 = x % 16 := by omega
    rw [this]
  rw [List.countP_congr hcongr]
  by_cases hc : c > 8
  · have hcongr2 : ∀ x ∈ List.range 16,
        ((!forestPathAuxUsedNat x c) = true ↔ (!forestPathAuxUsedNat x 9) = true) := by
      intro x _
      unfold forestPathAuxUsedNat
      have h1 : decide (c ≤ 8) = false := decide_eq_false (by omega)
      have h2 : decide (9 ≤ 8) = false := by decide
      simp [h1, h2]
    rw [List.countP_congr hcongr2, if_pos hc]; decide
  · have hcongr2 : ∀ x ∈ List.range 16,
        ((!forestPathAuxUsedNat x c) = true ↔ (!forestPathAuxUsedNat x 0) = true) := by
      intro x _
      unfold forestPathAuxUsedNat
      have h1 : decide (c ≤ 8) = true := decide_eq_true (by omega)
      have h2 : decide (0 ≤ 8) = true := by decide
      simp [h1, h2]
    rw [List.countP_congr hcongr2, if_neg hc]; decide

private theorem countP_path_aux_96 (c : Nat) :
    (List.range' 912 96).countP (fun r => forestCellFreeNat r c) =
      6 * (if c > 8 then 12 else 8) := by
  have hcongr : ∀ r ∈ List.range' 912 96,
      (forestCellFreeNat r c = true ↔ !forestPathAuxUsedNat r c = true) := by
    intro r hr
    rw [List.mem_range'] at hr
    unfold forestCellFreeNat
    simp [show ¬ r < 912 by omega, show r < 1008 by omega]
  rw [List.countP_congr hcongr]
  have hstep : ∀ k (s : Nat), s % 16 = 0 →
      (List.range' s (16 * k)).countP (fun r => !forestPathAuxUsedNat r c) =
        k * (if c > 8 then 12 else 8) := by
    intro k
    induction k with
    | zero => intro s _; simp
    | succ m ih =>
      intro s hs
      have hsp : List.range' s (16 * (m + 1)) = List.range' s 16 ++ List.range' (s + 16) (16 * m) := by
        rw [show 16 * (m + 1) = 16 + 16 * m by omega, ← List.range'_append]
      rw [hsp, List.countP_append, countP_path_aux_16 s c hs, ih (s + 16) (by omega)]
      ring
  exact hstep 6 912 (by decide)

theorem emittedMaskCellsList_length : emittedMaskCellsList.length = 3773 := by
  have h1 : emittedMaskCellsList.length =
      ((List.range 16).map (fun c => (List.range 1024).countP (fun r => forestCellFreeNat r c))).sum := by
    unfold emittedMaskCellsList
    rw [List.length_flatMap]
    have hmap : (List.finRange 16).map Fin.val = List.range 16 := by
      apply List.ext_getElem <;> simp
    rw [← hmap, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun c _ => by
      rw [List.length_map, ← List.countP_eq_length_filter]
      have hmapR : (List.finRange 1024).map Fin.val = List.range 1024 := by
        apply List.ext_getElem <;> simp
      dsimp only [Function.comp_def]
      rw [← hmapR, List.countP_map]
      rfl)
  rw [h1]
  have hsplit : List.range 1024 = List.range 912 ++ List.range' 912 96 ++ List.range' 1008 16 := by
    rw [List.range_eq_range',
        show (1024 : Nat) = 912 + (96 + 16) by omega,
        ← List.range'_append (s := 0) (m := 912) (n := 96 + 16),
        ← List.range'_append (s := 0 + 912) (m := 96) (n := 16)]
    simp [List.range_eq_range', List.append_assoc]
  have hinner : ∀ c < 16, (List.range 1024).countP (fun r => forestCellFreeNat r c) =
      171 + 6 * (if c > 8 then 12 else 8) +
        (List.range' 1008 16).countP (fun r => forestCellFreeNat r c) := by
    intro c hc
    rw [hsplit, List.countP_append, List.countP_append]
    have h912 : (List.range 912).countP (fun r => forestCellFreeNat r c) = 171 := by
      have hcongr : ∀ r ∈ List.range 912,
          (forestCellFreeNat r c = true ↔ decide (r % 16 ≥ 13) = true) := by
        intro r hr; rw [List.mem_range] at hr; simp [forestCellFreeNat, hr]
      rw [List.countP_congr hcongr]
      simpa using countP_mod16_ge13 57
    rw [h912, countP_path_aux_96 c]
  have hsum : ((List.range 16).map (fun c => (List.range 1024).countP (fun r => forestCellFreeNat r c))).sum =
      ((List.range 16).map (fun c => 171 + 6 * (if c > 8 then 12 else 8))).sum +
      ((List.range 16).map (fun c => (List.range' 1008 16).countP (fun r => forestCellFreeNat r c))).sum := by
    have hcongr : (List.range 16).map (fun c => (List.range 1024).countP (fun r => forestCellFreeNat r c)) =
        (List.range 16).map (fun c => (171 + 6 * (if c > 8 then 12 else 8)) +
          (List.range' 1008 16).countP (fun r => forestCellFreeNat r c)) := by
      apply List.map_congr_left
      intro c hc; exact hinner c (List.mem_range.mp hc)
    rw [hcongr]
    clear hcongr hinner hsplit
    induction List.range 16 with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [hsum]
  have hfirst : ((List.range 16).map (fun c => 171 + 6 * (if c > 8 then 12 else 8))).sum = 3672 := by
    decide
  have hsecond : ((List.range 16).map (fun c => (List.range' 1008 16).countP (fun r => forestCellFreeNat r c))).sum = 101 := by
    have hcongr : (List.range 16).map (fun c => (List.range' 1008 16).countP (fun r => forestCellFreeNat r c)) =
        (List.range 16).map (fun c => (List.range 16).countP (fun k => !valueFeeAuxUsedNat (1008 + k) c)) := by
      apply List.map_congr_left
      intro c _
      rw [List.range'_eq_map_range, List.countP_map]
      simp only [Function.comp_def]
      apply List.countP_congr
      intro k _
      unfold forestCellFreeNat
      simp [show ¬ 1008 + k < 912 by omega, show ¬ 1008 + k < 1008 by omega]
    rw [hcongr]
    decide
  omega

/-- Explicit emitted cell index map `Fin 3773 → Fin 16 × Fin 1024`. -/
def emittedMaskCell (j : Fin 3773) : Fin 16 × Fin 1024 :=
  emittedMaskCellsList[j.val]'(by rw [emittedMaskCellsList_length]; exact j.isLt)

private theorem list_pairwise_finRange (n : Nat) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

private theorem emittedMaskCellsList_pairwise :
    emittedMaskCellsList.Pairwise (fun p q : Fin 16 × Fin 1024 =>
      p.1.val * 1024 + p.2.val < q.1.val * 1024 + q.2.val) := by
  unfold emittedMaskCellsList
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro c _
    rw [List.pairwise_map]
    apply List.Pairwise.filter
    apply (list_pairwise_finRange 1024).imp
    intro a b hab
    dsimp only
    omega
  · apply (list_pairwise_finRange 16).imp
    intro c1 c2 hc x hx y hy
    rw [List.mem_map] at hx hy
    obtain ⟨r1, _, rfl⟩ := hx
    obtain ⟨r2, _, rfl⟩ := hy
    dsimp only
    have hr1 : r1.val < 1024 := r1.isLt
    have hr2 : r2.val < 1024 := r2.isLt
    omega

theorem emittedMaskCell_strictMono :
    StrictMono (fun j : Fin 3773 =>
      (emittedMaskCell j).1.val * 1024 + (emittedMaskCell j).2.val) := by
  intro i j hij
  have hpw := List.pairwise_iff_getElem.mp emittedMaskCellsList_pairwise
  exact hpw i.val j.val (by rw [emittedMaskCellsList_length]; exact i.isLt)
    (by rw [emittedMaskCellsList_length]; exact j.isLt) hij

theorem mem_emittedMaskCellsList_iff (p : Fin 16 × Fin 1024) :
    p ∈ emittedMaskCellsList ↔ forestCellFreeNat p.2.val p.1.val = true := by
  unfold emittedMaskCellsList
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨c, r, hr, hEq⟩
    cases hEq
    exact hr
  · intro h
    exact ⟨p.1, p.2, h, rfl⟩

/-- Explicit model cell index map `Fin 3773 → Fin 16 × Fin 1024` induced by `layout.position.symm`. -/
def modelMaskCell {F E Ch : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 pivot c
      (TraceModelP.elig pivot c) (TraceModelP.depR pivot c))
    (j : Fin 3773) : Fin 16 × Fin 1024 :=
  let x := layout.position.symm j
  (x.1, layout.phys.symm x.2.val)

theorem modelMaskCell_strictMono {F E Ch : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 pivot c
      (TraceModelP.elig pivot c) (TraceModelP.depR pivot c)) :
    StrictMono (fun j : Fin 3773 =>
      (modelMaskCell pivot c layout j).1.val * 1024 + (modelMaskCell pivot c layout j).2.val) := by
  intro i j hij
  dsimp only [modelMaskCell]
  set x := layout.position.symm i
  set y := layout.position.symm j
  have hpos : (layout.position x).val < (layout.position y).val := by
    simpa [x, y] using hij
  by_cases hlt : x.1.val < y.1.val
  · have hx2 : (layout.phys.symm x.2.val).val < 1024 := (layout.phys.symm x.2.val).isLt
    omega
  · by_cases hgt : y.1.val < x.1.val
    · have hbad := layout.columnMajor y x hgt
      omega
    · have heq : x.1 = y.1 := Fin.ext (by omega)
      have hne : x ≠ y := fun h => by
        have : i = j := by simpa [x, y] using congrArg layout.position h
        exact absurd this (Fin.ne_of_lt hij)
      have hne2 : layout.phys.symm x.2.val ≠ layout.phys.symm y.2.val := by
        intro h
        apply hne
        have hv : x.2.val = y.2.val := layout.phys.symm.injective h
        have hxy : ∀ (a b : TraceDraw18 (TraceModelP.elig pivot c) (TraceModelP.depR pivot c)),
            a.1 = b.1 → a.2.val = b.2.val → a = b := by
          rintro ⟨a1, ⟨a2, _⟩⟩ ⟨b1, ⟨b2, _⟩⟩ rfl rfl
          rfl
        exact hxy x y heq hv
      by_cases hrlt : (layout.phys.symm x.2.val).val < (layout.phys.symm y.2.val).val
      · have hval : x.1.val = y.1.val := congrArg Fin.val heq
        omega
      · have hrgt : (layout.phys.symm y.2.val).val < (layout.phys.symm x.2.val).val := by
          have : (layout.phys.symm x.2.val).val ≠ (layout.phys.symm y.2.val).val :=
            fun h => hne2 (Fin.ext h)
          omega
        have hbad := layout.withinLane y x heq.symm hrgt
        omega

/-- **Main Order Theorem (3773 trace mask cells)**: the emitted mask cell stream order
`emittedMaskCell` and the model's decoder order `modelMaskCell` are IDENTICAL at every index `j < 3773`. -/
theorem emittedMaskCell_eq_modelMaskCell {F E Ch : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 pivot c
      (TraceModelP.elig pivot c) (TraceModelP.depR pivot c))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (hshape : TraceModelP.PublicShape pivot c) :
    ∀ j : Fin 3773, emittedMaskCell j = modelMaskCell pivot c layout j := by
  have hkey : (fun j : Fin 3773 =>
      (emittedMaskCell j).1.val * 1024 + (emittedMaskCell j).2.val) =
    (fun j : Fin 3773 =>
      (modelMaskCell pivot c layout j).1.val * 1024 + (modelMaskCell pivot c layout j).2.val) := by
    apply strictMono_eq_of_range_eq emittedMaskCell_strictMono (modelMaskCell_strictMono pivot c layout)
    intro x
    constructor
    · rintro ⟨i, hi⟩
      set p := emittedMaskCell i
      have hmem : p ∈ emittedMaskCellsList := List.getElem_mem _
      have hfree : forestCellFreeNat p.2.val p.1.val = true := (mem_emittedMaskCellsList_iff p).mp hmem
      have helig : TraceLinkP.eligible p.2.val p.1.val :=
        (forestCellFreeNat_iff_eligible p.2.val p.1.val p.2.isLt p.1.isLt).mp hfree
      have hmemR : TraceModelP.physicalRow p.2 ∈ TraceModelP.eligR c p.1 := by
        unfold TraceModelP.eligR
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, helig⟩, rfl⟩
      have hdraw : TraceModelP.physicalRow p.2 ∈ TraceModelP.elig pivot c p.1 ∨
          TraceModelP.physicalRow p.2 = TraceModelP.depR pivot c p.1 := by
        by_cases hd : TraceModelP.physicalRow p.2 = TraceModelP.depR pivot c p.1
        · exact Or.inr hd
        · exact Or.inl (Finset.mem_erase.mpr ⟨hd, hmemR⟩)
      let y : TraceDraw18 (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) :=
        ⟨p.1, ⟨TraceModelP.physicalRow p.2, hdraw⟩⟩
      refine ⟨layout.position y, ?_⟩
      unfold modelMaskCell
      rw [Equiv.symm_apply_apply]
      have hps : layout.phys.symm (TraceModelP.physicalRow p.2) = p.2 := by
        rw [hphys]
        exact TracePhysP.physEquiv.symm_apply_apply p.2
      change p.1.val * 1024 + (layout.phys.symm (TraceModelP.physicalRow p.2)).val = x
      rw [hps]
      exact hi
    · rintro ⟨j, hj⟩
      set y := layout.position.symm j
      set r := layout.phys.symm y.2.val
      have hy2 : y.2.val = TraceModelP.physicalRow r := by
        have h1 : layout.phys r = y.2.val := layout.phys.apply_symm_apply y.2.val
        rw [hphys] at h1
        exact h1.symm
      have hmemR : y.2.val ∈ TraceModelP.eligR c y.1 := by
        rcases y.2.property with h1 | h2
        · exact Finset.mem_of_mem_erase h1
        · rw [h2]
          have hne : (TraceModelP.depCandidates pivot c y.1).Nonempty := by
            refine ⟨⟨1023, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hshape.lastInactive⟩⟩
            have hfree1023 : forestCellFreeNat 1023 y.1.val = true := by
              unfold forestCellFreeNat valueFeeAuxUsedNat; simp
            exact (forestCellFreeNat_iff_eligible 1023 y.1.val (by decide) y.1.isLt).mp hfree1023
          have hdep : TraceModelP.depR pivot c y.1 =
              TraceModelP.physicalRow ((TraceModelP.depCandidates pivot c y.1).max' hne) := by
            unfold TraceModelP.depR; rw [dif_pos hne]
          rw [hdep]
          have hmax := Finset.max'_mem (TraceModelP.depCandidates pivot c y.1) hne
          unfold TraceModelP.depCandidates at hmax
          exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmax).2.1⟩, rfl⟩
      unfold TraceModelP.eligR at hmemR
      obtain ⟨r', hr', hr'eq⟩ := Finset.mem_image.mp hmemR
      have hrr' : r' = r := TracePhysP.physEquiv.injective (hr'eq.trans hy2)
      subst hrr'
      have hfree : forestCellFreeNat r.val y.1.val = true :=
        (forestCellFreeNat_iff_eligible r.val y.1.val r.isLt y.1.isLt).mpr (Finset.mem_filter.mp hr').2
      have hmem : (y.1, r) ∈ emittedMaskCellsList := (mem_emittedMaskCellsList_iff (y.1, r)).mpr hfree
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, by rw [← emittedMaskCellsList_length]; exact hk⟩, ?_⟩
      change (emittedMaskCellsList[k]'hk).1.val * 1024 + (emittedMaskCellsList[k]'hk).2.val = x
      rw [hkeq]
      exact hj
  intro j
  have h := congrFun hkey j
  have h1 : (emittedMaskCell j).2.val < 1024 := (emittedMaskCell j).2.isLt
  have h2 : (modelMaskCell pivot c layout j).2.val < 1024 := (modelMaskCell pivot c layout j).2.isLt
  apply Prod.ext
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)

/-! ## 5. Exact emitted padding row list (`Fin 809 → Fin 1024`) = `layout.paddingOrder` -/

/-- Exact increasing list of the 809 free inactive rows (`r ≠ 0` and inactive). -/
def emittedPaddingRowsList : List (Fin 1024) :=
  (List.finRange 1024).filter fun r =>
    decide (r.val ≠ 0) &&
      !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r.val / 16]!).val (r.val % 16)

theorem emittedPaddingRowsList_length : emittedPaddingRowsList.length = 809 := by
  have hcongr : ∀ r : Fin 1024,
      (decide (r.val ≠ 0) &&
        !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r.val / 16]!).val (r.val % 16)) =
      (decide (r.val ≠ 0) && !(R0P.copyActiveRowMasks ⟨r.val / 16, by omega⟩).testBit (r.val % 16)) := by
    intro r
    have hk := copy_active_row_masks_eq_model ⟨r.val / 16, by omega⟩
    dsimp only at hk
    rw [hk]
  unfold emittedPaddingRowsList
  simp only [hcongr]
  have hcard : ((List.finRange 1024).filter fun r : Fin 1024 =>
      decide (r.val ≠ 0) && !(R0P.copyActiveRowMasks ⟨r.val / 16, by omega⟩).testBit (r.val % 16)).length =
      (Finset.univ.filter fun r : Fin 1024 => r.val ≠ 0 ∧ ¬ R0P.CopyActiveRow r).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 1024).filter _)]
    exact congrArg Finset.card (by
      ext r
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Finset.mem_filter, Finset.mem_univ,
        R0P.CopyActiveRow, Bool.eq_false_iff])
  rw [hcard]
  have h810 : (R0P.copyInactiveRows.erase 0).card = 809 := by
    have hmem0 : (0 : Fin 1024) ∈ R0P.copyInactiveRows :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_copyActiveRow_zero⟩
    have h810' : R0P.copyInactiveRows.card = 810 := by
      have hcard_word : ∀ w : Fin 64,
          ((Finset.univ.filter fun b : Fin 16 =>
            !(R0P.copyActiveRowMasks w).testBit b.val).card) =
          (List.finRange 16).countP (fun b : Fin 16 => !(R0P.copyActiveRowMasks w).testBit b.val) := by
        intro w
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 16).filter _)]
        exact congrArg Finset.card (by
          ext b; simp [List.mem_toFinset, List.mem_filter, List.mem_finRange])
      have hbij : R0P.copyInactiveRows.card =
          ∑ w : Fin 64, (Finset.univ.filter fun b : Fin 16 =>
            !(R0P.copyActiveRowMasks w).testBit b.val).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun r _ => ⟨⟨r.val / 16, by omega⟩, ⟨r.val % 16, by omega⟩⟩) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          have hna := (Finset.mem_filter.mp hr).2
          unfold R0P.CopyActiveRow at hna
          cases hb : (R0P.copyActiveRowMasks ⟨r.val / 16, by omega⟩).testBit (r.val % 16)
          · rfl
          · exact absurd hb hna
        · intro a _ b _ hab
          have hw : a.val / 16 = b.val / 16 := congrArg (fun p => p.1.val) hab
          have hb : a.val % 16 = b.val % 16 := congrArg (fun p => p.2.val) hab
          exact Fin.ext (by omega)
        · intro ⟨w, b⟩ hwb
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hwb
          refine ⟨⟨16 * w.val + b.val, by omega⟩, ?_, ?_⟩
          · simp only [R0P.copyInactiveRows, R0P.CopyActiveRow, Finset.mem_filter, Finset.mem_univ, true_and]
            have hdiv : (16 * w.val + b.val) / 16 = w.val := by omega
            have hmod : (16 * w.val + b.val) % 16 = b.val := by omega
            have hw' : (⟨(16 * w.val + b.val) / 16, by omega⟩ : Fin 64) = w := Fin.ext hdiv
            rw [hw', hmod]
            intro ht; rw [ht] at hwb; cases hwb
          · exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))
      rw [hbij]
      simp_rw [hcard_word]
      have hsum_list : (∑ w : Fin 64, (List.finRange 16).countP
          (fun b : Fin 16 => !(R0P.copyActiveRowMasks w).testBit b.val)) =
          ((List.finRange 64).map fun w : Fin 64 => (List.finRange 16).countP
            (fun b : Fin 16 => !(R0P.copyActiveRowMasks w).testBit b.val)).sum := by
        rw [Fin.sum_univ_def]
      rw [hsum_list]
      decide
    rw [Finset.card_erase_of_mem hmem0, h810']
  have hset : (Finset.univ.filter fun r : Fin 1024 => r.val ≠ 0 ∧ ¬ R0P.CopyActiveRow r) =
      R0P.copyInactiveRows.erase 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, R0P.copyInactiveRows]
    exact ⟨fun ⟨hne, hna⟩ => ⟨fun h => hne (congrArg Fin.val h), hna⟩,
           fun ⟨hne, hna⟩ => ⟨fun h => hne (Fin.ext h), hna⟩⟩
  rw [hset, h810]

def emittedPaddingRow (i : Fin 809) : Fin 1024 :=
  emittedPaddingRowsList[i.val]'(by rw [emittedPaddingRowsList_length]; exact i.isLt)

theorem emittedPaddingRow_strictMono :
    StrictMono (fun i : Fin 809 => (emittedPaddingRow i).val) := by
  intro i j hij
  have hpw : emittedPaddingRowsList.Pairwise (fun a b : Fin 1024 => a.val < b.val) :=
    (list_pairwise_finRange 1024).filter _
  exact (List.pairwise_iff_getElem.mp hpw) i.val j.val
    (by rw [emittedPaddingRowsList_length]; exact i.isLt)
    (by rw [emittedPaddingRowsList_length]; exact j.isLt) hij

/-- **Main Padding Order Theorem (809 free H1 padding rows)**:
the emitted padding row order `emittedPaddingRow` equals the model's `layout.paddingOrder`. -/
theorem emittedPaddingRow_eq_modelPaddingOrder {F E Ch : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv) :
    ∀ i : Fin 809, emittedPaddingRow i = layout.phys.symm (layout.paddingOrder i).val := by
  have hkey : (fun i : Fin 809 => (emittedPaddingRow i).val) =
      (fun i : Fin 809 => (layout.phys.symm (layout.paddingOrder i).val).val) := by
    apply strictMono_eq_of_range_eq emittedPaddingRow_strictMono
    · intro i j hij; exact layout.paddingIncreasing i j hij
    · intro x
      constructor
      · rintro ⟨i, hi⟩
        set r := emittedPaddingRow i
        have hmem : r ∈ emittedPaddingRowsList := List.getElem_mem _
        unfold emittedPaddingRowsList at hmem
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true'] at hmem
        have hact := copyActiveMask_eq_decide_not_allInactive g hg r
        rw [hmem.2] at hact
        have hinact : TracePhysP.physEquiv r ∈ allInactive modelPivot g := by
          by_contra hnot
          have : decide (TracePhysP.physEquiv r ∉ allInactive modelPivot g) = true :=
            decide_eq_true hnot
          rw [this] at hact; cases hact
        have hne_piv : TracePhysP.physEquiv r ≠ modelPivot := by
          intro h
          have : r = 0 := TracePhysP.physEquiv.injective h
          exact hmem.1 (congrArg Fin.val this)
        have hpad : TracePhysP.physEquiv r ∈ PaddingRows18 modelPivot g :=
          Finset.mem_erase.mpr ⟨hne_piv, hinact⟩
        refine ⟨layout.paddingOrder.symm ⟨TracePhysP.physEquiv r, hpad⟩, ?_⟩
        rw [Equiv.apply_symm_apply, hphys, Equiv.symm_apply_apply]
        exact hi
      · rintro ⟨j, hj⟩
        set r := layout.phys.symm (layout.paddingOrder j).val
        have hr_eq : (layout.paddingOrder j).val = TracePhysP.physEquiv r := by
          have h1 : layout.phys r = (layout.paddingOrder j).val := layout.phys.apply_symm_apply _
          rw [hphys] at h1; exact h1.symm
        have hpad : TracePhysP.physEquiv r ∈ PaddingRows18 modelPivot g := by
          rw [← hr_eq]; exact (layout.paddingOrder j).property
        have hne_piv : TracePhysP.physEquiv r ≠ modelPivot := (Finset.mem_erase.mp hpad).1
        have hinact : TracePhysP.physEquiv r ∈ allInactive modelPivot g :=
          (Finset.mem_erase.mp hpad).2
        have hrne0 : r.val ≠ 0 := by
          intro h0; exact hne_piv (congrArg TracePhysP.physEquiv (Fin.ext h0))
        have hmask0 : Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r.val / 16]!).val (r.val % 16) = false := by
          rw [copyActiveMask_eq_decide_not_allInactive g hg r]
          exact decide_eq_false (not_not.mpr hinact)
        have hmem : r ∈ emittedPaddingRowsList := by
          unfold emittedPaddingRowsList
          refine List.mem_filter.mpr ⟨List.mem_finRange r, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          exact ⟨hrne0, hmask0⟩
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
        refine ⟨⟨k, by rw [← emittedPaddingRowsList_length]; exact hk⟩, ?_⟩
        change (emittedPaddingRowsList[k]'hk).val = x
        rw [hkeq]; exact hj
  intro i
  exact Fin.ext (congrFun hkey i)

/-! ## 6. Dependent trace row equality (`emittedDepRow = TraceModelP.depR`) -/

/-- Exact dependent trace row for lane `l : Fin 16`: the largest inactive eligible row in lane `l`. -/
def emittedDepCandidates (l : Fin 16) : Finset (Fin 1024) :=
  Finset.univ.filter fun r =>
    forestCellFreeNat r.val l.val = true ∧
    Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r.val / 16]!).val (r.val % 16) = false

theorem emittedDepCandidates_eq_model {F E Ch : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot) (l : Fin 16) :
    emittedDepCandidates l = TraceModelP.depCandidates modelPivot g l := by
  ext r
  simp only [emittedDepCandidates, TraceModelP.depCandidates, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [forestCellFreeNat_iff_eligible r.val l.val r.isLt l.isLt,
      copyActiveMask_eq_decide_not_allInactive g hg r]
  change (TraceLinkP.eligible r.val l.val ∧
    decide (TraceModelP.physicalRow r ∉ allInactive modelPivot g) = false) ↔ _
  rw [decide_eq_false_iff_not, not_not]

theorem emittedDepCandidates_nonempty (l : Fin 16) : (emittedDepCandidates l).Nonempty := by
  refine ⟨⟨13, by decide⟩, ?_⟩
  simp only [emittedDepCandidates, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by unfold forestCellFreeNat; simp, ?_⟩
  have h13 := copy_active_row_masks_eq_model ⟨0, by decide⟩
  dsimp only at h13
  change Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[0]!).val 13 = false
  rw [h13, copyActiveRowMasks_zero_val]
  decide

/-- Emitted dependent row for trace column `l < 16`. -/
def emittedDepRow (l : Fin 16) : Fin 1024 :=
  (emittedDepCandidates l).max' (emittedDepCandidates_nonempty l)

theorem emittedDepRow_eq_modelDepR {F E Ch : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot) (l : Fin 16) :
    TraceModelP.physicalRow (emittedDepRow l) = TraceModelP.depR modelPivot g l := by
  unfold emittedDepRow TraceModelP.depR
  have heq := emittedDepCandidates_eq_model g hg l
  have hne : (TraceModelP.depCandidates modelPivot g l).Nonempty := by
    rw [← heq]; exact emittedDepCandidates_nonempty l
  simp only [hne, ↓reduceDIte]
  have hmax : ∀ (s t : Finset (Fin 1024)) (hs : s.Nonempty) (ht : t.Nonempty),
      s = t → s.max' hs = t.max' ht := by
    rintro s _ hs ht rfl; rfl
  exact congrArg TraceModelP.physicalRow (hmax _ _ (emittedDepCandidates_nonempty l) hne heq)

/-! ## 7. Row index of `TraceModelP.physicalRow j` equals `j.val` -/

theorem rowIndex39_physicalRow (j : Fin 1024) :
    (∑ i : Fin 10, if TraceModelP.physicalRow j i then 2 ^ (9 - i.val) else 0) = j.val := by
  unfold TraceModelP.physicalRow
  have hlt : j.val < 1024 := j.isLt
  have hsum : ∀ (k : Nat) (x : Nat), x < 2 ^ k →
      (∑ i : Fin k, if x.testBit (k - 1 - i.val) then 2 ^ (k - 1 - i.val) else 0) = x := by
    intro k
    induction k with
    | zero => intro x hx; simp; omega
    | succ m ih =>
      intro x hx
      rw [Fin.sum_univ_castSucc]
      have hlast : (m + 1 - 1 - (Fin.last m).val) = 0 := by simp
      simp only [Fin.val_castSucc, hlast, Nat.pow_zero]
      have hshift : ∀ i : Fin m,
          (if x.testBit (m - i.val) then 2 ^ (m - i.val) else 0) =
          2 * (if (x / 2).testBit (m - 1 - i.val) then 2 ^ (m - 1 - i.val) else 0) := by
        intro i
        have hi : m - i.val = (m - 1 - i.val) + 1 := by omega
        rw [hi, Nat.testBit_succ, Nat.pow_succ]
        split_ifs <;> ring
      have hbody : (∑ i : Fin m, if x.testBit (m + 1 - 1 - i.val) then 2 ^ (m + 1 - 1 - i.val) else 0) =
          2 * (∑ i : Fin m, if (x / 2).testBit (m - 1 - i.val) then 2 ^ (m - 1 - i.val) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simpa [Nat.add_sub_cancel] using hshift i
      rw [hbody, ih (x / 2) (by rw [Nat.pow_succ] at hx; omega)]
      by_cases hmod : x % 2 = 1
      · have htb : x.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
        rw [htb]; simp; omega
      · have htb : x.testBit 0 = false := by simp [Nat.testBit_zero, hmod]
        rw [htb]; simp; omega
  exact hsum 10 j.val hlt

end PTOP.R2L.Glue
end
