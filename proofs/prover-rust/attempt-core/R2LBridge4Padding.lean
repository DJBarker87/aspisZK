import R2LBridgeRow0
import SearchRankIsLinearRank
import ClientQM31InverseRefine

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable

/-! ### Reusable abstract echelon-basis linear algebra -/

/-- Upper-triangular unit-diagonal echelon basis predicate on `n` rows. -/
def EchelonRows {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool) : Prop :=
  ∀ p : Fin n, used p = true →
    rows p p = 1 ∧ ∀ k : Fin n, k.val < p.val → rows p k = 0

/-- Submodule spanned by the active echelon rows. -/
def echelonSpan {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool) : Submodule K (Fin n → K) :=
  Submodule.span K {w | ∃ p : Fin n, used p = true ∧ w = rows p}

theorem echelon_mem_span_iff_finsupp {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool) (w : Fin n → K) :
    w ∈ echelonSpan rows used ↔
      ∃ coeff : Fin n → K,
        (∀ p : Fin n, used p = false → coeff p = 0) ∧
        w = ∑ p : Fin n, coeff p • rows p := by
  constructor
  · intro hw
    rw [echelonSpan] at hw
    refine Submodule.span_induction (p := fun w _ =>
      ∃ coeff : Fin n → K,
        (∀ p : Fin n, used p = false → coeff p = 0) ∧
        w = ∑ p : Fin n, coeff p • rows p) ?_ ?_ ?_ ?_ hw
    · rintro x ⟨p, hp, rfl⟩
      refine ⟨fun q => if q = p then 1 else 0, ?_, ?_⟩
      · intro q hq
        have hqp : q ≠ p := by
          intro h; subst h; rw [hp] at hq; exact Bool.false_ne_true hq.symm
        simp [hqp]
      · simp
    · refine ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
    · rintro x y _ _ ⟨c1, hc1, rfl⟩ ⟨c2, hc2, rfl⟩
      refine ⟨fun q => c1 q + c2 q, ?_, ?_⟩
      · intro q hq; simp [hc1 q hq, hc2 q hq]
      · simp [add_smul, Finset.sum_add_distrib]
    · rintro a x _ ⟨c, hc, rfl⟩
      refine ⟨fun q => a * c q, ?_, ?_⟩
      · intro q hq; simp [hc q hq]
      · simp [Finset.smul_sum, mul_smul]
  · rintro ⟨coeff, hsupp, rfl⟩
    refine Submodule.sum_mem _ (fun p _ => ?_)
    by_cases hp : used p = true
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    · have hpf : used p = false := Bool.eq_false_iff.mpr hp
      rw [hsupp p hpf, zero_smul]
      exact Submodule.zero_mem _

theorem echelon_coeff_zero_lt {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool)
    (hech : EchelonRows rows used) (coeff : Fin n → K)
    (hsupp : ∀ p : Fin n, used p = false → coeff p = 0)
    (m : ℕ) (hzero : ∀ k : Fin n, k.val < m → (∑ p : Fin n, coeff p • rows p) k = 0) :
    ∀ q : Fin n, q.val < m → coeff q = 0 := by
  intro q hq
  induction m generalizing q with
  | zero => omega
  | succ m ih =>
    by_cases hqm : q.val < m
    · exact ih (fun k hk => hzero k (by omega)) q hqm
    · have hqeq : q.val = m := by omega
      by_cases hused : used q = true
      · have hprev : ∀ p : Fin n, p.val < q.val → coeff p = 0 :=
          fun p hp => ih (fun k hk => hzero k (by omega)) p (by omega)
        have hsum : (∑ p : Fin n, coeff p • rows p) q = 0 := hzero q hq
        rw [Finset.sum_apply] at hsum
        have hsingle : (∑ p : Fin n, (coeff p • rows p) q) = coeff q * rows q q := by
          rw [Finset.sum_eq_single q]
          · simp
          · intro p _ hpq
            by_cases hlt : p.val < q.val
            · simp [hprev p hlt]
            · have hgt : q.val < p.val := by omega
              by_cases hpused : used p = true
              · simp [(hech p hpused).2 q hgt]
              · have hpf : used p = false := Bool.eq_false_iff.mpr hpused
                simp [hsupp p hpf]
          · intro hmem; exact absurd (Finset.mem_univ q) hmem
        rw [hsingle, (hech q hused).1, mul_one] at hsum
        exact hsum
      · exact hsupp q (Bool.eq_false_iff.mpr hused)

theorem echelon_mem_span_zero_prefix {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool)
    (hech : EchelonRows rows used) {w : Fin n → K} (hw : w ∈ echelonSpan rows used)
    (p : Fin n) (hpre : ∀ k : Fin n, k.val < p.val → w k = 0)
    (hunused : used p = false) : w p = 0 := by
  obtain ⟨coeff, hsupp, rfl⟩ := (echelon_mem_span_iff_finsupp rows used w).mp hw
  have hlt := echelon_coeff_zero_lt rows used hech coeff hsupp p.val hpre
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  by_cases hqlt : q.val < p.val
  · simp [hlt q hqlt]
  · by_cases hqp : q = p
    · subst hqp; simp [hsupp q hunused]
    · have hgt : p.val < q.val := by omega
      by_cases hqused : used q = true
      · simp [(hech q hqused).2 p hgt]
      · simp [hsupp q (Bool.eq_false_iff.mpr hqused)]

theorem echelon_not_mem_span_of_pivot {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool)
    (hech : EchelonRows rows used) {w : Fin n → K}
    (p : Fin n) (hpre : ∀ k : Fin n, k.val < p.val → w k = 0)
    (hne : w p ≠ 0) (hunused : used p = false) :
    w ∉ echelonSpan rows used :=
  fun hw => hne (echelon_mem_span_zero_prefix rows used hech hw p hpre hunused)

theorem echelon_used_zero_iff {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (rows : Fin n → Fin n → K) (used : Fin n → Bool)
    (hech : EchelonRows rows used) :
    used ⟨0, hn⟩ = true ↔ ∃ w ∈ echelonSpan rows used, w ⟨0, hn⟩ ≠ 0 := by
  constructor
  · intro h0
    refine ⟨rows ⟨0, hn⟩, Submodule.subset_span ⟨⟨0, hn⟩, h0, rfl⟩, ?_⟩
    rw [(hech ⟨0, hn⟩ h0).1]
    exact one_ne_zero
  · rintro ⟨w, hw, hne⟩
    by_contra h0
    have h0f : used ⟨0, hn⟩ = false := Bool.eq_false_iff.mpr h0
    exact hne (echelon_mem_span_zero_prefix rows used hech hw ⟨0, hn⟩
      (fun k hk => by simp at hk) h0f)

theorem echelon_linearIndependent {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool)
    (hech : EchelonRows rows used) :
    LinearIndependent K (fun p : {p : Fin n // used p = true} => rows p.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  let coeff : Fin n → K := fun q => if h : used q = true then g ⟨q, h⟩ else 0
  have hsupp : ∀ q : Fin n, used q = false → coeff q = 0 := by
    intro q hq
    simp [coeff, hq]
  have hsum : ∑ q : Fin n, coeff q • rows q = 0 := by
    rw [← hg]
    calc
      ∑ q : Fin n, coeff q • rows q
          = ∑ q ∈ Finset.univ.filter (fun q : Fin n => used q = true), coeff q • rows q := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun q _ hq => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            simp [coeff, hq]
      _ = ∑ q : {q : Fin n // used q = true}, g q • rows q.1 := by
            refine Finset.sum_bij (fun q hq => ⟨q, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact congrArg Subtype.val h
            · intro b _; exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
            · intro q hq
              have hqt : used q = true := (Finset.mem_filter.mp hq).2
              simp [coeff, hqt]
  have hz := echelon_coeff_zero_lt rows used hech coeff hsupp n
    (fun k _ => by rw [hsum]; rfl) p.1 p.1.isLt
  simpa [coeff, p.2] using hz

theorem echelon_finrank {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool)
    (hech : EchelonRows rows used) :
    Module.finrank K (echelonSpan rows used) =
      (Finset.univ.filter (fun p : Fin n => used p = true)).card := by
  have hrange : Set.range (fun p : {p : Fin n // used p = true} => rows p.1) =
      {w | ∃ p : Fin n, used p = true ∧ w = rows p} := by
    ext w
    simp only [Set.mem_range, Set.mem_setOf_eq, Subtype.exists]
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩⟩
  rw [echelonSpan, ← hrange, finrank_span_eq_card (echelon_linearIndependent rows used hech)]
  rw [Fintype.card_subtype]

theorem echelon_insert_step {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool)
    (hech : EchelonRows rows used)
    (v_orig v_red : Fin n → K)
    (hdiff : v_red - v_orig ∈ echelonSpan rows used)
    (p : Fin n) (hunused : used p = false)
    (hpre : ∀ k : Fin n, k.val < p.val → v_red k = 0)
    (hne : v_red p ≠ 0) :
    let newRow : Fin n → K := fun k => if p.val ≤ k.val then (v_red p)⁻¹ * v_red k else v_red k
    let rows' := Function.update rows p newRow
    let used' := Function.update used p true
    EchelonRows rows' used' ∧
    echelonSpan rows' used' = echelonSpan rows used ⊔ Submodule.span K {v_orig} := by
  intro newRow rows' used'
  have hnew_eq : newRow = (v_red p)⁻¹ • v_red := by
    ext k
    simp only [newRow, Pi.smul_apply, smul_eq_mul]
    split
    · rfl
    · next h =>
      have hlt : k.val < p.val := by omega
      rw [hpre k hlt, mul_zero]
  have hech' : EchelonRows rows' used' := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      simp only [rows', Function.update_self, hnew_eq, Pi.smul_apply, smul_eq_mul]
      exact ⟨inv_mul_cancel₀ hne, fun k hk => by rw [hpre k hk, mul_zero]⟩
    · simp only [used', Function.update_of_ne hqp] at hq
      simp only [rows', Function.update_of_ne hqp]
      exact hech q hq
  refine ⟨hech', ?_⟩
  apply le_antisymm
  · rw [echelonSpan, Submodule.span_le]
    rintro w ⟨q, hq, rfl⟩
    by_cases hqp : q = p
    · subst hqp
      simp only [rows', Function.update_self, hnew_eq]
      have hvred : v_red ∈ echelonSpan rows used ⊔ Submodule.span K {v_orig} := by
        have h1 : v_red - v_orig ∈ echelonSpan rows used ⊔ Submodule.span K {v_orig} :=
          Submodule.mem_sup_left hdiff
        have h2 : v_orig ∈ echelonSpan rows used ⊔ Submodule.span K {v_orig} :=
          Submodule.mem_sup_right (Submodule.subset_span rfl)
        simpa using Submodule.add_mem _ h1 h2
      exact Submodule.smul_mem _ _ hvred
    · simp only [used', Function.update_of_ne hqp] at hq
      simp only [rows', Function.update_of_ne hqp]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨q, hq, rfl⟩)
  · refine sup_le ?_ ?_
    · rw [echelonSpan, Submodule.span_le]
      rintro w ⟨q, hq, rfl⟩
      have hqp : q ≠ p := by
        intro h; subst h; rw [hq] at hunused; cases hunused
      refine Submodule.subset_span ⟨q, ?_, ?_⟩
      · simp [used', hqp, hq]
      · simp [rows', hqp]
    · rw [Submodule.span_le]
      rintro w rfl
      have hsub : echelonSpan rows used ≤ echelonSpan rows' used' := by
        rw [echelonSpan, Submodule.span_le]
        rintro x ⟨q, hq, rfl⟩
        have hqp : q ≠ p := by
          intro h; subst h; rw [hq] at hunused; cases hunused
        exact Submodule.subset_span ⟨q, by simp [used', hqp, hq], by simp [rows', hqp]⟩
      have hnew_mem : newRow ∈ echelonSpan rows' used' :=
        Submodule.subset_span ⟨p, by simp [used'], by simp [rows']⟩
      have hvred_mem : v_red ∈ echelonSpan rows' used' := by
        have h := Submodule.smul_mem _ (v_red p) hnew_mem
        rw [hnew_eq, smul_smul, mul_inv_cancel₀ hne, one_smul] at h
        exact h
      have hdiff' : v_red - w ∈ echelonSpan rows' used' := hsub hdiff
      have hsub_mem := Submodule.sub_mem _ hvred_mem hdiff'
      simpa using hsub_mem

theorem linearIndependent_iff_not_mem_prev_span {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {m : ℕ} (f : Fin m → V) :
    LinearIndependent K f ↔
      ∀ j : Fin m, f j ∉ Submodule.span K {v | ∃ i : Fin m, i.val < j.val ∧ v = f i} := by
  constructor
  · intro hli j hmem
    have hsub : {v | ∃ i : Fin m, i.val < j.val ∧ v = f i} ⊆ f '' (Set.univ \ {j}) := by
      rintro v ⟨i, hij, rfl⟩
      exact ⟨i, ⟨Set.mem_univ _, fun h => by simp only [Set.mem_singleton_iff] at h; subst h; exact Nat.lt_irrefl _ hij⟩, rfl⟩
    have hmem' := Submodule.span_mono hsub hmem
    exact (linearIndependent_iff_notMem_span.mp hli j) hmem'
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hex : ∃ j : Fin m, g j ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne hall
    -- take the largest index j with g j ≠ 0
    let S : Finset (Fin m) := Finset.univ.filter (fun j => g j ≠ 0)
    have hS : S.Nonempty := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let jMax := S.max' hS
    have hjMax_mem : jMax ∈ S := Finset.max'_mem S hS
    have hjMax_ne : g jMax ≠ 0 := (Finset.mem_filter.mp hjMax_mem).2
    have hgt_zero : ∀ i : Fin m, jMax.val < i.val → g i = 0 := by
      intro i hi
      by_contra hgi
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
      have hle : i ≤ jMax := Finset.le_max' S i hiS
      exact Nat.not_lt_of_ge hle hi
    have hsum_split : g jMax • f jMax + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < jMax.val),
        g i • f i = 0 := by
      rw [← hg]
      have h1 : ∑ i : Fin m, g i • f i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ jMax.val), g i • f i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hgt_zero i (by omega), zero_smul]
      rw [h1]
      have h2 : Finset.univ.filter (fun i : Fin m => i.val ≤ jMax.val) =
          insert jMax (Finset.univ.filter (fun i : Fin m => i.val < jMax.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          by_cases heq : i = jMax
          · exact Or.inl heq
          · exact Or.inr (Nat.lt_of_le_of_ne hle (fun h => heq (Fin.ext h)))
        · rintro (rfl | hlt)
          · exact le_rfl
          · exact le_of_lt hlt
      rw [h2, Finset.sum_insert]
      simp
    have hfj : f jMax = -(g jMax)⁻¹ •
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < jMax.val), g i • f i := by
      have h1 : g jMax • f jMax =
          -(∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < jMax.val), g i • f i) :=
        eq_neg_of_add_eq_zero_left hsum_split
      have h2 := congrArg (fun v => (g jMax)⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hjMax_ne, neg_smul] using h2
    have hmem : f jMax ∈ Submodule.span K {v | ∃ i : Fin m, i.val < jMax.val ∧ v = f i} := by
      rw [hfj]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i hi => ?_))
      have hilt : i.val < jMax.val := (Finset.mem_filter.mp hi).2
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hilt, rfl⟩)
    exact hnot jMax hmem

theorem matrix_rank_eq_cols_iff_not_mem_prev_span {K : Type*} [Field K] {rows m : ℕ}
    (cols : Fin m → Fin rows → K) :
    (Matrix.of fun (r : Fin rows) (j : Fin m) => cols j r).rank = m ↔
      ∀ j : Fin m, cols j ∉ Submodule.span K {v | ∃ i : Fin m, i.val < j.val ∧ v = cols i} := by
  rw [← linearIndependent_iff_not_mem_prev_span cols]
  rw [Matrix.rank_eq_finrank_span_cols]
  have hcols : (Matrix.of fun (r : Fin rows) (j : Fin m) => cols j r).col = cols := rfl
  rw [hcols]
  constructor
  · intro hrank
    have hcard : Fintype.card (Fin m) = Module.finrank K (Submodule.span K (Set.range cols)) := by
      rw [Fintype.card_fin, hrank]
    exact linearIndependent_iff_card_eq_finrank_span.mpr hcard
  · intro hli
    rw [finrank_span_eq_card hli, Fintype.card_fin]

/-! ### QM31, Aeneas Array, and input-binding helpers -/

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited PaddingVec := ⟨Aeneas.Std.Array.repeat 94#usize aspis_core.field.QM31.ZERO⟩

/-- Typed abstraction of `QM31` into `FieldInstance54.QM31` (definitionally `absQM31`). -/
def absQ (x : aspis_core.field.QM31) : FieldInstance54.QM31 := absQM31 x

theorem aeneas_array_set_self {α : Type*} [Inhabited α] {n : Usize}
    (a : Aeneas.Std.Array α n) (i : Usize) (x : α) (hi : i.val < n.val) :
    (a.set i x)[i.val]! = x := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  rw [Aeneas.Std.Array.getElem!_Nat_eq, Aeneas.Std.Array.set_val_eq,
      List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]
  rfl

theorem aeneas_array_set_ne {α : Type*} [Inhabited α] {n : Usize}
    (a : Aeneas.Std.Array α n) (i : Usize) (x : α) (k : Nat) (hne : k ≠ i.val) (hk : k < n.val) :
    (a.set i x)[k]! = a[k]! := by
  rw [Aeneas.Std.Array.getElem!_Nat_eq, Aeneas.Std.Array.getElem!_Nat_eq, Aeneas.Std.Array.set_val_eq]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

theorem aeneas_array_repeat_get {α : Type*} [Inhabited α] {n : Usize}
    (x : α) (k : Nat) (hk : k < n.val) :
    (Aeneas.Std.Array.repeat n x)[k]! = x := by
  rw [Aeneas.Std.Array.getElem!_Nat_eq, Aeneas.Std.Array.repeat_val]
  simp [List.getElem!_eq_getElem?_getD, hk]

/-- Canonicality of every M31 entry in a `RawTrace`. -/
def RawTraceCanon (raw : RawTrace) : Prop :=
  ∀ (r : Fin 1024) (k : Fin 112), CanonM31 (raw[r.val]!)[k.val]!

/-- Entrywise agreement of a `RawTrace` with `PTOP.GuardModel.raw c`. -/
def RawTraceMatches {Ch : Type} (c : PTOP.GuardModel.Public Ch) (raw : RawTrace) : Prop :=
  ∀ (r : Fin 1024) (k : Fin 112),
    absM31 (raw[r.val]!)[k.val]! = PTOP.GuardModel.raw c r k

/-- Agreement of `prover.guard4.inactive active` with `PTOP.GuardModel.inactive c`. -/
def ActiveMasksMatch {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (active : Aeneas.Std.Array U16 64#usize) : Prop :=
  ∀ (r : Usize) (hr : r.val < 1024),
    prover.guard4.inactive active r = ok (decide (PTOP.GuardModel.inactive c ⟨r.val, hr⟩))

theorem absQM31_eq_zero_iff (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    absQ x = 0 ↔ x = aspis_core.field.QM31.ZERO := by
  constructor
  · intro h
    have h00 : absM31 x.c0.a = 0 := by
      have := congrArg (fun z : FieldInstance54.QM31 => z.re.re) h; simpa [absQ, absQM31, absCM31] using this
    have h01 : absM31 x.c0.b = 0 := by
      have := congrArg (fun z : FieldInstance54.QM31 => z.re.im) h; simpa [absQ, absQM31, absCM31] using this
    have h10 : absM31 x.c1.a = 0 := by
      have := congrArg (fun z : FieldInstance54.QM31 => z.im.re) h; simpa [absQ, absQM31, absCM31] using this
    have h11 : absM31 x.c1.b = 0 := by
      have := congrArg (fun z : FieldInstance54.QM31 => z.im.im) h; simpa [absQ, absQM31, absCM31] using this
    have e00 : x.c0.a = aspis_core.field.M31.ZERO :=
      absM31_injective_on _ _ hx.1.1 m31_zero_canon (h00.trans absM31_zero.symm)
    have e01 : x.c0.b = aspis_core.field.M31.ZERO :=
      absM31_injective_on _ _ hx.1.2 m31_zero_canon (h01.trans absM31_zero.symm)
    have e10 : x.c1.a = aspis_core.field.M31.ZERO :=
      absM31_injective_on _ _ hx.2.1 m31_zero_canon (h10.trans absM31_zero.symm)
    have e11 : x.c1.b = aspis_core.field.M31.ZERO :=
      absM31_injective_on _ _ hx.2.2 m31_zero_canon (h11.trans absM31_zero.symm)
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only at e00 e01 e10 e11
    subst e00; subst e01; subst e10; subst e11
    unfold aspis_core.field.QM31.ZERO aspis_core.field.M31.ZERO
    rfl
  · intro h; rw [h]; exact absQM31_zero

theorem qm31_eq_refines (x y : aspis_core.field.QM31) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq x y = ok (decide (x = y)) := by
  rcases x with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
  rcases y with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
  simp only [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_ok]
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
    by_cases hc : c1 = c2 <;> by_cases hd : d1 = d2 <;>
    simp [ha, hb, hc, hd]

theorem qm31_ne_zero_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 x aspis_core.field.QM31.ZERO =
      ok (decide (absQ x ≠ 0)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31, qm31_eq_refines, bind_ok]
  by_cases h : absQ x = 0
  · have hx0 := (absQM31_eq_zero_iff x hx).mp h
    simp [h, hx0, show absQ aspis_core.field.QM31.ZERO = 0 from absQM31_zero]
  · have hxn : x ≠ aspis_core.field.QM31.ZERO := fun hx0 => h ((absQM31_eq_zero_iff x hx).mpr hx0)
    simp [h, hxn]

theorem qm31_inv_refines (x : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hn : absQ x ≠ 0) :
    ∃ z, aspis_core.field.QM31.inv x = ok z ∧
      CanonQM31 z ∧ absQ z = (absQ x)⁻¹ := by
  obtain ⟨z, hz, cz, ez⟩ := qm31_try_inv_refines x hx hn
  refine ⟨z, ?_, cz, ez⟩
  simp [aspis_core.field.QM31.inv, hz, core.option.Option.expect]

theorem qm31_from_m31_refines (m : aspis_core.field.M31) (hm : CanonM31 m) :
    ∃ q, aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 m = ok q ∧
      CanonQM31 q ∧ absQ q = algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 m) := by
  have hm_lt : m.val < aspis_core.field.P.val := by
    rw [emitted_P_val]; exact hm
  have hP_pos : 0 < aspis_core.field.P.val := by
    rw [emitted_P_val]; decide
  have hrem : (m % aspis_core.field.P) = ok m := by
    change UScalar.rem m aspis_core.field.P = ok m
    unfold UScalar.rem
    have hne : (aspis_core.field.P.val != 0) = true := by simp
    simp only [hne, ite_true]
    congr 1
    apply UScalar.eq_of_val_eq
    change m.val % aspis_core.field.P.val = m.val
    exact Nat.mod_eq_of_lt hm_lt
  refine ⟨{ c0 := { a := m, b := aspis_core.field.M31.ZERO },
            c1 := aspis_core.field.CM31.ZERO }, ?_, ?_, ?_⟩
  · simp [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.CM31.from_m31, aspis_core.field.QM31.from_cm31, hrem]
  · exact ⟨⟨hm, m31_zero_canon⟩, cm31_zero_canon⟩
  · have halg : algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 m) =
        ⟨⟨absM31 m, 0⟩, ⟨0, 0⟩⟩ := by
      rw [IsScalarTower.algebraMap_apply FieldInstance54.M31 FieldInstance54.CM31 FieldInstance54.QM31]
      rfl
    rw [halg]
    apply QuadraticAlgebra.ext
    · apply QuadraticAlgebra.ext
      · rfl
      · exact absM31_zero
    · exact absCM31_zero

theorem guard4_padding_table_eq :
    ∀ j : Fin 94,
      (prover.guard4.PADDING[j.val]!).val = (PTOP.GuardModel.paddingRows j).val ∧
      0 < (PTOP.GuardModel.paddingRows j).val := by
  intro j
  fin_cases j <;> simp [prover.guard4.PADDING, PTOP.GuardModel.paddingRows, PTOP.GuardModel.Tables.padding]

/-! ### `own_column` and `own_k` correspondence -/

theorem own_column_loop_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw : RawTrace)
    (hcanon : RawTraceCanon raw) (hmatch : RawTraceMatches c raw)
    (r : Fin 1024) (fuel : Nat) (v : RawRow) (j : Usize)
    (hfuel : j.val + fuel = 112)
    (hlow : ∀ k : Fin 112, k.val < j.val →
      CanonM31 v[k.val]! ∧
      absM31 v[k.val]! = PTOP.GuardModel.raw c r k - PTOP.GuardModel.raw c 0 k)
    (hhigh : ∀ k : Fin 112, j.val ≤ k.val → v[k.val]! = (raw[r.val]!)[k.val]!) :
    ∃ v1, indexedModel 112 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownColumnAction raw) fuel v j = ok v1 ∧
      (∀ k : Fin 112, CanonM31 v1[k.val]!) ∧
      (∀ k : Fin 112, absM31 v1[k.val]! = PTOP.GuardModel.raw c r k - PTOP.GuardModel.raw c 0 k) := by
  induction fuel generalizing v j with
  | zero =>
    refine ⟨v, rfl, fun k => (hlow k (by omega)).1, fun k => (hlow k (by omega)).2⟩
  | succ fuel ih =>
    have hj : j.val < 112 := by omega
    have hvk : v[j.val]! = (raw[r.val]!)[j.val]! := hhigh ⟨j.val, hj⟩ le_rfl
    have hc1 : CanonM31 v[j.val]! := by rw [hvk]; exact hcanon r ⟨j.val, hj⟩
    have hc0 : CanonM31 (raw[0]!)[j.val]! := hcanon 0 ⟨j.val, hj⟩
    obtain ⟨m2, hm2, cm2, em2⟩ := m31_sub_refines v[j.val]! (raw[0]!)[j.val]! hc1 hc0
    have hact : ownColumnAction raw v j = ok (v.set j m2) := by
      simp only [ownColumnAction, hm2, bind_ok]
    have hstep : indexedModel 112 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownColumnAction raw) (fuel + 1) v j =
        indexedModel 112 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (ownColumnAction raw) fuel (v.set j m2) (Usize.wrapping_add j 1#usize) := by
      dsimp only [indexedModel]
      rw [if_pos hj, hact, bind_ok]
    rw [hstep]
    have hnext : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      indexed_usize_progress platform 112 (by decide) j hj
    apply ih (v.set j m2) (Usize.wrapping_add j 1#usize) (by omega)
    · intro k hk
      by_cases hkj : k.val = j.val
      · have hset : (v.set j m2)[k.val]! = m2 := by
          rw [hkj]; exact aeneas_array_set_self v j m2 (by simpa using hj)
        rw [hset]
        refine ⟨cm2, ?_⟩
        rw [em2, hvk]
        have hkeq : k = ⟨j.val, hj⟩ := Fin.ext hkj
        rw [hkeq]
        have hm1 := hmatch r ⟨j.val, hj⟩
        have hm0 := hmatch 0 ⟨j.val, hj⟩
        exact congrArg₂ (· - ·) hm1 hm0
      · have hlt : k.val < j.val := by omega
        have hset : (v.set j m2)[k.val]! = v[k.val]! :=
          aeneas_array_set_ne v j m2 k.val (by omega) (by simpa using k.isLt)
        rw [hset]
        exact hlow k hlt
    · intro k hk
      have hne : k.val ≠ j.val := by omega
      have hset : (v.set j m2)[k.val]! = v[k.val]! :=
        aeneas_array_set_ne v j m2 k.val hne (by simpa using k.isLt)
      rw [hset]
      exact hhigh k (by omega)

theorem own_column_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw : RawTrace) (active : Array U16 64#usize)
    (hcanon : RawTraceCanon raw) (hmatch : RawTraceMatches c raw)
    (hact : ActiveMasksMatch c active)
    (r : Usize) (hr : r.val < 1024) :
    ∃ v, prover.guard4.own_column raw active r = ok v ∧
      (∀ k : Fin 112, CanonM31 v[k.val]!) ∧
      (∀ k : Fin 112, absM31 v[k.val]! = PTOP.GuardModel.balancedRaw c 0 ⟨r.val, hr⟩ k) := by
  rw [guard4_own_column_spec platform raw active r]
  rw [I2.idx_ok29 raw r (by change r.val < 1024; exact hr), bind_ok]
  rw [hact r hr, bind_ok]
  by_cases hin : PTOP.GuardModel.inactive c ⟨r.val, hr⟩
  · simp only [hin, decide_true, ite_true]
    obtain ⟨v1, hv1, hc1, he1⟩ := own_column_loop_abs platform c raw hcanon hmatch ⟨r.val, hr⟩
      112 raw[r.val]! 0#usize rfl (fun k hk => by simp at hk) (fun _ _ => rfl)
    refine ⟨v1, hv1, hc1, fun k => ?_⟩
    simpa [PTOP.GuardModel.balancedRaw, hin] using he1 k
  · simp only [hin, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨raw[r.val]!, rfl, fun k => hcanon ⟨r.val, hr⟩ k, fun k => ?_⟩
    simpa [PTOP.GuardModel.balancedRaw, hin] using hmatch ⟨r.val, hr⟩ k

theorem own_k0_abs (platform : I1.PlatformWord64)
    (p : RawRow) (hp_canon : ∀ k : Fin 112, CanonM31 p[k.val]!)
    (fuel : Nat) (v : PaddingVec) (j : Usize) (hfuel : j.val + fuel = 6)
    (hlow : ∀ k : Fin 94, k.val < j.val →
      CanonQM31 v[k.val]! ∧
      absQ v[k.val]! =
        ⟨⟨absM31 p[4 * k.val]!, absM31 p[4 * k.val + 1]!⟩,
         ⟨absM31 p[4 * k.val + 2]!, absM31 p[4 * k.val + 3]!⟩⟩) :
    ∃ v1, ownK0Model p fuel v j = ok (v1, 6#usize) ∧
      ∀ k : Fin 94, k.val < 6 →
        CanonQM31 v1[k.val]! ∧
        absQ v1[k.val]! =
          ⟨⟨absM31 p[4 * k.val]!, absM31 p[4 * k.val + 1]!⟩,
           ⟨absM31 p[4 * k.val + 2]!, absM31 p[4 * k.val + 3]!⟩⟩ := by
  induction fuel generalizing v j with
  | zero =>
    have hj6 : j = 6#usize := UScalar.eq_of_val_eq (by change j.val = 6; omega)
    subst hj6
    exact ⟨v, rfl, hlow⟩
  | succ fuel ih =>
    have hj : j.val < 6 := by omega
    have h4j : (Usize.wrapping_mul 4#usize j).val = 4 * j.val := by
      have h1 : 4 * j.val < 2 ^ System.Platform.numBits := PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
      change ((4#usize).val * j.val) % 2 ^ System.Platform.numBits = 4 * j.val
      exact Nat.mod_eq_of_lt h1
    have h4j1 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) 1#usize).val = 4 * j.val + 1 := by
      rw [indexed_usize_progress platform 112 (by decide) _ (by rw [h4j]; omega), h4j]
    have h4j2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) 2#usize).val = 4 * j.val + 2 := by
      have h1 : 4 * j.val + 2 < 2 ^ System.Platform.numBits := PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
      change ((Usize.wrapping_mul 4#usize j).val + 2) % 2 ^ System.Platform.numBits = 4 * j.val + 2
      rw [h4j]; exact Nat.mod_eq_of_lt h1
    have h4j3 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize j) 3#usize).val = 4 * j.val + 3 := by
      have h1 : 4 * j.val + 3 < 2 ^ System.Platform.numBits := PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
      change ((Usize.wrapping_mul 4#usize j).val + 3) % 2 ^ System.Platform.numBits = 4 * j.val + 3
      rw [h4j]; exact Nat.mod_eq_of_lt h1
    let q : aspis_core.field.QM31 :=
      { c0 := { a := p[4 * j.val]!, b := p[4 * j.val + 1]! },
        c1 := { a := p[4 * j.val + 2]!, b := p[4 * j.val + 3]! } }
    have hact : ownK0Action p v j = ok (v.set j q) := by
      dsimp only [ownK0Action]
      rw [I2.idx_ok29 p _ (by change (Usize.wrapping_mul 4#usize j).val < 112; omega), bind_ok,
        I2.idx_ok29 p _ (by change (Usize.wrapping_add _ 1#usize).val < 112; omega), bind_ok,
        I2.idx_ok29 p _ (by change (Usize.wrapping_add _ 2#usize).val < 112; omega), bind_ok,
        I2.idx_ok29 p _ (by change (Usize.wrapping_add _ 3#usize).val < 112; omega), bind_ok]
      simp only [q, h4j, h4j1, h4j2, h4j3]
    simp only [ownK0Model, hj, ite_true, hact, bind_ok]
    have hnext : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      indexed_usize_progress platform 6 (by decide) j hj
    apply ih (v.set j q) (Usize.wrapping_add j 1#usize) (by omega)
    intro k hk
    by_cases hkj : k.val = j.val
    · have hset : (v.set j q)[k.val]! = q := by
        rw [hkj]; exact aeneas_array_set_self v j q (by change j.val < 94; omega)
      rw [hset, hkj]
      refine ⟨⟨⟨hp_canon ⟨4 * j.val, by omega⟩, hp_canon ⟨4 * j.val + 1, by omega⟩⟩,
               ⟨hp_canon ⟨4 * j.val + 2, by omega⟩, hp_canon ⟨4 * j.val + 3, by omega⟩⟩⟩, rfl⟩
    · have hset : (v.set j q)[k.val]! = v[k.val]! :=
        aeneas_array_set_ne v j q k.val hkj (by simpa using k.isLt)
      rw [hset]
      exact hlow k (by omega)

theorem own_k1_abs (platform : I1.PlatformWord64)
    (p : RawRow) (hp_canon : ∀ k : Fin 112, CanonM31 p[k.val]!)
    (fuel : Nat) (v : PaddingVec) (j : Usize) (hfuel : j.val + fuel = 94) (hj6 : 6 ≤ j.val)
    (hlow0 : ∀ k : Fin 94, k.val < 6 →
      CanonQM31 v[k.val]! ∧
      absQ v[k.val]! =
        ⟨⟨absM31 p[4 * k.val]!, absM31 p[4 * k.val + 1]!⟩,
         ⟨absM31 p[4 * k.val + 2]!, absM31 p[4 * k.val + 3]!⟩⟩)
    (hlow1 : ∀ k : Fin 94, 6 ≤ k.val → k.val < j.val →
      CanonQM31 v[k.val]! ∧
      absQ v[k.val]! = algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 p[k.val + 18]!)) :
    ∃ v1, indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownK1Action p) fuel v j = ok v1 ∧
      (∀ k : Fin 94, CanonQM31 v1[k.val]!) ∧
      (∀ k : Fin 94, absQ v1[k.val]! =
        if k.val < 6 then
          ⟨⟨absM31 p[4 * k.val]!, absM31 p[4 * k.val + 1]!⟩,
           ⟨absM31 p[4 * k.val + 2]!, absM31 p[4 * k.val + 3]!⟩⟩
        else algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 p[k.val + 18]!)) := by
  induction fuel generalizing v j with
  | zero =>
    refine ⟨v, rfl, ?_, ?_⟩
    · intro k
      by_cases hk : k.val < 6
      · exact (hlow0 k hk).1
      · exact (hlow1 k (by omega) (by omega)).1
    · intro k
      by_cases hk : k.val < 6
      · simp only [hk, ite_true]; exact (hlow0 k hk).2
      · simp only [hk, ite_false]; exact (hlow1 k (by omega) (by omega)).2
  | succ fuel ih =>
    have hj : j.val < 94 := by omega
    have hi1 : (Usize.wrapping_sub (Usize.wrapping_add 24#usize j) 6#usize).val = j.val + 18 := by
      have hadd : (Usize.wrapping_add 24#usize j).val = 24 + j.val :=
        PlatformWord.usize_wrapping_add_val 24#usize j (by change 24 + j.val < 2 ^ 32; omega)
      rw [PlatformWord.usize_wrapping_sub_val _ 6#usize (by rw [hadd]; change 6 ≤ 24 + j.val; omega), hadd]
      change 24 + j.val - 6 = j.val + 18
      omega
    obtain ⟨q, hq, cq, eq⟩ := qm31_from_m31_refines p[j.val + 18]! (hp_canon ⟨j.val + 18, by omega⟩)
    have hact : ownK1Action p v j = ok (v.set j q) := by
      dsimp only [ownK1Action]
      rw [I2.idx_ok29 p _ (by change (Usize.wrapping_sub _ 6#usize).val < 112; omega), bind_ok]
      simp only [hi1, hq, bind_ok]
    have hstep : indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownK1Action p) (fuel + 1) v j =
        indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (ownK1Action p) fuel (v.set j q) (Usize.wrapping_add j 1#usize) := by
      rw [indexedModel]; simp only [hj, ite_true, hact, bind_ok]
    rw [hstep]
    have hnext : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      indexed_usize_progress platform 94 (by decide) j hj
    apply ih (v.set j q) (Usize.wrapping_add j 1#usize) (by omega) (by omega)
    · intro k hk
      have hset : (v.set j q)[k.val]! = v[k.val]! :=
        aeneas_array_set_ne v j q k.val (by omega) (by simpa using k.isLt)
      rw [hset]; exact hlow0 k hk
    · intro k hk6 hk
      by_cases hkj : k.val = j.val
      · have hset : (v.set j q)[k.val]! = q := by
          rw [hkj]; exact aeneas_array_set_self v j q (by simpa using hj)
        rw [hset, hkj]; exact ⟨cq, eq⟩
      · have hset : (v.set j q)[k.val]! = v[k.val]! :=
          aeneas_array_set_ne v j q k.val hkj (by simpa using k.isLt)
        rw [hset]; exact hlow1 k hk6 (by omega)

theorem own_k_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw : RawTrace) (active : Aeneas.Std.Array U16 64#usize)
    (hcanon : RawTraceCanon raw) (hmatch : RawTraceMatches c raw)
    (hact : ActiveMasksMatch c active)
    (r : Usize) (hr : r.val < 1024) :
    ∃ v, prover.guard4.own_k raw active r = ok v ∧
      (∀ k : Fin 94, CanonQM31 v[k.val]!) ∧
      (∀ k : Fin 94, absQ v[k.val]! = PTOP.GuardModel.ownK c ⟨r.val, hr⟩ k) := by
  rw [guard4_own_k_spec platform raw active r]
  obtain ⟨p, hp, hpc, hpm⟩ := own_column_abs platform c raw active hcanon hmatch hact r hr
  rw [hp, bind_ok]
  obtain ⟨v1, hv1, hv1_spec⟩ := own_k0_abs platform p hpc 6
    (Aeneas.Std.Array.repeat 94#usize aspis_core.field.QM31.ZERO) 0#usize rfl (fun k hk => by simp at hk)
  dsimp only
  rw [hv1, bind_ok]
  obtain ⟨v2, hv2, hv2c, hv2e⟩ := own_k1_abs platform p hpc 88 v1 6#usize rfl (by decide)
    hv1_spec (fun k hk6 hk => by change k.val < 6 at hk; omega)
  refine ⟨v2, hv2, hv2c, fun k => ?_⟩
  rw [hv2e k]
  unfold PTOP.GuardModel.ownK
  by_cases hk : k.val < 6
  · simp only [hk, ite_true, _root_.dite_true]
    have h0 := hpm ⟨4 * k.val, by omega⟩
    have h1 := hpm ⟨4 * k.val + 1, by omega⟩
    have h2 := hpm ⟨4 * k.val + 2, by omega⟩
    have h3 := hpm ⟨4 * k.val + 3, by omega⟩
    simp only [h0, h1, h2, h3]
  · simp only [hk, ite_false, _root_.dite_false]
    have h0 := hpm ⟨k.val + 18, by omega⟩
    simp only [h0]

/-! ### `padding_scale`, `padding_reduce`, and `paddingRankInnerModel` -/

theorem padding_scale_abs (platform : I1.PlatformWord64)
    (iv : aspis_core.field.QM31) (hiv : CanonQM31 iv)
    (fuel : Nat) (v : PaddingVec) (k : Usize) (hfuel : k.val + fuel = 94)
    (hv : ∀ i : Fin 94, CanonQM31 v[i.val]!) :
    ∃ v1, indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingScaleAction iv) fuel v k = ok v1 ∧
      (∀ i : Fin 94, CanonQM31 v1[i.val]!) ∧
      (∀ i : Fin 94, absQ v1[i.val]! =
        if k.val ≤ i.val then absQ v[i.val]! * absQ iv else absQ v[i.val]!) := by
  induction fuel generalizing v k with
  | zero =>
    refine ⟨v, rfl, hv, fun i => by simp [show ¬k.val ≤ i.val by omega]⟩
  | succ fuel ih =>
    have hk : k.val < 94 := by omega
    obtain ⟨next, hnext, cnext, enext⟩ := qm31_mul_refines v[k.val]! iv (hv ⟨k.val, hk⟩) hiv
    have hact : paddingScaleAction iv v k = ok (v.set k next) := by
      simp only [paddingScaleAction, hnext, bind_ok]
    have hstep : indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingScaleAction iv) (fuel + 1) v k =
        indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (paddingScaleAction iv) fuel (v.set k next) (Usize.wrapping_add k 1#usize) := by
      dsimp only [indexedModel]
      rw [if_pos hk, hact, bind_ok]
    rw [hstep]
    have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      indexed_usize_progress platform 94 (by decide) k hk
    have hv' : ∀ i : Fin 94, CanonQM31 (v.set k next)[i.val]! := by
      intro i
      by_cases hik : i.val = k.val
      · rw [hik, aeneas_array_set_self v k next (by simpa using hk)]; exact cnext
      · rw [aeneas_array_set_ne v k next i.val hik (by simpa using i.isLt)]; exact hv i
    obtain ⟨v1, hv1, hc1, he1⟩ := ih (v.set k next) (Usize.wrapping_add k 1#usize) (by omega) hv'
    refine ⟨v1, hv1, hc1, fun i => ?_⟩
    rw [he1 i]
    by_cases hgt : k.val + 1 ≤ i.val
    · have h1 : (Usize.wrapping_add k 1#usize).val ≤ i.val := by omega
      have h2 : k.val ≤ i.val := by omega
      have hset : (v.set k next)[i.val]! = v[i.val]! :=
        aeneas_array_set_ne v k next i.val (by omega) (by simpa using i.isLt)
      simp only [h1, h2, hset, ite_true]
    · have h1 : ¬(Usize.wrapping_add k 1#usize).val ≤ i.val := by omega
      by_cases hik : i.val = k.val
      · have h2 : k.val ≤ i.val := by omega
        have hset : (v.set k next)[i.val]! = next := by
          rw [hik]; exact aeneas_array_set_self v k next (by simpa using hk)
        rw [if_neg h1, if_pos h2, hset, hik]
        exact enext
      · have h2 : ¬k.val ≤ i.val := by omega
        have hset : (v.set k next)[i.val]! = v[i.val]! :=
          aeneas_array_set_ne v k next i.val hik (by simpa using i.isLt)
        simp only [h1, h2, hset, ite_false]

theorem padding_reduce_abs (platform : I1.PlatformWord64)
    (b : PaddingVec) (x : aspis_core.field.QM31)
    (hb : ∀ i : Fin 94, CanonQM31 b[i.val]!) (hx : CanonQM31 x)
    (fuel : Nat) (v : PaddingVec) (k : Usize) (hfuel : k.val + fuel = 94)
    (hv : ∀ i : Fin 94, CanonQM31 v[i.val]!) :
    ∃ v1, indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingReduceAction b x) fuel v k = ok v1 ∧
      (∀ i : Fin 94, CanonQM31 v1[i.val]!) ∧
      (∀ i : Fin 94, absQ v1[i.val]! =
        if k.val ≤ i.val then absQ v[i.val]! - absQ x * absQ b[i.val]!
        else absQ v[i.val]!) := by
  induction fuel generalizing v k with
  | zero =>
    refine ⟨v, rfl, hv, fun i => by simp [show ¬k.val ≤ i.val by omega]⟩
  | succ fuel ih =>
    have hk : k.val < 94 := by omega
    obtain ⟨q2, hq2, cq2, eq2⟩ := qm31_mul_refines x b[k.val]! hx (hb ⟨k.val, hk⟩)
    obtain ⟨next, hnext, cnext, enext⟩ := qm31_sub_refines v[k.val]! q2 (hv ⟨k.val, hk⟩) cq2
    have hact : paddingReduceAction b x v k = ok (v.set k next) := by
      simp only [paddingReduceAction, hq2, hnext, bind_ok]
    have hstep : indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingReduceAction b x) (fuel + 1) v k =
        indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (paddingReduceAction b x) fuel (v.set k next) (Usize.wrapping_add k 1#usize) := by
      dsimp only [indexedModel]
      rw [if_pos hk, hact, bind_ok]
    rw [hstep]
    have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      indexed_usize_progress platform 94 (by decide) k hk
    have hv' : ∀ i : Fin 94, CanonQM31 (v.set k next)[i.val]! := by
      intro i
      by_cases hik : i.val = k.val
      · rw [hik, aeneas_array_set_self v k next (by simpa using hk)]; exact cnext
      · rw [aeneas_array_set_ne v k next i.val hik (by simpa using i.isLt)]; exact hv i
    obtain ⟨v1, hv1, hc1, he1⟩ := ih (v.set k next) (Usize.wrapping_add k 1#usize) (by omega) hv'
    refine ⟨v1, hv1, hc1, fun i => ?_⟩
    rw [he1 i]
    by_cases hgt : k.val + 1 ≤ i.val
    · have h1 : (Usize.wrapping_add k 1#usize).val ≤ i.val := by omega
      have h2 : k.val ≤ i.val := by omega
      have hset : (v.set k next)[i.val]! = v[i.val]! :=
        aeneas_array_set_ne v k next i.val (by omega) (by simpa using i.isLt)
      simp only [h1, h2, hset, ite_true]
    · have h1 : ¬(Usize.wrapping_add k 1#usize).val ≤ i.val := by omega
      by_cases hik : i.val = k.val
      · have h2 : k.val ≤ i.val := by omega
        have hset : (v.set k next)[i.val]! = next := by
          rw [hik]; exact aeneas_array_set_self v k next (by simpa using hk)
        rw [if_neg h1, if_pos h2, hset, hik]
        rw [show absQ next = absQ v[k.val]! - absQ q2 from enext]
        rw [show absQ q2 = absQ x * absQ b[k.val]! from eq2]
      · have h2 : ¬k.val ≤ i.val := by omega
        have hset : (v.set k next)[i.val]! = v[i.val]! :=
          aeneas_array_set_ne v k next i.val hik (by simpa using i.isLt)
        simp only [h1, h2, hset, ite_false]

/-- Abstraction of a `PaddingMatrix` to rows and used flags over `FieldInstance54.QM31`. -/
def padRows (m : PaddingMatrix) : Fin 94 → Fin 94 → FieldInstance54.QM31 :=
  fun p k => absQ (m[p.val]!)[k.val]!

def padUsed (m : PaddingMatrix) : Fin 94 → Bool :=
  fun p => decide (padRows m p p ≠ 0)

def padCanon (m : PaddingMatrix) : Prop :=
  ∀ p k : Fin 94, CanonQM31 (m[p.val]!)[k.val]!

theorem padding_rank_inner_abs (platform : I1.PlatformWord64)
    (matrix : PaddingMatrix) (hcanon : padCanon matrix)
    (hech : EchelonRows (padRows matrix) (padUsed matrix))
    (vOrig : Fin 94 → FieldInstance54.QM31)
    (fuel : Nat) (v : PaddingVec) (p : Usize) (hfuel : p.val + fuel = 94)
    (hvc : ∀ k : Fin 94, CanonQM31 v[k.val]!)
    (hdiff : (fun k : Fin 94 => absQ v[k.val]!) - vOrig ∈
      echelonSpan (padRows matrix) (padUsed matrix))
    (hpre : ∀ k : Fin 94, k.val < p.val → absQ v[k.val]! = 0) :
    ∃ matrix1 added,
      paddingRankInnerModel platform fuel matrix v p false = ok (matrix1, added) ∧
      (added = true ↔ vOrig ∉ echelonSpan (padRows matrix) (padUsed matrix)) ∧
      (added = true →
        padCanon matrix1 ∧
        EchelonRows (padRows matrix1) (padUsed matrix1) ∧
        echelonSpan (padRows matrix1) (padUsed matrix1) =
          echelonSpan (padRows matrix) (padUsed matrix) ⊔ Submodule.span FieldInstance54.QM31 {vOrig}) := by
  induction fuel generalizing v p with
  | zero =>
    have hvzero : (fun k : Fin 94 => absQ v[k.val]!) = 0 := by
      funext k; exact hpre k (by omega)
    have hmem : vOrig ∈ echelonSpan (padRows matrix) (padUsed matrix) := by
      rw [hvzero, zero_sub] at hdiff
      simpa using Submodule.neg_mem _ hdiff
    refine ⟨matrix, false, rfl, ?_, fun h => absurd h Bool.false_ne_true⟩
    simp [hmem]
  | succ fuel ih =>
    have hp : p.val < 94 := by omega
    let pf : Fin 94 := ⟨p.val, hp⟩
    have hne_ref := qm31_ne_zero_refines v[p.val]! (hvc pf)
    by_cases hvp : absQ v[p.val]! = 0
    · have hact : paddingRankInnerAction platform matrix v p = ok (matrix, v, false) := by
        simp only [paddingRankInnerAction, hne_ref, hvp, ne_eq, not_true_eq_false, decide_false,
          bind_ok, Bool.false_eq_true, ite_false]
      have hstep : paddingRankInnerModel platform (fuel + 1) matrix v p false =
          paddingRankInnerModel platform fuel matrix v (Usize.wrapping_add p 1#usize) false := by
        simp only [paddingRankInnerModel, hp, and_self, ite_true]
        rw [hact, bind_ok]
        rfl
      rw [hstep]
      have hpn : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
        indexed_usize_progress platform 94 (by decide) p hp
      apply ih v (Usize.wrapping_add p 1#usize) (by omega) hvc hdiff
      intro k hk
      by_cases hkp : k.val = p.val
      · rw [hkp]; exact hvp
      · exact hpre k (by omega)
    · have hne_mat := qm31_ne_zero_refines (matrix[p.val]!)[p.val]! (hcanon pf pf)
      by_cases hused : padUsed matrix pf = true
      · have hmp_ne : padRows matrix pf pf ≠ 0 := by
          simpa [padUsed] using hused
        obtain ⟨v1, hv1, hv1c, hv1e⟩ := padding_reduce_abs platform matrix[p.val]! v[p.val]!
          (fun k => hcanon pf k) (hvc pf) (94 - p.val) v p (by omega) hvc
        have hact : paddingRankInnerAction platform matrix v p = ok (matrix, v1, false) := by
          have hmne : absQ (matrix[p.val]!)[p.val]! ≠ 0 := hmp_ne
          simp only [paddingRankInnerAction, hne_ref, decide_eq_true hvp, bind_ok, ite_true,
            hne_mat, decide_eq_true hmne, hv1]
        have hstep : paddingRankInnerModel platform (fuel + 1) matrix v p false =
            paddingRankInnerModel platform fuel matrix v1 (Usize.wrapping_add p 1#usize) false := by
          simp only [paddingRankInnerModel, hp, and_self, ite_true]
          rw [hact, bind_ok]
          rfl
        rw [hstep]
        have hpn : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
          indexed_usize_progress platform 94 (by decide) p hp
        have hv1_vec : (fun k : Fin 94 => absQ v1[k.val]!) =
            (fun k : Fin 94 => absQ v[k.val]!) - absQ v[p.val]! • padRows matrix pf := by
          funext k
          rw [hv1e k]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, padRows, pf]
          split
          · rfl
          · next h =>
            have hlt : k.val < p.val := by omega
            have hrow0 : absQ (matrix[p.val]!)[k.val]! = 0 := (hech pf hused).2 k hlt
            rw [hrow0, mul_zero, sub_zero]
        have hdiff1 : (fun k : Fin 94 => absQ v1[k.val]!) - vOrig ∈
            echelonSpan (padRows matrix) (padUsed matrix) := by
          rw [hv1_vec]
          have hrow_mem : padRows matrix pf ∈ echelonSpan (padRows matrix) (padUsed matrix) :=
            Submodule.subset_span ⟨pf, hused, rfl⟩
          have hsub : ((fun k : Fin 94 => absQ v[k.val]!) - vOrig) -
              absQ v[p.val]! • padRows matrix pf ∈
              echelonSpan (padRows matrix) (padUsed matrix) :=
            Submodule.sub_mem _ hdiff (Submodule.smul_mem _ _ hrow_mem)
          convert hsub using 1
          funext k; simp only [Pi.sub_apply]; ring
        apply ih v1 (Usize.wrapping_add p 1#usize) (by omega) hv1c hdiff1
        intro k hk
        rw [hv1e k]
        by_cases hkp : k.val = p.val
        · have hle : p.val ≤ k.val := by omega
          rw [if_pos hle, hkp]
          have hdiag : absQ (matrix[p.val]!)[p.val]! = 1 := (hech pf hused).1
          rw [hdiag, mul_one, sub_self]
        · have hlt : ¬p.val ≤ k.val := by omega
          simp only [hlt, ite_false]
          exact hpre k (by omega)
      · have hunused : padUsed matrix pf = false := Bool.eq_false_iff.mpr hused
        have hmp0 : padRows matrix pf pf = 0 := by
          simpa [padUsed] using hunused
        obtain ⟨iv, hiv, civ, eiv⟩ := qm31_inv_refines v[p.val]! (hvc pf) hvp
        obtain ⟨v1, hv1, hv1c, hv1e⟩ := padding_scale_abs platform iv civ (94 - p.val) v p (by omega) hvc
        have hact : paddingRankInnerAction platform matrix v p = ok (matrix.set p v1, v1, true) := by
          have hm0 : absQ (matrix[p.val]!)[p.val]! = 0 := hmp0
          simp only [paddingRankInnerAction, hne_ref, decide_eq_true hvp, bind_ok, ite_true,
            hne_mat, hm0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
            hiv, hv1]
        have hdone : paddingRankInnerModel platform (fuel + 1) matrix v p false =
            ok (matrix.set p v1, true) := by
          simp only [paddingRankInnerModel, hp, and_self, ite_true]
          rw [hact, bind_ok]
          cases fuel with
          | zero => rfl
          | succ fuel' =>
            change paddingRankInnerModel platform (fuel' + 1) (matrix.set p v1) v1
              (Usize.wrapping_add p 1#usize) true = ok (matrix.set p v1, true)
            simp only [paddingRankInnerModel, Bool.true_eq_false, and_false, ite_false]
        have hnotmem : vOrig ∉ echelonSpan (padRows matrix) (padUsed matrix) := by
          intro hmem
          have hvmem : (fun k : Fin 94 => absQ v[k.val]!) ∈
              echelonSpan (padRows matrix) (padUsed matrix) := by
            simpa using Submodule.add_mem _ hdiff hmem
          exact echelon_not_mem_span_of_pivot (padRows matrix) (padUsed matrix) hech
            pf hpre hvp hunused hvmem
        refine ⟨matrix.set p v1, true, hdone, by simp [hnotmem], fun _ => ?_⟩
        have hcanon1 : padCanon (matrix.set p v1) := by
          intro q k
          by_cases hqp : q.val = p.val
          · rw [hqp, aeneas_array_set_self matrix p v1 (by simpa using hp)]; exact hv1c k
          · rw [aeneas_array_set_ne matrix p v1 q.val hqp (by simpa using q.isLt)]; exact hcanon q k
        have hrows1 : padRows (matrix.set p v1) =
            Function.update (padRows matrix) pf
              (fun k => if pf.val ≤ k.val then (absQ v[p.val]!)⁻¹ * absQ v[k.val]!
                else absQ v[k.val]!) := by
          funext q k
          by_cases hqp : q = pf
          · subst hqp
            simp only [padRows, Function.update_self, pf]
            rw [aeneas_array_set_self matrix p v1 (by simpa using hp), hv1e k, eiv]
            split
            · exact mul_comm _ _
            · rfl
          · have hne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
            simp only [padRows, Function.update_of_ne hqp]
            rw [aeneas_array_set_ne matrix p v1 q.val hne (by simpa using q.isLt)]
        have hused1 : padUsed (matrix.set p v1) = Function.update (padUsed matrix) pf true := by
          funext q
          by_cases hqp : q = pf
          · subst hqp
            simp only [padUsed, hrows1, Function.update_self, le_refl, ite_true, pf]
            rw [inv_mul_cancel₀ hvp]
            exact decide_eq_true one_ne_zero
          · simp only [padUsed, hrows1, Function.update_of_ne hqp]
        have hins := echelon_insert_step (padRows matrix) (padUsed matrix) hech
          vOrig (fun k : Fin 94 => absQ v[k.val]!) hdiff pf hunused hpre hvp
        rw [hrows1, hused1]
        exact ⟨hcanon1, hins.1, hins.2⟩

/-! ### Discharge of `Guard4PaddingCorr` -/

/-- Complete proof of `Guard4PaddingCorr` from raw-trace canonicality, raw-trace
model agreement, and active-mask agreement. -/
theorem guard4_padding_corr {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace) (active : Aeneas.Std.Array U16 64#usize)
    (hcanon : RawTraceCanon raw1) (hmatch : RawTraceMatches c raw1)
    (hact : ActiveMasksMatch c active) :
    Guard4PaddingCorr platform c raw1 active := by
  let cols : Fin 94 → Fin 94 → FieldInstance54.QM31 :=
    fun i => PTOP.GuardModel.ownK c (PTOP.GuardModel.paddingRows i)
  let Inv : Nat → PaddingMatrix → Prop := fun j matrix =>
    padCanon matrix ∧
    EchelonRows (padRows matrix) (padUsed matrix) ∧
    echelonSpan (padRows matrix) (padUsed matrix) =
      Submodule.span FieldInstance54.QM31 {w | ∃ i : Fin 94, i.val < j ∧ w = cols i}
  let stepProp : Nat → Prop := fun k =>
    ∀ hk : k < 94,
      PTOP.GuardModel.inactive c (PTOP.GuardModel.paddingRows ⟨k, hk⟩) ∧
      cols ⟨k, hk⟩ ∉ Submodule.span FieldInstance54.QM31
        {w | ∃ i : Fin 94, i.val < k ∧ w = cols i}
  refine ⟨Inv, stepProp, ?_, ?_, ?_⟩
  · let n94 : Usize := 94#usize
    let zvec : PaddingVec := Aeneas.Std.Array.repeat n94 aspis_core.field.QM31.ZERO
    let zmat : PaddingMatrix := Aeneas.Std.Array.repeat n94 zvec
    have hzmat_get : ∀ p k : Fin 94, (zmat[p.val]!)[k.val]! = aspis_core.field.QM31.ZERO := by
      intro p k
      exact (congrArg (fun row : PaddingVec => row[k.val]!)
        (aeneas_array_repeat_get (n := n94) zvec p.val p.isLt)).trans
        (aeneas_array_repeat_get (n := n94) aspis_core.field.QM31.ZERO k.val k.isLt)
    refine ⟨?_, ?_, ?_⟩
    · intro p k
      change CanonQM31 (zmat[p.val]!)[k.val]!
      rw [hzmat_get p k]
      exact qm31_zero_canon
    · intro p hp
      change decide (absQ (zmat[p.val]!)[p.val]! ≠ 0) = true at hp
      rw [hzmat_get p p, show absQ aspis_core.field.QM31.ZERO = 0 from absQM31_zero] at hp
      simp at hp
    · have h1 : echelonSpan (padRows zmat) (padUsed zmat) = ⊥ := by
        rw [echelonSpan, Submodule.span_eq_bot]
        rintro w ⟨p, hp, _⟩
        change decide (absQ (zmat[p.val]!)[p.val]! ≠ 0) = true at hp
        rw [hzmat_get p p, show absQ aspis_core.field.QM31.ZERO = 0 from absQM31_zero] at hp
        simp at hp
      have h2 : Submodule.span FieldInstance54.QM31
          {w | ∃ i : Fin 94, i.val < 0 ∧ w = cols i} = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro w ⟨i, hi, _⟩; omega
      exact h1.trans h2.symm
  · intro j matrix hj ⟨hmc, hmech, hmspan⟩
    let jf : Fin 94 := ⟨j.val, hj⟩
    have htab := guard4_padding_table_eq jf
    let row : Usize := UScalar.cast .Usize prover.guard4.PADDING[j.val]!
    have hrow_val : row.val = (PTOP.GuardModel.paddingRows jf).val := by
      have htab1 : (prover.guard4.PADDING[j.val]!).val = (PTOP.GuardModel.paddingRows jf).val := htab.1
      have hlt : (prover.guard4.PADDING[j.val]!).val < 2 ^ System.Platform.numBits :=
        PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by rw [htab1]; have := (PTOP.GuardModel.paddingRows jf).isLt; omega)
      simp only [row, UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
      change (prover.guard4.PADDING[j.val]!).val % 2 ^ System.Platform.numBits = _
      rw [Nat.mod_eq_of_lt hlt, htab1]
    have hrow_lt : row.val < 1024 := by
      rw [hrow_val]; exact (PTOP.GuardModel.paddingRows jf).isLt
    have hrow_ne0 : (row != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h0
      have h0v : row.val = 0 := by rw [h0]; rfl
      have hpos := htab.2
      omega
    have hin_eq : prover.guard4.inactive active row =
        ok (decide (PTOP.GuardModel.inactive c (PTOP.GuardModel.paddingRows jf))) := by
      have h := hact row hrow_lt
      have hfin : (⟨row.val, hrow_lt⟩ : Fin 1024) = PTOP.GuardModel.paddingRows jf :=
        Fin.ext hrow_val
      simpa [hfin] using h
    obtain ⟨v, hv, hvc, hve⟩ := own_k_abs platform c raw1 active hcanon hmatch hact row hrow_lt
    have hv_eq : (fun k : Fin 94 => absQ v[k.val]!) = cols jf := by
      funext k
      have hfin : (⟨row.val, hrow_lt⟩ : Fin 1024) = PTOP.GuardModel.paddingRows jf :=
        Fin.ext hrow_val
      rw [hve k, hfin]
    obtain ⟨matrix1, added, hinner, hadded_iff, hadded_post⟩ :=
      padding_rank_inner_abs platform matrix hmc hmech (cols jf) 94 v 0#usize rfl hvc
        (by rw [hv_eq, sub_self]; exact Submodule.zero_mem _)
        (fun k hk => by simp at hk)
    refine ⟨matrix1, if decide (PTOP.GuardModel.inactive c (PTOP.GuardModel.paddingRows jf))
        then added else false, ?_, ?_, ?_⟩
    · unfold paddingRankOuterAction
      dsimp only
      have hrow_eq : UScalar.cast .Usize prover.guard4.PADDING[j.val]! = row := rfl
      rw [hrow_eq]
      simp only [hrow_ne0, ite_true, hin_eq, bind_ok, hv, hinner]
      rfl
    · by_cases hin : PTOP.GuardModel.inactive c (PTOP.GuardModel.paddingRows jf)
      · simp only [hin, decide_true, ite_true, stepProp]
        rw [hadded_iff, hmspan]
        constructor
        · intro hnot _; exact ⟨hin, hnot⟩
        · intro h; exact (h hj).2
      · simp only [hin, decide_false, Bool.false_eq_true, ite_false, stepProp]
        exact ⟨fun h => False.elim h, fun h => absurd (h hj).1 hin⟩
    · intro hok3
      by_cases hin : PTOP.GuardModel.inactive c (PTOP.GuardModel.paddingRows jf)
      · simp only [hin, decide_true, ite_true] at hok3
        obtain ⟨hmc1, hmech1, hmspan1⟩ := hadded_post hok3
        refine ⟨hmc1, hmech1, ?_⟩
        rw [hmspan1, hmspan, ← Submodule.span_union]
        congr 1
        ext w
        simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨i, hi, rfl⟩ | rfl)
          · exact ⟨i, by omega, rfl⟩
          · exact ⟨jf, by change j.val < j.val + 1; omega, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          by_cases hij : i.val < j.val
          · exact Or.inl ⟨i, hij, rfl⟩
          · have heq : i = jf := Fin.ext (by change i.val = j.val; omega)
            subst heq; exact Or.inr rfl
      · simp only [hin, decide_false, Bool.false_eq_true, ite_false] at hok3
  · rw [PTOP.SearchRank.G4aAt_iff_linear]
    change (∀ k, 0 ≤ k → k < 94 → stepProp k) ↔
      (∀ j : Fin 94, PTOP.GuardModel.paddingRows j ≠ 0 ∧
        decide (PTOP.GuardModel.inactive c (PTOP.GuardModel.paddingRows j)) = true) ∧
      (Matrix.of fun (k : Fin 94) (j : Fin 94) => cols j k).rank = 94
    rw [matrix_rank_eq_cols_iff_not_mem_prev_span cols]
    constructor
    · intro hstep
      refine ⟨fun j => ?_, fun j => (hstep j.val (Nat.zero_le _) j.isLt j.isLt).2⟩
      have hne0 : PTOP.GuardModel.paddingRows j ≠ 0 := by
        have hpos := (guard4_padding_table_eq j).2
        intro h; rw [h] at hpos; exact Nat.lt_irrefl 0 hpos
      have hin := (hstep j.val (Nat.zero_le _) j.isLt j.isLt).1
      exact ⟨hne0, decide_eq_true hin⟩
    · rintro ⟨hrows, hnotmem⟩ k _ hk hk'
      have hin : PTOP.GuardModel.inactive c (PTOP.GuardModel.paddingRows ⟨k, hk⟩) :=
        of_decide_eq_true (hrows ⟨k, hk⟩).2
      exact ⟨hin, hnotmem ⟨k, hk⟩⟩

#print axioms guard4_padding_corr

end PTOP.R2L.C
end
