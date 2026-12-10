import R0P.Copy
import R0P.LogUpAssembly
import R0P.LogUpChain

/-! Part A (A1–A3): model-level muted copy residual on `R0P.Copy`'s own types.

`R0P.Copy` now defines the production `copyResidual`, `copyEvaluateWithSelectors`,
and `copyFamily` directly with the four-denominator muting factor
`copyDenomProd = ((chi - p0) * (chi - p1)) * ((chi - c0) * (chi - c1))`, while
retaining `copyResidualUnmuted`, `copyEvaluateWithSelectorsUnmuted`, and
`copyFamilyUnmuted` for comparison.

This module adopts the HVZK model interface (`R0P.HvzkModel`) into `R0P` with
zero double-muting: `copyResidualMuted` is `R0P.copyResidual`,
`copyEvaluateWithSelectorsMuted` is `R0P.copyEvaluateWithSelectors`, and
`copyFamilyMuted` is `R0P.copyFamily`. -/
set_option autoImplicit false
namespace R0P.HvzkModel
open R0P
variable {K : Type} [Field K]

/-- A1: muted copy residual (identical to production `R0P.copyResidual`). -/
abbrev copyResidualMuted (row : CopyRowExtension K) (helper chi : K) : K :=
  R0P.copyResidual row helper chi

/-- Literal muted copy evaluation with selectors (identical to `R0P.copyEvaluateWithSelectors`). -/
abbrev copyEvaluateWithSelectorsMuted (openings : Fin 16 → K) (h1 : K)
    (selectors : CopySelectors K) (lambda chi : K)
    (appendIndex : Nat) (variant : Variant) : K × K :=
  R0P.copyEvaluateWithSelectors openings h1 selectors lambda chi appendIndex variant

/-- Muted copy challenge family on `R0P.CFamily` (identical to `R0P.copyFamily`). -/
abbrev copyFamilyMuted : CFamily K :=
  R0P.copyFamily

/-- A2: cancellation lemma — when all four denominators are nonzero,
the muted residual vanishes iff `copyResidualUnmuted` vanishes. -/
theorem copyResidualMuted_eq_zero_iff (row : CopyRowExtension K) (helper chi : K)
    (hp0 : chi - row.producerValues 0 ≠ 0)
    (hp1 : chi - row.producerValues 1 ≠ 0)
    (hc0 : chi - row.consumerValues 0 ≠ 0)
    (hc1 : chi - row.consumerValues 1 ≠ 0) :
    copyResidualMuted row helper chi = 0 ↔ copyResidualUnmuted row helper chi = 0 := by
  have hden : copyDenomProd row chi ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp0 hp1) (mul_ne_zero hc0 hc1)
  unfold copyResidualMuted copyResidual
  exact mul_eq_zero_iff_left hden

/-- On every Boolean row, the muted copy evaluator reduces to the muted residual on `copyRowsAt`. -/
theorem copy_evaluate_row_muted (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024) :
    (copyEvaluateWithSelectorsMuted (rowOpenings A b).z (A 26 b) (copySelectors (rowSel b))
      lam chi pub.nextPairIndex pub.variant).1 =
      if CopyActiveRow b then copyResidualMuted (copyRowsAt pub lam A b) (A 26 b) chi else 0 :=
  copy_evaluate_row pub lam chi A b

/-- The muted copy family holds iff every active row's muted residual vanishes. -/
theorem copy_holds_muted_iff (pub : Public K) (lam chi : K) (A : Trace K) :
    CHolds copyFamilyMuted pub lam chi A ↔
      ∀ b : Fin 1024, CopyActiveRow b →
        copyResidualMuted (copyRowsAt pub lam A b) (A 26 b) chi = 0 := by
  change (∀ b : Fin 1024, ∀ r ∈
    [(copyEvaluateWithSelectorsMuted (rowOpenings A b).z (A 26 b) (copySelectors (rowSel b))
      lam chi pub.nextPairIndex pub.variant).1], r = 0) ↔ _
  simp only [List.mem_singleton, forall_eq, copy_evaluate_row_muted]
  constructor
  · intro h b hb
    simpa only [if_pos hb] using h b
  · intro h b
    by_cases hb : CopyActiveRow b
    · rw [if_pos hb]; exact h b hb
    · rw [if_neg hb]

/-- Muted row residual is the denominator product times the unmuted row residual. -/
theorem copy_evaluate_muted_eq_mul (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024) :
    (copyEvaluateWithSelectorsMuted (rowOpenings A b).z (A 26 b) (copySelectors (rowSel b))
      lam chi pub.nextPairIndex pub.variant).1 =
      copyDenomProd (copyRowsAt pub lam A b) chi *
        (copyEvaluateWithSelectorsUnmuted (rowOpenings A b).z (A 26 b) (copySelectors (rowSel b))
          lam chi pub.nextPairIndex pub.variant).1 := by
  rw [copy_evaluate_row_muted, copy_evaluate_row_unmuted]
  by_cases hb : CopyActiveRow b
  · rw [if_pos hb, if_pos hb]; rfl
  · rw [if_neg hb, if_neg hb, mul_zero]

private theorem nodup_filter_length_le_one {α : Type} [DecidableEq α]
    (xs : List α) (hnodup : xs.Nodup) (x : α) :
    (xs.filter (fun y => decide (y = x))).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha, htl⟩
    by_cases hax : a = x
    · subst hax
      have hzero : (tl.filter (fun y => decide (y = a))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq]
        intro hy'
        exact ha (hy' ▸ hy)
      simp [hzero]
    · simp [hax, ih htl]

private theorem list_filter_map_length {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.filter (fun x => p (f x))).length = ((xs.map f).filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p (f x)
    · simp [h, ih]
    · simp [h, ih]

private theorem sum_map_ite_eq_filter {α : Type} (xs : List α) (p : α → Prop)
    [DecidablePred p] (f : α → K) :
    (xs.map (fun x => if p x then f x else 0)).sum =
      ((xs.filter (fun x => decide (p x))).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x <;> simp [hx, ih]

private theorem slot_links_le_one (endpoint : CopyLink → CopyEndpoint)
    (hnodup : (copyLinks.map (fun l => ((endpoint l).row, (endpoint l).slot))).Nodup)
    (b : Fin 1024) (slot : Fin 2) :
    (copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot))).length ≤ 1 := by
  have h1 := list_filter_map_length copyLinks
    (fun l => ((endpoint l).row, (endpoint l).slot))
    (fun k => decide (k = (b, slot)))
  have h2 : copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot)) =
      copyLinks.filter (fun l => decide (((endpoint l).row, (endpoint l).slot) = (b, slot))) := by
    simp [Prod.mk.injEq]
  rw [h2, h1]
  exact nodup_filter_length_le_one _ hnodup (b, slot)

/-- For any link in `copyLinks`, its producer slot holds exactly `prodVal A lam link`. -/
theorem copyRowValues_producer_of_mem (A : Trace K) (lam : K) (link : CopyLink)
    (hlink : link ∈ copyLinks) :
    copyRowValues A lam link.producer.row CopyLink.producer link.producer.slot =
      prodVal A lam link := by
  classical
  unfold copyRowValues
  rw [sum_map_ite_eq_filter]
  have hlen := slot_links_le_one CopyLink.producer copy_producer_slots_nodup
    link.producer.row link.producer.slot
  have hmem : link ∈ copyLinks.filter (fun l =>
      decide (l.producer.row = link.producer.row ∧ l.producer.slot = link.producer.slot)) :=
    List.mem_filter.mpr ⟨hlink, by simp⟩
  cases hx : copyLinks.filter (fun l =>
      decide (l.producer.row = link.producer.row ∧ l.producer.slot = link.producer.slot)) with
  | nil => rw [hx] at hmem; simp at hmem
  | cons head tail =>
    have htail : tail = [] := by
      rw [hx] at hlen
      cases tail with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst htail
    rw [hx] at hmem
    have hhead : link = head := by simpa using hmem
    subst hhead
    simp [prodVal, copyProducerTuple]

/-- For any link in `copyLinks`, its consumer slot holds exactly `consVal A lam link`. -/
theorem copyRowValues_consumer_of_mem (A : Trace K) (lam : K) (link : CopyLink)
    (hlink : link ∈ copyLinks) :
    copyRowValues A lam link.consumer.row CopyLink.consumer link.consumer.slot =
      consVal A lam link := by
  classical
  unfold copyRowValues
  rw [sum_map_ite_eq_filter]
  have hlen := slot_links_le_one CopyLink.consumer copy_consumer_slots_nodup
    link.consumer.row link.consumer.slot
  have hmem : link ∈ copyLinks.filter (fun l =>
      decide (l.consumer.row = link.consumer.row ∧ l.consumer.slot = link.consumer.slot)) :=
    List.mem_filter.mpr ⟨hlink, by simp⟩
  cases hx : copyLinks.filter (fun l =>
      decide (l.consumer.row = link.consumer.row ∧ l.consumer.slot = link.consumer.slot)) with
  | nil => rw [hx] at hmem; simp at hmem
  | cons head tail =>
    have htail : tail = [] := by
      rw [hx] at hlen
      cases tail with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst htail
    rw [hx] at hmem
    have hhead : link = head := by simpa using hmem
    subst hhead
    simp [consVal, copyConsumerTuple]

/-- Every producer slot value is either `0` (empty slot) or `prodVal A lam link` for some link in `copyLinks`. -/
theorem copyRowValues_producer_mem (A : Trace K) (lam : K) (b : Fin 1024) (slot : Fin 2) :
    copyRowValues A lam b CopyLink.producer slot = 0 ∨
      copyRowValues A lam b CopyLink.producer slot ∈ poleSet A lam := by
  classical
  unfold copyRowValues
  rw [sum_map_ite_eq_filter]
  have hlen := slot_links_le_one CopyLink.producer copy_producer_slots_nodup b slot
  cases hx : copyLinks.filter (fun l => decide (l.producer.row = b ∧ l.producer.slot = slot)) with
  | nil => exact Or.inl rfl
  | cons link tail =>
    have htail : tail = [] := by
      rw [hx] at hlen
      cases tail with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst htail
    right
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hmem : link ∈ copyLinks.filter (fun l => decide (l.producer.row = b ∧ l.producer.slot = slot)) := by
      rw [hx]; simp
    have hlink : link ∈ copyLinks := (List.mem_filter.mp hmem).1
    simp only [poleSet, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl ⟨link, hlink, rfl⟩

/-- Every consumer slot value is either `0` (empty slot) or `consVal A lam link` for some link in `copyLinks`. -/
theorem copyRowValues_consumer_mem (A : Trace K) (lam : K) (b : Fin 1024) (slot : Fin 2) :
    copyRowValues A lam b CopyLink.consumer slot = 0 ∨
      copyRowValues A lam b CopyLink.consumer slot ∈ poleSet A lam := by
  classical
  unfold copyRowValues
  rw [sum_map_ite_eq_filter]
  have hlen := slot_links_le_one CopyLink.consumer copy_consumer_slots_nodup b slot
  cases hx : copyLinks.filter (fun l => decide (l.consumer.row = b ∧ l.consumer.slot = slot)) with
  | nil => exact Or.inl rfl
  | cons link tail =>
    have htail : tail = [] := by
      rw [hx] at hlen
      cases tail with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst htail
    right
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hmem : link ∈ copyLinks.filter (fun l => decide (l.consumer.row = b ∧ l.consumer.slot = slot)) := by
      rw [hx]; simp
    have hlink : link ∈ copyLinks := (List.mem_filter.mp hmem).1
    simp only [poleSet, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inr ⟨link, hlink, rfl⟩

/-- Off `{0} ∪ poleSet A lam`, the four-denominator muting factor is nonzero on every row. -/
theorem copyDenomProd_ne_zero_of_off_pole (pub : Public K) (A : Trace K) (lam chi : K)
    (b : Fin 1024) (hchi : chi ≠ 0) (hpole : chi ∉ poleSet A lam) :
    copyDenomProd (copyRowsAt pub lam A b) chi ≠ 0 := by
  have hne_p (slot : Fin 2) : chi - copyRowValues A lam b CopyLink.producer slot ≠ 0 := by
    rcases copyRowValues_producer_mem A lam b slot with h0 | hm
    · rw [h0, sub_zero]; exact hchi
    · exact sub_ne_zero.mpr fun he => hpole (he ▸ hm)
  have hne_c (slot : Fin 2) : chi - copyRowValues A lam b CopyLink.consumer slot ≠ 0 := by
    rcases copyRowValues_consumer_mem A lam b slot with h0 | hm
    · rw [h0, sub_zero]; exact hchi
    · exact sub_ne_zero.mpr fun he => hpole (he ▸ hm)
  exact mul_ne_zero (mul_ne_zero (hne_p 0) (hne_p 1)) (mul_ne_zero (hne_c 0) (hne_c 1))

/-- The vanishing set of the muting factor on any row lies inside `chi = 0 ∨ chi ∈ poleSet A lam`. -/
theorem copyDenomProd_eq_zero_imp_bad (pub : Public K) (A : Trace K) (lam chi : K)
    (b : Fin 1024) (hzero : copyDenomProd (copyRowsAt pub lam A b) chi = 0) :
    chi = 0 ∨ chi ∈ poleSet A lam := by
  by_contra h
  push_neg at h
  exact copyDenomProd_ne_zero_of_off_pole pub A lam chi b h.1 h.2 hzero

/-- Off `{0} ∪ poleSet A lam`, `CHolds copyFamilyMuted` is equivalent to `CHolds copyFamilyUnmuted`. -/
theorem copy_holds_muted_iff_copy_holds_unmuted_of_off_pole (pub : Public K) (A : Trace K)
    (lam chi : K) (hchi : chi ≠ 0) (hpole : chi ∉ poleSet A lam) :
    CHolds copyFamilyMuted pub lam chi A ↔ CHolds copyFamilyUnmuted pub lam chi A := by
  rw [copy_holds_muted_iff, copy_holds_unmuted_iff]
  constructor
  · intro h b hb
    have hden := copyDenomProd_ne_zero_of_off_pole pub A lam chi b hchi hpole
    have hres : copyResidualUnmuted (copyRowsAt pub lam A b) (A 26 b) chi = 0 :=
      (mul_eq_zero_iff_left hden).mp (h b hb)
    exact sub_eq_zero.mp hres
  · intro h b hb
    have hres : copyResidualUnmuted (copyRowsAt pub lam A b) (A 26 b) chi = 0 :=
      sub_eq_zero.mpr (h b hb)
    unfold copyResidualMuted copyResidual
    rw [hres, mul_zero]

set_option pp.fullNames true in
#print axioms copyResidualMuted_eq_zero_iff
set_option pp.fullNames true in
#print axioms copy_evaluate_row_muted
set_option pp.fullNames true in
#print axioms copy_holds_muted_iff
set_option pp.fullNames true in
#print axioms copy_evaluate_muted_eq_mul
set_option pp.fullNames true in
#print axioms copyRowValues_producer_of_mem
set_option pp.fullNames true in
#print axioms copyRowValues_consumer_of_mem
set_option pp.fullNames true in
#print axioms copyRowValues_producer_mem
set_option pp.fullNames true in
#print axioms copyRowValues_consumer_mem
set_option pp.fullNames true in
#print axioms copyDenomProd_ne_zero_of_off_pole
set_option pp.fullNames true in
#print axioms copyDenomProd_eq_zero_imp_bad
set_option pp.fullNames true in
#print axioms copy_holds_muted_iff_copy_holds_unmuted_of_off_pole
end R0P.HvzkModel
