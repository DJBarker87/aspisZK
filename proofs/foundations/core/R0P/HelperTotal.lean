import R0P.CopyMuted

/-! Part B (B1–B3): total LogUp helper on `R0P.Copy`'s rows and completeness
for EVERY `chi : K` (including `chi = 0` and `chi` equal to slot values).

Key results:
- B1: `totalHelper` defined on `copyRowsAt pub lam A b`.
- B2: Off `poleSet A lam`, `totalHelper` equals `existingHonestHelper` from
  `R0P.LogUpAssembly.LogUpL1`.
- B3(i): For EVERY `chi : K` and EVERY trace `A` (even without `CopyLinkBalance`),
  every row's muted residual vanishes with `totalHelper`, and
  `CHolds copyFamilyMuted pub lam chi (traceWithTotalHelper pub lam chi A)`.
- B3(ii): Under `CopyLinkBalance pub A`, for EVERY `chi : K`, the sum of
  `totalHelper` over all 1024 rows is 0 (and the inactive-row sum is 0). -/
set_option autoImplicit false
namespace R0P.HvzkModel
open R0P
variable {K : Type} [Field K]

noncomputable section
open Classical

/-- B1: total slot term — contributes `w / (chi - v)` when `w ≠ 0` and `chi ≠ v`,
and `0` when `w = 0` or `chi - v = 0`. -/
def totalSlotTerm (chi v w : K) : K :=
  if w = 0 ∨ chi - v = 0 then 0 else w / (chi - v)

/-- B1: total helper value on a `CopyRowExtension`. -/
def totalHelperRow (row : CopyRowExtension K) (chi : K) : K :=
  totalSlotTerm chi (row.producerValues 0) (row.producerWeights 0) +
  totalSlotTerm chi (row.producerValues 1) (row.producerWeights 1) -
  totalSlotTerm chi (row.consumerValues 0) (row.consumerWeights 0) -
  totalSlotTerm chi (row.consumerValues 1) (row.consumerWeights 1)

/-- B1: total helper on trace `A` at row `b : Fin 1024`. -/
def totalHelper (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024) : K :=
  totalHelperRow (copyRowsAt pub lam A b) chi

/-- The existing honest helper expression from `R0P.LogUpAssembly.LogUpL1`. -/
def existingHonestHelper (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024) : K :=
  ((enabledLinks pub).filter (fun l => l.producer.row = b)).foldr
      (fun l acc => acc + 1 / (chi - prodVal A lam l)) 0 -
    ((enabledLinks pub).filter (fun l => l.consumer.row = b)).foldr
      (fun l acc => acc + 1 / (chi - consVal A lam l)) 0

/-- Trace `A` with its LogUp helper column (column 26) populated by `totalHelper`. -/
def traceWithTotalHelper (pub : Public K) (lam chi : K) (A : Trace K) : Trace K :=
  fun c b => if c = 26 then totalHelper pub lam chi A b else A c b

private theorem copyLinkWeight_zero_or_one (pub : Public K) (link : CopyLink) :
    copyLinkWeight (K := K) link pub.nextPairIndex pub.variant = 0 ∨
      copyLinkWeight (K := K) link pub.nextPairIndex pub.variant = 1 := by
  unfold copyLinkWeight
  match link.weightKind.val with
  | 0 => exact Or.inr rfl
  | 1 => by_cases h : pub.variant = .privateTransfer <;> simp [h]
  | 2 => by_cases h : pub.variant = .withdrawal <;> simp [h]
  | 3 =>
    have hbit : (pub.nextPairIndex >>> link.weightLevel) &&& 1 = 0 ∨
        (pub.nextPairIndex >>> link.weightLevel) &&& 1 = 1 := by
      have hlt : ((pub.nextPairIndex >>> link.weightLevel) &&& 1) < 2 := by
        rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
      omega
    rcases hbit with h | h <;> simp [h]
  | _ + 4 =>
    have hbit : (pub.nextPairIndex >>> link.weightLevel) &&& 1 = 0 ∨
        (pub.nextPairIndex >>> link.weightLevel) &&& 1 = 1 := by
      have hlt : ((pub.nextPairIndex >>> link.weightLevel) &&& 1) < 2 := by
        rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
      omega
    rcases hbit with h | h <;> simp [h]

private theorem copyLinkWeight_eq_one_of_ne_zero (pub : Public K) (link : CopyLink)
    (h : copyLinkWeight (K := K) link pub.nextPairIndex pub.variant ≠ 0) :
    copyLinkWeight (K := K) link pub.nextPairIndex pub.variant = 1 :=
  (copyLinkWeight_zero_or_one pub link).resolve_left h

private theorem totalSlotTerm_mul (chi v w : K) (hd : chi - v ≠ 0) :
    totalSlotTerm chi v w * (chi - v) = w := by
  unfold totalSlotTerm
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, hd, or_self, ↓reduceIte]
    exact div_mul_cancel₀ w hd

/-- B3(i) core algebra: for EVERY `row` and EVERY `chi : K`,
`copyResidualMuted row (totalHelperRow row chi) chi = 0`. -/
theorem copyResidualMuted_totalHelperRow (row : CopyRowExtension K) (chi : K) :
    copyResidualMuted row (totalHelperRow row chi) chi = 0 := by
  by_cases hp0 : chi - row.producerValues 0 = 0
  · unfold copyResidualMuted copyResidual copyDenomProd; simp [hp0]
  by_cases hp1 : chi - row.producerValues 1 = 0
  · unfold copyResidualMuted copyResidual copyDenomProd; simp [hp1]
  by_cases hc0 : chi - row.consumerValues 0 = 0
  · unfold copyResidualMuted copyResidual copyDenomProd; simp [hc0]
  by_cases hc1 : chi - row.consumerValues 1 = 0
  · unfold copyResidualMuted copyResidual copyDenomProd; simp [hc1]
  have e0 := totalSlotTerm_mul chi (row.producerValues 0) (row.producerWeights 0) hp0
  have e1 := totalSlotTerm_mul chi (row.producerValues 1) (row.producerWeights 1) hp1
  have e2 := totalSlotTerm_mul chi (row.consumerValues 0) (row.consumerWeights 0) hc0
  have e3 := totalSlotTerm_mul chi (row.consumerValues 1) (row.consumerWeights 1) hc1
  have hres : copyResidualUnmuted row (totalHelperRow row chi) chi = 0 := by
    unfold copyResidualUnmuted totalHelperRow
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    set t0 := totalSlotTerm chi (row.producerValues 0) (row.producerWeights 0)
    set t1 := totalSlotTerm chi (row.producerValues 1) (row.producerWeights 1)
    set t2 := totalSlotTerm chi (row.consumerValues 0) (row.consumerWeights 0)
    set t3 := totalSlotTerm chi (row.consumerValues 1) (row.consumerWeights 1)
    have h0 : row.producerWeights 0 = t0 * (chi - row.producerValues 0) := e0.symm
    have h1 : row.producerWeights 1 = t1 * (chi - row.producerValues 1) := e1.symm
    have h2 : row.consumerWeights 0 = t2 * (chi - row.consumerValues 0) := e2.symm
    have h3 : row.consumerWeights 1 = t3 * (chi - row.consumerValues 1) := e3.symm
    rw [h0, h1, h2, h3]
    ring
  unfold copyResidualMuted copyResidual
  rw [hres, mul_zero]

/-- B3(i) per row: for EVERY `chi : K` (including `0` and pole values), every row's
muted residual vanishes with `totalHelper`. -/
theorem copyResidualMuted_totalHelper (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024) :
    copyResidualMuted (copyRowsAt pub lam A b) (totalHelper pub lam chi A b) chi = 0 :=
  copyResidualMuted_totalHelperRow (copyRowsAt pub lam A b) chi

private theorem copyEndpointTuple_traceWithTotalHelper (pub : Public K) (lam chi : K)
    (A : Trace K) (tag : Nat) (ep : CopyEndpoint) :
    copyEndpointTuple (traceWithTotalHelper pub lam chi A) tag ep =
      copyEndpointTuple A tag ep := by
  unfold copyEndpointTuple traceWithTotalHelper
  congr 1
  congr 1
  funext c
  have hne : Fin.castLE (by omega : 16 ≤ 29) c ≠ (26 : Fin 29) := by
    intro h
    have hv : (Fin.castLE (by omega : 16 ≤ 29) c).val = (26 : Fin 29).val := congrArg Fin.val h
    simp only [Fin.coe_castLE] at hv
    omega
  simp [hne]

private theorem copyRowsAt_traceWithTotalHelper (pub : Public K) (lam chi : K)
    (A : Trace K) (b : Fin 1024) :
    copyRowsAt pub lam (traceWithTotalHelper pub lam chi A) b = copyRowsAt pub lam A b := by
  have hv : ∀ ep, copyRowValues (traceWithTotalHelper pub lam chi A) lam b ep =
      copyRowValues A lam b ep := by
    intro ep
    funext slot
    unfold copyRowValues
    congr 1
    apply List.map_congr_left
    intro l _
    rw [copyEndpointTuple_traceWithTotalHelper]
  simp only [copyRowsAt, hv]

/-- B3(i) family form: for EVERY `chi : K`, `CHolds copyFamilyMuted` holds on
`traceWithTotalHelper pub lam chi A` (no pole exclusion and no `CopyLinkBalance` needed). -/
theorem copyFamilyMuted_holds_traceWithTotalHelper (pub : Public K) (lam chi : K) (A : Trace K) :
    CHolds copyFamilyMuted pub lam chi (traceWithTotalHelper pub lam chi A) := by
  rw [copy_holds_muted_iff]
  intro b _
  rw [copyRowsAt_traceWithTotalHelper]
  simp only [traceWithTotalHelper, ↓reduceIte]
  exact copyResidualMuted_totalHelper pub lam chi A b

-- Fiber sum over `(Fin 1024 × Fin 2)` for nodup slot lists.
private theorem sum_map_ite_filter {α : Type} (xs : List α) (p : α → Prop)
    [DecidablePred p] (f : α → K) :
    (xs.map (fun x => if p x then f x else 0)).sum =
      ((xs.filter (fun x => decide (p x))).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x <;> simp [hx, ih]

private theorem list_filter_map_len {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.filter (fun x => p (f x))).length = ((xs.map f).filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p (f x) <;> simp [h, ih]

private theorem nodup_filter_len_le_one {α : Type} [DecidableEq α]
    (xs : List α) (hn : xs.Nodup) (x : α) :
    (xs.filter (fun y => decide (y = x))).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hn
    rcases hn with ⟨ha, htl⟩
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

private theorem slot_filter_eq_nil_or_singleton (endpoint : CopyLink → CopyEndpoint)
    (hnodup : (copyLinks.map (fun l => ((endpoint l).row, (endpoint l).slot))).Nodup)
    (b : Fin 1024) (slot : Fin 2) :
    (copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot))) = [] ∨
      ∃ l, copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot)) = [l] := by
  have h1 := list_filter_map_len copyLinks
    (fun l => ((endpoint l).row, (endpoint l).slot))
    (fun k => decide (k = (b, slot)))
  have h2 : copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot)) =
      copyLinks.filter (fun l => decide (((endpoint l).row, (endpoint l).slot) = (b, slot))) := by
    simp [Prod.mk.injEq]
  have hlen : (copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot))).length ≤ 1 := by
    rw [h2, h1]; exact nodup_filter_len_le_one _ hnodup (b, slot)
  cases hx : copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot)) with
  | nil => exact Or.inl rfl
  | cons l tl =>
    cases tl with
    | nil => exact Or.inr ⟨l, rfl⟩
    | cons _ _ => rw [hx] at hlen; simp at hlen

private theorem foldr_add_eq_sum {α : Type} (xs : List α) (f : α → K) :
    xs.foldr (fun x acc => acc + f x) 0 = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih, add_comm]

private theorem list_sum_split_slot {α : Type} (xs : List α) (slotOf : α → Fin 2) (f : α → K) :
    (xs.map f).sum =
      ((xs.filter (fun x => decide (slotOf x = 0))).map f).sum +
      ((xs.filter (fun x => decide (slotOf x = 1))).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hslot : slotOf x = 0 ∨ slotOf x = 1 := by
      rcases hx : slotOf x with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hslot with h | h
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, decide_true,
        Fin.zero_eta, Fin.isValue, Fin.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte,
        ih, add_assoc]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, decide_true,
        Fin.mk_one, Fin.isValue, Fin.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte,
        ih]
      ring

private theorem slot_term_eq_enabled_filter (pub : Public K) (lam chi : K) (A : Trace K)
    (endpoint : CopyLink → CopyEndpoint)
    (hnodup : (copyLinks.map (fun l => ((endpoint l).row, (endpoint l).slot))).Nodup)
    (b : Fin 1024) (slot : Fin 2)
    (hchi : ∀ l ∈ copyLinks, (endpoint l).row = b → (endpoint l).slot = slot →
      copyLinkWeight (K := K) l pub.nextPairIndex pub.variant ≠ 0 →
      chi - copyTupleValue lam (copyEndpointTuple A l.tag (endpoint l)) ≠ 0) :
    totalSlotTerm chi (copyRowValues A lam b endpoint slot) (copyRowWeights pub b endpoint slot) =
      (((enabledLinks pub).filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot))).map
        (fun l => 1 / (chi - copyTupleValue lam (copyEndpointTuple A l.tag (endpoint l))))).sum := by
  unfold copyRowValues copyRowWeights
  rw [sum_map_ite_filter, sum_map_ite_filter]
  have hcomm : (enabledLinks pub).filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot)) =
      (copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot))).filter
        (copyLinkEnabled pub) := by
    unfold enabledLinks
    rw [List.filter_filter, List.filter_filter]
    congr 1; funext l; exact Bool.and_comm _ _
  rw [hcomm]
  rcases slot_filter_eq_nil_or_singleton endpoint hnodup b slot with hnil | ⟨l, hsing⟩
  · rw [hnil]; simp [totalSlotTerm]
  · rw [hsing]
    have hmem : l ∈ copyLinks.filter (fun l => decide ((endpoint l).row = b ∧ (endpoint l).slot = slot)) := by
      rw [hsing]; simp
    have hl_mem : l ∈ copyLinks := (List.mem_filter.mp hmem).1
    have hl_ep : (endpoint l).row = b ∧ (endpoint l).slot = slot :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hw : copyLinkWeight (K := K) l pub.nextPairIndex pub.variant = 0
    · have hdis : copyLinkEnabled pub l = false := by
        unfold copyLinkEnabled; simp [hw]
      simp [totalSlotTerm, hw, hdis]
    · have hw1 : copyLinkWeight (K := K) l pub.nextPairIndex pub.variant = 1 :=
        copyLinkWeight_eq_one_of_ne_zero pub l hw
      have hena : copyLinkEnabled pub l = true := by
        unfold copyLinkEnabled; simp [hw]
      have hd : chi - copyTupleValue lam (copyEndpointTuple A l.tag (endpoint l)) ≠ 0 :=
        hchi l hl_mem hl_ep.1 hl_ep.2 hw
      simp [totalSlotTerm, hw1, hd, hena]

/-- B2: off `poleSet A lam`, `totalHelper` equals the existing honest helper on every row. -/
theorem totalHelper_eq_existingHonestHelper (pub : Public K) (lam chi : K) (A : Trace K)
    (b : Fin 1024) (hpole : chi ∉ poleSet A lam) :
    totalHelper pub lam chi A b = existingHonestHelper pub lam chi A b := by
  unfold totalHelper totalHelperRow existingHonestHelper
  have hp_ne : ∀ (slot : Fin 2) (l : CopyLink), l ∈ copyLinks →
      l.producer.row = b → l.producer.slot = slot →
      copyLinkWeight (K := K) l pub.nextPairIndex pub.variant ≠ 0 →
      chi - copyTupleValue lam (copyEndpointTuple A l.tag l.producer) ≠ 0 := by
    intro _ l hl _ _ _
    apply sub_ne_zero.mpr
    intro he
    apply hpole
    rw [he]
    simp only [poleSet, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl ⟨l, hl, rfl⟩
  have hc_ne : ∀ (slot : Fin 2) (l : CopyLink), l ∈ copyLinks →
      l.consumer.row = b → l.consumer.slot = slot →
      copyLinkWeight (K := K) l pub.nextPairIndex pub.variant ≠ 0 →
      chi - copyTupleValue lam (copyEndpointTuple A l.tag l.consumer) ≠ 0 := by
    intro _ l hl _ _ _
    apply sub_ne_zero.mpr
    intro he
    apply hpole
    rw [he]
    simp only [poleSet, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inr ⟨l, hl, rfl⟩
  have hp0 := slot_term_eq_enabled_filter pub lam chi A CopyLink.producer copy_producer_slots_nodup
    b 0 (hp_ne 0)
  have hp1 := slot_term_eq_enabled_filter pub lam chi A CopyLink.producer copy_producer_slots_nodup
    b 1 (hp_ne 1)
  have hc0 := slot_term_eq_enabled_filter pub lam chi A CopyLink.consumer copy_consumer_slots_nodup
    b 0 (hc_ne 0)
  have hc1 := slot_term_eq_enabled_filter pub lam chi A CopyLink.consumer copy_consumer_slots_nodup
    b 1 (hc_ne 1)
  have hpr : ((enabledLinks pub).filter (fun l => l.producer.row = b)).foldr
      (fun l acc => acc + 1 / (chi - prodVal A lam l)) 0 =
      (((enabledLinks pub).filter (fun l => decide (l.producer.row = b ∧ l.producer.slot = 0))).map
        (fun l => 1 / (chi - prodVal A lam l))).sum +
      (((enabledLinks pub).filter (fun l => decide (l.producer.row = b ∧ l.producer.slot = 1))).map
        (fun l => 1 / (chi - prodVal A lam l))).sum := by
    rw [foldr_add_eq_sum, list_sum_split_slot _ (fun l => l.producer.slot)]
    simp only [List.filter_filter, Bool.decide_and, Bool.and_comm]
  have hcr : ((enabledLinks pub).filter (fun l => l.consumer.row = b)).foldr
      (fun l acc => acc + 1 / (chi - consVal A lam l)) 0 =
      (((enabledLinks pub).filter (fun l => decide (l.consumer.row = b ∧ l.consumer.slot = 0))).map
        (fun l => 1 / (chi - consVal A lam l))).sum +
      (((enabledLinks pub).filter (fun l => decide (l.consumer.row = b ∧ l.consumer.slot = 1))).map
        (fun l => 1 / (chi - consVal A lam l))).sum := by
    rw [foldr_add_eq_sum, list_sum_split_slot _ (fun l => l.consumer.slot)]
    simp only [List.filter_filter, Bool.decide_and, Bool.and_comm]
  dsimp only [copyRowsAt]
  rw [hp0, hp1, hc0, hc1, hpr, hcr]
  unfold prodVal consVal copyProducerTuple copyConsumerTuple
  ring

private theorem fiber_sum_nodup {α : Type} {β : Type} [Fintype β] [DecidableEq β]
    (xs : List α) (key : α → β) (hnodup : (xs.map key).Nodup)
    (val wt : α → K) (chi : K) :
    ∑ p : β,
      totalSlotTerm chi
        ((xs.filter (fun x => decide (key x = p))).map val).sum
        ((xs.filter (fun x => decide (key x = p))).map wt).sum =
      (xs.map (fun x => totalSlotTerm chi (val x) (wt x))).sum := by
  induction xs with
  | nil =>
    simp [totalSlotTerm]
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not_mem, htl_nodup⟩
    have htl_nil : tl.filter (fun x => decide (key x = key a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [decide_eq_true_eq]
      intro hkx
      exact ha_not_mem (List.mem_map.mpr ⟨x, hx, hkx⟩)
    rw [List.map_cons, List.sum_cons, ← ih htl_nodup]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (key a))]
    rw [← Finset.add_sum_erase Finset.univ (fun p => totalSlotTerm chi
      ((tl.filter (fun x => decide (key x = p))).map val).sum
      ((tl.filter (fun x => decide (key x = p))).map wt).sum) (Finset.mem_univ (key a))]
    have hhead :
        totalSlotTerm chi
          (((a :: tl).filter (fun x => decide (key x = key a))).map val).sum
          (((a :: tl).filter (fun x => decide (key x = key a))).map wt).sum =
        totalSlotTerm chi (val a) (wt a) := by
      simp [List.filter_cons, htl_nil]
    have htl_zero :
        totalSlotTerm chi
          ((tl.filter (fun x => decide (key x = key a))).map val).sum
          ((tl.filter (fun x => decide (key x = key a))).map wt).sum = 0 := by
      simp [htl_nil, totalSlotTerm]
    have hrest :
        ∑ p ∈ Finset.univ.erase (key a),
          totalSlotTerm chi
            (((a :: tl).filter (fun x => decide (key x = p))).map val).sum
            (((a :: tl).filter (fun x => decide (key x = p))).map wt).sum =
        ∑ p ∈ Finset.univ.erase (key a),
          totalSlotTerm chi
            ((tl.filter (fun x => decide (key x = p))).map val).sum
            ((tl.filter (fun x => decide (key x = p))).map wt).sum := by
      apply Finset.sum_congr rfl
      intro p hp
      have hne : key a ≠ p := Ne.symm (Finset.mem_erase.mp hp).1
      simp [List.filter_cons, hne]
    rw [hhead, htl_zero, zero_add, hrest]

private theorem sum_endpoint_totalSlotTerms (pub : Public K) (lam chi : K) (A : Trace K)
    (endpoint : CopyLink → CopyEndpoint)
    (hnodup : (copyLinks.map (fun l => ((endpoint l).row, (endpoint l).slot))).Nodup) :
    (∑ b : Fin 1024,
      (totalSlotTerm chi (copyRowValues A lam b endpoint 0) (copyRowWeights pub b endpoint 0) +
       totalSlotTerm chi (copyRowValues A lam b endpoint 1) (copyRowWeights pub b endpoint 1))) =
      (copyLinks.map (fun l =>
        totalSlotTerm chi (copyTupleValue lam (copyEndpointTuple A l.tag (endpoint l)))
          (copyLinkWeight l pub.nextPairIndex pub.variant))).sum := by
  have hprod :
      (∑ b : Fin 1024,
        (totalSlotTerm chi (copyRowValues A lam b endpoint 0) (copyRowWeights pub b endpoint 0) +
         totalSlotTerm chi (copyRowValues A lam b endpoint 1) (copyRowWeights pub b endpoint 1))) =
      ∑ p : Fin 1024 × Fin 2,
        totalSlotTerm chi (copyRowValues A lam p.1 endpoint p.2) (copyRowWeights pub p.1 endpoint p.2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fin.sum_univ_two]
  rw [hprod]
  have heq :
      ∑ p : Fin 1024 × Fin 2,
        totalSlotTerm chi (copyRowValues A lam p.1 endpoint p.2) (copyRowWeights pub p.1 endpoint p.2) =
      ∑ p : Fin 1024 × Fin 2,
        totalSlotTerm chi
          ((copyLinks.filter (fun l => decide (((endpoint l).row, (endpoint l).slot) = p))).map
            (fun l => copyTupleValue lam (copyEndpointTuple A l.tag (endpoint l)))).sum
          ((copyLinks.filter (fun l => decide (((endpoint l).row, (endpoint l).slot) = p))).map
            (fun l => copyLinkWeight l pub.nextPairIndex pub.variant)).sum := by
    apply Finset.sum_congr rfl
    intro p _
    unfold copyRowValues copyRowWeights
    rw [sum_map_ite_filter, sum_map_ite_filter]
    have hf : copyLinks.filter (fun l => decide ((endpoint l).row = p.1 ∧ (endpoint l).slot = p.2)) =
        copyLinks.filter (fun l => decide (((endpoint l).row, (endpoint l).slot) = p)) := by
      simp [Prod.ext_iff]
    rw [hf]
  rw [heq]
  exact fiber_sum_nodup copyLinks (fun l => ((endpoint l).row, (endpoint l).slot)) hnodup
    (fun l => copyTupleValue lam (copyEndpointTuple A l.tag (endpoint l)))
    (fun l => copyLinkWeight l pub.nextPairIndex pub.variant) chi

/-- B3(ii): under `CopyLinkBalance pub A`, for EVERY `chi : K` (including `0` and
pole values), the sum of `totalHelper` over all 1024 rows is 0. -/
theorem totalHelper_sum_eq_zero (pub : Public K) (lam chi : K) (A : Trace K)
    (hbal : CopyLinkBalance pub A) :
    (∑ b : Fin 1024, totalHelper pub lam chi A b) = 0 := by
  have hsplit : (∑ b : Fin 1024, totalHelper pub lam chi A b) =
      (∑ b : Fin 1024,
        (totalSlotTerm chi (copyRowValues A lam b CopyLink.producer 0)
            (copyRowWeights pub b CopyLink.producer 0) +
         totalSlotTerm chi (copyRowValues A lam b CopyLink.producer 1)
            (copyRowWeights pub b CopyLink.producer 1))) -
      (∑ b : Fin 1024,
        (totalSlotTerm chi (copyRowValues A lam b CopyLink.consumer 0)
            (copyRowWeights pub b CopyLink.consumer 0) +
         totalSlotTerm chi (copyRowValues A lam b CopyLink.consumer 1)
            (copyRowWeights pub b CopyLink.consumer 1))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    unfold totalHelper totalHelperRow copyRowsAt
    ring
  rw [hsplit,
    sum_endpoint_totalSlotTerms pub lam chi A CopyLink.producer copy_producer_slots_nodup,
    sum_endpoint_totalSlotTerms pub lam chi A CopyLink.consumer copy_consumer_slots_nodup]
  have hmap :
      copyLinks.map (fun l =>
        totalSlotTerm chi (copyTupleValue lam (copyEndpointTuple A l.tag l.producer))
          (copyLinkWeight l pub.nextPairIndex pub.variant)) =
      copyLinks.map (fun l =>
        totalSlotTerm chi (copyTupleValue lam (copyEndpointTuple A l.tag l.consumer))
          (copyLinkWeight l pub.nextPairIndex pub.variant)) := by
    apply List.map_congr_left
    intro l hl
    by_cases hw : copyLinkWeight (K := K) l pub.nextPairIndex pub.variant = 0
    · simp [totalSlotTerm, hw]
    · have hpair : copyProducerTuple A l = copyConsumerTuple A l := hbal l hl hw
      change totalSlotTerm chi (copyTupleValue lam (copyProducerTuple A l)) _ =
        totalSlotTerm chi (copyTupleValue lam (copyConsumerTuple A l)) _
      rw [hpair]
  rw [hmap, sub_self]

/-- On every inactive row, `totalHelper` is identically 0 for every `chi : K`. -/
theorem totalHelper_inactive_eq_zero (pub : Public K) (lam chi : K) (A : Trace K)
    (b : Fin 1024) (hb : ¬ CopyActiveRow b) :
    totalHelper pub lam chi A b = 0 := by
  have hpw (slot : Fin 2) : copyRowWeights pub b CopyLink.producer slot = 0 := by
    unfold copyRowWeights
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have hact := (copyLinks_endpoints_active l hl).1
    have hne : ¬ (l.producer.row = b ∧ l.producer.slot = slot) := fun ⟨hr, _⟩ => hb (hr ▸ hact)
    exact if_neg hne
  have hcw (slot : Fin 2) : copyRowWeights pub b CopyLink.consumer slot = 0 := by
    unfold copyRowWeights
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have hact := (copyLinks_endpoints_active l hl).2
    have hne : ¬ (l.consumer.row = b ∧ l.consumer.slot = slot) := fun ⟨hr, _⟩ => hb (hr ▸ hact)
    exact if_neg hne
  unfold totalHelper totalHelperRow copyRowsAt
  simp [hpw 0, hpw 1, hcw 0, hcw 1, totalSlotTerm]

/-- The inactive-row sum of `totalHelper` is 0 for every `chi : K`. -/
theorem totalHelper_inactive_sum_eq_zero (pub : Public K) (lam chi : K) (A : Trace K) :
    (∑ b ∈ copyInactiveRows, totalHelper pub lam chi A b) = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  have hinact : ¬ CopyActiveRow b := (Finset.mem_filter.mp hb).2
  exact totalHelper_inactive_eq_zero pub lam chi A b hinact

set_option pp.fullNames true in
#print axioms copyResidualMuted_totalHelperRow
set_option pp.fullNames true in
#print axioms copyResidualMuted_totalHelper
set_option pp.fullNames true in
#print axioms copyFamilyMuted_holds_traceWithTotalHelper
set_option pp.fullNames true in
#print axioms totalHelper_eq_existingHonestHelper
set_option pp.fullNames true in
#print axioms totalHelper_sum_eq_zero
set_option pp.fullNames true in
#print axioms totalHelper_inactive_eq_zero
set_option pp.fullNames true in
#print axioms totalHelper_inactive_sum_eq_zero
end
end R0P.HvzkModel
