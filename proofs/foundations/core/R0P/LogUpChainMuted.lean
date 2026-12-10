import R0P.CopyMuted
import R0P.SemClosed
import R0P.SemD2

/-! Part A (A3) & Obligation 2: LogUp soundness chain L1–L5 and freshly derived
muted-pole bad-event bound for the muted copy residual.

Obligation 2 defines `mutedPoleBad` directly from the muted formula: the event
that `copyDenomProd = Pden * Cden = 0` on some active copy row (turning the
muted copy check into `0 = 0`). Off `mutedPoleBad`:
- every active row's four slot denominators are nonzero, so `CHolds copyFamily`
  implies `CHolds copyFamilyUnmuted` and the active-row reciprocal identity;
- `chi ∉ poleSet t lam` (and hence `chi ∉ valueSet pub t lam`), because every
  link endpoint row is active (`copyLinks_endpoints_active`) and unique in its
  `(row, slot)` (`copy_producer_slots_nodup`, `copy_consumer_slots_nodup`).

Cardinality and probability mass (freshly derived from `mutedPoleBad`):
- Every `chi` with `mutedPoleBad pub t lam chi` lies in `{0} ∪ poleSet t lam`,
  which has cardinality `≤ 1 + 2 * 136 = 273` per candidate trace.
- Across the `≤ 100` round-1 candidates (`R0P.SemSource.candidates`), the muted
  pole bad event has cardinality `≤ 27,300` and `semChal` mass
  `≤ 27,300 * (1 + deltaQ) / P^4`, tightly bracketed by
  `0.0016272 · 2^-100 ≤ 27,300 * atom ≤ 0.0016273 · 2^-100`, matching the old
  unmuted pole bound `100 * (1 + 272) * atom`.
- Combined with the `≤ 271` numerator roots (`mutedChiRoundBad`), the full
  χ-round bad set still has cardinality `≤ 544` per candidate (`≤ 54,400` across
  `≤ 100` candidates, `≤ 0.003243 · 2^-100`). -/
set_option autoImplicit false
namespace R0P.HvzkModel
open R0P Sumcheck
variable {K : Type} [Field K]

noncomputable section
open Classical

/-! ## Muted LogUp soundness (compatible with `R0P.BadLogUp`) -/

/-- Muted L1: off `{0} ∪ poleSet t lam`, `CHolds copyFamilyMuted` gives the
enabled reciprocal row identity. -/
abbrev LogUpL1Muted (pub : Public K) (t : Trace K) (lam chi : K) : Prop :=
  LogUpL1 pub t lam chi

theorem logupL1_muted (pub : Public K) (A : Trace K) (lam chi : K) :
    LogUpL1Muted pub A lam chi :=
  logupL1 pub A lam chi

/-- Muted LogUpStep: identical to `R0P.LogUpStep` with production muted `copyFamily`. -/
abbrev LogUpStepMuted (pub : Public K) (t : Trace K) (Bad : K → K → Prop)
    (H1 inact : (Fin 10 → Bool) → K) : Prop :=
  LogUpStep pub t Bad H1 inact

theorem logup_step_muted_of (pub : Public K) (t : Trace K)
    (h1 : ∀ lam chi, LogUpL1Muted pub t lam chi)
    (h2 : ∀ lam chi, LogUpL2 pub t lam chi)
    (h3 : ∀ lam chi, LogUpL3 pub t lam chi)
    (h4 : ∀ lam, LogUpL4 pub t lam)
    (h5 : LogUpL5 pub t)
    (H1 inact : (Fin 10 → Bool) → K)
    (hS1 : bsumB 10 H1 = ∑ b : Fin 1024, t 26 b)
    (hS2 : bsumB 10 inact = ∑ b ∈ copyInactiveRows, t 26 b) :
    LogUpStepMuted pub t (BadLogUp pub t) H1 inact :=
  logup_step_of pub t h1 h2 h3 h4 h5 H1 inact hS1 hS2

theorem logup_step_muted (P : Nat) [CharP K P] (hP : P = 2 ^ 31 - 1)
    (pub : Public K) (t : Trace K) :
    LogUpStepMuted pub t (BadLogUp pub t) (fun b => t 26 (rowOf b))
      (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)) :=
  logup_step_muted_of pub t
    (fun lam chi => logupL1_muted pub t lam chi)
    (fun lam chi => logupL2 pub t lam chi)
    (fun lam chi => logupL3 pub t lam chi)
    (fun lam => logupL4 P hP pub t lam)
    (logupL5 P hP pub t)
    _ _ (lane_h1_sum t) (lane_inactive_sum t)

/-- Production lane map (lane 28 is production muted `copyFamily`). -/
abbrev laneOfMuted (t : Trace K) (pub : Public K) (lam chi : K)
    {F : Subfield K} (B : PackBasis F) : Fin 29 → (Fin 10 → Bool) → K :=
  laneOf t pub lam chi B

theorem laneOfMuted_zero_iff_of_off_pole (F : Subfield K) (B : PackBasis F)
    (pub : Public K) (lam chi : K) (t : Trace K)
    (hA : BaseTyped F t) (hpub : PublicBase F pub)
    (_hchi : chi ≠ 0) (_hpole : chi ∉ poleSet t lam) :
    (∀ i b, laneOfMuted t pub lam chi B i b = 0) ↔ ProductionHolds pub lam chi t :=
  lanes_zero_iff_holds F B pub lam chi t hA hpub

theorem semantic_sound_muted (P : Nat) [CharP K P] (hP : P = 2 ^ 31 - 1)
    (F : Subfield K) (B : PackBasis F) (pub : Public K) (t : Trace K)
    (hA : BaseTyped F t) (hpub : PublicBase F pub)
    (lam chi θ μ : K) (zc : Fin 10 → K)
    (hlc : ¬ BadLogUp pub t lam chi)
    (G : (Fin 10 → K) → K) (polys : Fin 10 → Polynomial K) (α : Fin 10 → K)
    (hG : ∀ b, G (ofBool b) = eqwB 10 zc b * lanesComp θ (laneOfMuted t pub lam chi B) b +
      μ * t 26 (rowOf b) +
      μ ^ 2 * ((1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)))
    (hdeg : IndDeg 27 10 G) (hacc : accept 27 10 G 0 polys α)
    (hα : ¬ BadAlpha 27 10 G polys α)
    (hμ : ¬ BadMu (mle 10 (lanesComp θ (laneOfMuted t pub lam chi B)) zc)
      (bsumB 10 (fun b => t 26 (rowOf b)))
      (bsumB 10 (fun b =>
        (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b))) μ)
    (hzc : ¬ BadZc (lanesComp θ (laneOfMuted t pub lam chi B)) zc)
    (hθ : ¬ BadTheta (laneOfMuted t pub lam chi B) θ) :
    ProductionHolds pub lam chi t ∧ CopyLinkBalance pub t :=
  semantic_sound_closed P hP F B pub t hA hpub lam chi θ μ zc hlc G polys α hG hdeg hacc
    hα hμ hzc hθ

theorem semantic_extraction_muted (P : Nat) [CharP K P] (hP : P = 2 ^ 31 - 1)
    (F : Subfield K) (B : PackBasis F) (pub : Public K) (t : Trace K)
    (hA : BaseTyped F t) (hpub : PublicBase F pub)
    (lam chi θ μ : K) (zc : Fin 10 → K)
    (hlc : ¬ BadLogUp pub t lam chi)
    (G : (Fin 10 → K) → K) (polys : Fin 10 → Polynomial K) (α : Fin 10 → K)
    (hG : ∀ b, G (ofBool b) = eqwB 10 zc b * lanesComp θ (laneOfMuted t pub lam chi B) b +
      μ * t 26 (rowOf b) +
      μ ^ 2 * ((1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)))
    (hdeg : IndDeg 27 10 G) (hacc : accept 27 10 G 0 polys α)
    (hα : ¬ BadAlpha 27 10 G polys α)
    (hμ : ¬ BadMu (mle 10 (lanesComp θ (laneOfMuted t pub lam chi B)) zc)
      (bsumB 10 (fun b => t 26 (rowOf b)))
      (bsumB 10 (fun b =>
        (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b))) μ)
    (hzc : ¬ BadZc (lanesComp θ (laneOfMuted t pub lam chi B)) zc)
    (hθ : ¬ BadTheta (laneOfMuted t pub lam chi B) θ) :
    InputNoteExtracted pub t :=
  semantic_extraction_closed P hP F B pub t hA hpub lam chi θ μ zc hlc G polys α hG hdeg hacc
    hα hμ hzc hθ

/-! ## Obligation 2: Fresh muted-pole bad-event derivation and probability mass -/

/-- Obligation 2 bad event, defined directly from the muted copy formula:
the set of `chi` where `copyDenomProd = Pden * Cden = 0` on some active row,
causing the muted copy check on that row to read `0 = 0`. -/
def mutedPoleBad (pub : Public K) (t : Trace K) (lam chi : K) : Prop :=
  ∃ b : Fin 1024, CopyActiveRow b ∧ copyDenomProd (copyRowsAt pub lam t b) chi = 0

/-- Off `mutedPoleBad`, the muted copy family is equivalent to the unmuted copy family. -/
theorem copy_holds_iff_unmuted_of_not_mutedPoleBad (pub : Public K) (t : Trace K) (lam chi : K)
    (hnot : ¬ mutedPoleBad pub t lam chi) :
    CHolds copyFamily pub lam chi t ↔ CHolds copyFamilyUnmuted pub lam chi t := by
  rw [copy_holds_iff, copy_holds_unmuted_iff]
  constructor
  · intro h b hb
    have hden : copyDenomProd (copyRowsAt pub lam t b) chi ≠ 0 :=
      fun h0 => hnot ⟨b, hb, h0⟩
    exact (h b hb).resolve_left hden
  · intro h b hb
    exact Or.inr (h b hb)

/-- Every pole in `poleSet t lam` triggers `mutedPoleBad` (since every link endpoint
row is active and occupies a unique `(row, slot)`). -/
theorem poleSet_mem_imp_mutedPoleBad (pub : Public K) (t : Trace K) (lam chi : K)
    (hp : chi ∈ poleSet t lam) :
    mutedPoleBad pub t lam chi := by
  simp only [poleSet, List.mem_toFinset, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨l, hl, hval⟩ | ⟨l, hl, hval⟩
  · refine ⟨l.producer.row, (copyLinks_endpoints_active l hl).1, ?_⟩
    have hrow := copyRowValues_producer_of_mem t lam l hl
    have hsub : chi - copyRowValues t lam l.producer.row CopyLink.producer l.producer.slot = 0 := by
      rw [hrow, hval, sub_self]
    unfold copyDenomProd copyRowsAt
    rcases hs : l.producer.slot with ⟨s, hs'⟩
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · have h0 : chi - copyRowValues t lam l.producer.row CopyLink.producer 0 = 0 := by
        simpa [hs] using hsub
      simp [h0]
    · have h1 : chi - copyRowValues t lam l.producer.row CopyLink.producer 1 = 0 := by
        simpa [hs] using hsub
      simp [h1]
  · refine ⟨l.consumer.row, (copyLinks_endpoints_active l hl).2, ?_⟩
    have hrow := copyRowValues_consumer_of_mem t lam l hl
    have hsub : chi - copyRowValues t lam l.consumer.row CopyLink.consumer l.consumer.slot = 0 := by
      rw [hrow, hval, sub_self]
    unfold copyDenomProd copyRowsAt
    rcases hs : l.consumer.slot with ⟨s, hs'⟩
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · have h0 : chi - copyRowValues t lam l.consumer.row CopyLink.consumer 0 = 0 := by
        simpa [hs] using hsub
      simp [h0]
    · have h1 : chi - copyRowValues t lam l.consumer.row CopyLink.consumer 1 = 0 := by
        simpa [hs] using hsub
      simp [h1]

/-- Every `chi` triggering `mutedPoleBad` lies in `{0} ∪ poleSet t lam`. -/
theorem mutedPoleBad_imp_zero_or_poleSet (pub : Public K) (t : Trace K) (lam chi : K)
    (hm : mutedPoleBad pub t lam chi) :
    chi = 0 ∨ chi ∈ poleSet t lam := by
  obtain ⟨b, _, hzero⟩ := hm
  exact copyDenomProd_eq_zero_imp_bad pub t lam chi b hzero

private theorem copyLinks_no_consumer_11_1_check :
    copyLinks.all (fun l => decide (¬ (l.consumer.row = 11 ∧ l.consumer.slot = 1))) = true := by
  decide

private theorem copyLinks_no_consumer_11_1 (l : CopyLink) (hl : l ∈ copyLinks) :
    ¬ (l.consumer.row = 11 ∧ l.consumer.slot = 1) := by
  have h := List.all_eq_true.mp copyLinks_no_consumer_11_1_check l hl
  exact of_decide_eq_true h

/-- `chi = 0` always triggers `mutedPoleBad`, because active row `11` has an empty consumer slot 1. -/
theorem mutedPoleBad_zero (pub : Public K) (t : Trace K) (lam : K) :
    mutedPoleBad pub t lam 0 := by
  refine ⟨11, by change (6144 : Nat).testBit 11 = true; decide, ?_⟩
  have hslot : copyRowValues t lam 11 CopyLink.consumer 1 = 0 := by
    unfold copyRowValues
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact if_neg (copyLinks_no_consumer_11_1 l hl)
  unfold copyDenomProd copyRowsAt
  simp [hslot]

/-- Exact characterization of the muted-copy pole bad event: `Pden * Cden = 0` on some active row
holds if and only if `chi = 0 ∨ chi ∈ poleSet t lam`. -/
theorem mutedPoleBad_iff_zero_or_poleSet (pub : Public K) (t : Trace K) (lam chi : K) :
    mutedPoleBad pub t lam chi ↔ chi = 0 ∨ chi ∈ poleSet t lam := by
  constructor
  · exact mutedPoleBad_imp_zero_or_poleSet pub t lam chi
  · rintro (rfl | hp)
    · exact mutedPoleBad_zero pub t lam
    · exact poleSet_mem_imp_mutedPoleBad pub t lam chi hp

/-- Direct cardinality bound for `mutedPoleBad` per candidate trace: at most `273` values of `chi`
(`0` for empty slots plus at most `2 * 136 = 272` link endpoint values). -/
theorem mutedPoleBad_card_le_273 [Fintype K] (pub : Public K) (t : Trace K) (lam : K) :
    (Finset.univ.filter (mutedPoleBad pub t lam)).card ≤ 273 := by
  have hlen : copyLinks.length = 136 := by
    have h := congrArg List.length copy_tags_indexed
    simpa using h
  have hpole : (poleSet t lam).card ≤ 272 := by
    unfold poleSet
    calc
      (copyLinks.map (prodVal t lam) ++ copyLinks.map (consVal t lam)).toFinset.card
          ≤ (copyLinks.map (prodVal t lam) ++ copyLinks.map (consVal t lam)).length :=
        List.toFinset_card_le _
      _ = copyLinks.length + copyLinks.length := by simp
      _ = 272 := by rw [hlen]
  have hsub : Finset.univ.filter (mutedPoleBad pub t lam) ⊆ ({0} : Finset K) ∪ poleSet t lam := by
    intro chi hchi
    have hm := (Finset.mem_filter.mp hchi).2
    rcases mutedPoleBad_imp_zero_or_poleSet pub t lam chi hm with h0 | hp
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr h0)
    · exact Finset.mem_union_right _ hp
  calc
    (Finset.univ.filter (mutedPoleBad pub t lam)).card
        ≤ (({0} : Finset K) ∪ poleSet t lam).card := Finset.card_le_card hsub
    _ ≤ ({0} : Finset K).card + (poleSet t lam).card := Finset.card_union_le _ _
    _ ≤ 1 + 272 := by simp only [Finset.card_singleton]; omega
    _ = 273 := by norm_num

/-- Muted χ-round bad event: either the muted denominator product vanishes on an active row
(`mutedPoleBad`) or the partial-fraction numerator vanishes at `chi`. -/
def mutedChiRoundBad (pub : Public K) (t : Trace K) (lam chi : K) : Prop :=
  mutedPoleBad pub t lam chi ∨
    (numer (valueSet pub t lam) (signedCount pub t lam) ≠ 0 ∧
      (numer (valueSet pub t lam) (signedCount pub t lam)).eval chi = 0)

/-- The muted χ-round bad event coincides pointwise with `R0P.chiRoundBad`. -/
theorem mutedChiRoundBad_iff_chiRoundBad (pub : Public K) (t : Trace K) (lam chi : K) :
    mutedChiRoundBad pub t lam chi ↔ chiRoundBad pub t lam chi := by
  unfold mutedChiRoundBad chiRoundBad
  rw [mutedPoleBad_iff_zero_or_poleSet, or_assoc]

/-- Per-candidate cardinality of `mutedChiRoundBad`: `≤ 273 + 271 = 544`, matching
`R0P.SemSource.semRoundBudget 1 = 544`. -/
theorem mutedChiRoundBad_card_le_544 [Fintype K] (pub : Public K) (t : Trace K) (lam : K) :
    (Finset.univ.filter (mutedChiRoundBad pub t lam)).card ≤ 544 := by
  let D := valueSet pub t lam
  let m := signedCount pub t lam
  let N := numer D m
  let R := N.roots.toFinset
  have hD : D.card ≤ 272 := by
    unfold D valueSet
    calc
      ((enabledLinks pub).map (prodVal t lam) ++ (enabledLinks pub).map (consVal t lam)).toFinset.card
          ≤ ((enabledLinks pub).map (prodVal t lam) ++ (enabledLinks pub).map (consVal t lam)).length :=
        List.toFinset_card_le _
      _ = (enabledLinks pub).length + (enabledLinks pub).length := by simp
      _ ≤ 272 := by have h := copy_enabled_endpoints_le pub; unfold enabledLinks; omega
  have hroot : R.card ≤ 271 := by
    by_cases hN : N = 0
    · simp [R, N, hN]
    · have hb := numer_nonzero_bounds D m hN
      have hcard : R.card ≤ N.roots.card := Multiset.toFinset_card_le N.roots
      have hroots : N.roots.card ≤ D.card - 1 := hb.2
      omega
  have hsub : Finset.univ.filter (mutedChiRoundBad pub t lam) ⊆
      Finset.univ.filter (mutedPoleBad pub t lam) ∪ R := by
    intro chi hchi
    rcases (Finset.mem_filter.mp hchi).2 with hm | hnum
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    · apply Finset.mem_union_right
      change chi ∈ N.roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hnum.1]
      exact hnum.2
  calc
    (Finset.univ.filter (mutedChiRoundBad pub t lam)).card
        ≤ (Finset.univ.filter (mutedPoleBad pub t lam) ∪ R).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (mutedPoleBad pub t lam)).card + R.card := Finset.card_union_le _ _
    _ ≤ 273 + 271 := Nat.add_le_add (mutedPoleBad_card_le_273 pub t lam) hroot
    _ = 544 := by norm_num

/-- Soundness of the muted copy formula directly off `mutedChiRoundBad` (without reusing the unmuted
pole predicate): if `¬ mutedChiRoundBad pub t lam chi`, `¬ lambdaRoundBad pub t lam`,
`CHolds copyFamily`, and the two helper sums vanish, then `CopyLinkBalance pub t` holds. -/
theorem logup_step_of_not_mutedChiRoundBad (P : Nat) [CharP K P] (hP : P = 2 ^ 31 - 1)
    (pub : Public K) (t : Trace K) (lam chi : K)
    (hmuted : ¬ mutedChiRoundBad pub t lam chi)
    (hlam : ¬ lambdaRoundBad pub t lam)
    (hc : CHolds copyFamily pub lam chi t)
    (hs1 : bsumB 10 (fun b => t 26 (rowOf b)) = 0)
    (hs2 : bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)) = 0) :
    CopyLinkBalance pub t := by
  have hchi_bad : ¬ chiRoundBad pub t lam chi :=
    fun h => hmuted ((mutedChiRoundBad_iff_chiRoundBad pub t lam chi).mpr h)
  have hbad : ¬ BadLogUp pub t lam chi := by
    rw [badLogUp_rounds_iff]
    exact not_or.mpr ⟨hchi_bad, hlam⟩
  exact logup_step_muted P hP pub t lam chi hbad hc hs1 hs2

/-! ## Obligation 2: Concrete `semChal` probability mass as multiples of `2^-100` -/

section ConcreteMass
open R0P.SemSource R0C.ModuloCounting AspisWideTower AspisCircleGroupOrder
open AspisV8R19.MemoizedProgramLaw AspisV8R19.SourceDuplexStep AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open FS R0C.SemStatement

/-- Single-candidate sampler mass of `mutedPoleBad` under `semChal`. -/
theorem mutedPoleBad_semChal_mass (pub : Public WideExact) (t : Trace WideExact) (lam : WideExact) :
    mean (fun s : State => indicator (mutedPoleBad pub t lam (semChal s))) ≤
      273 * ((1 + deltaQ) / (P ^ 4 : ℚ)) := by
  let bad : Finset WideExact := Finset.univ.filter (mutedPoleBad pub t lam)
  have hmem : ∀ s : State, mutedPoleBad pub t lam (semChal s) ↔ semChal s ∈ bad := by
    intro s; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : (bad.card : ℚ) ≤ 273 := by
    exact_mod_cast mutedPoleBad_card_le_273 pub t lam
  calc
    mean (fun s : State => indicator (mutedPoleBad pub t lam (semChal s)))
        = mean (fun s : State => indicator (semChal s ∈ bad)) :=
      mean_congr (fun s => indicator_iff (hmem s))
    _ ≤ bad.card * ((1 + deltaQ) / (P ^ 4 : ℚ)) := semChal_event bad
    _ ≤ 273 * ((1 + deltaQ) / (P ^ 4 : ℚ)) := by
      apply mul_le_mul_of_nonneg_right hcard
      apply div_nonneg
      · linarith [deltaQ_nonneg]
      · positivity

/-- Round-1 union over the `≤ 100` committed candidate traces: cardinality `≤ 27,300` and
`semChal` mass `≤ 27,300 * (1 + deltaQ) / P^4`. -/
theorem mutedPoleBad_round1_semChal_mass {Sfield : Fin 29 → Subfield WideExact}
    (Q : Prefix WideExact WideExact (TypedContext WideExact Sfield) (SemMsg WideExact))
    (sm : SemMsg WideExact) (lam : WideExact) :
    mean (fun s : State => indicator (∃ t ∈ candidates Q.statement Q.rounds sm,
        mutedPoleBad Q.statement.pub t lam (semChal s))) ≤
      27300 * ((1 + deltaQ) / (P ^ 4 : ℚ)) := by
  let per : Trace WideExact → Finset WideExact :=
    fun t => Finset.univ.filter (mutedPoleBad Q.statement.pub t lam)
  let bad : Finset WideExact := (candidates Q.statement Q.rounds sm).biUnion per
  have hmem : ∀ s : State,
      (∃ t ∈ candidates Q.statement Q.rounds sm, mutedPoleBad Q.statement.pub t lam (semChal s)) ↔
        semChal s ∈ bad := by
    intro s
    simp only [bad, per, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard_nat : bad.card ≤ 27300 := by
    calc
      bad.card ≤ ∑ t ∈ candidates Q.statement Q.rounds sm, (per t).card := Finset.card_biUnion_le
      _ ≤ (candidates Q.statement Q.rounds sm).card • 273 :=
        Finset.sum_le_card_nsmul _ _ _ (fun t _ => mutedPoleBad_card_le_273 Q.statement.pub t lam)
      _ = (candidates Q.statement Q.rounds sm).card * 273 := smul_eq_mul _ _
      _ ≤ 100 * 273 := Nat.mul_le_mul_right 273 (candidates_card Q.statement Q.rounds sm)
      _ = 27300 := by norm_num
  have hcard : (bad.card : ℚ) ≤ 27300 := by exact_mod_cast hcard_nat
  calc
    mean (fun s : State => indicator (∃ t ∈ candidates Q.statement Q.rounds sm,
        mutedPoleBad Q.statement.pub t lam (semChal s)))
        = mean (fun s : State => indicator (semChal s ∈ bad)) :=
      mean_congr (fun s => indicator_iff (hmem s))
    _ ≤ bad.card * ((1 + deltaQ) / (P ^ 4 : ℚ)) := semChal_event bad
    _ ≤ 27300 * ((1 + deltaQ) / (P ^ 4 : ℚ)) := by
      apply mul_le_mul_of_nonneg_right hcard
      apply div_nonneg
      · linarith [deltaQ_nonneg]
      · positivity

/-- Full muted χ-round bad event across `≤ 100` candidates: `semChal` mass
`≤ 54,400 * (1 + deltaQ) / P^4`, identical to `LiteralClassifier.budget 1`. -/
theorem mutedChiRoundBad_round1_semChal_mass {Sfield : Fin 29 → Subfield WideExact}
    (Q : Prefix WideExact WideExact (TypedContext WideExact Sfield) (SemMsg WideExact))
    (sm : SemMsg WideExact) (lam : WideExact) :
    mean (fun s : State => indicator (∃ t ∈ candidates Q.statement Q.rounds sm,
        mutedChiRoundBad Q.statement.pub t lam (semChal s))) ≤
      54400 * ((1 + deltaQ) / (P ^ 4 : ℚ)) := by
  let per : Trace WideExact → Finset WideExact :=
    fun t => Finset.univ.filter (mutedChiRoundBad Q.statement.pub t lam)
  let bad : Finset WideExact := (candidates Q.statement Q.rounds sm).biUnion per
  have hmem : ∀ s : State,
      (∃ t ∈ candidates Q.statement Q.rounds sm, mutedChiRoundBad Q.statement.pub t lam (semChal s)) ↔
        semChal s ∈ bad := by
    intro s
    simp only [bad, per, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard_nat : bad.card ≤ 54400 := by
    calc
      bad.card ≤ ∑ t ∈ candidates Q.statement Q.rounds sm, (per t).card := Finset.card_biUnion_le
      _ ≤ (candidates Q.statement Q.rounds sm).card • 544 :=
        Finset.sum_le_card_nsmul _ _ _ (fun t _ => mutedChiRoundBad_card_le_544 Q.statement.pub t lam)
      _ = (candidates Q.statement Q.rounds sm).card * 544 := smul_eq_mul _ _
      _ ≤ 100 * 544 := Nat.mul_le_mul_right 544 (candidates_card Q.statement Q.rounds sm)
      _ = 54400 := by norm_num
  have hcard : (bad.card : ℚ) ≤ 54400 := by exact_mod_cast hcard_nat
  calc
    mean (fun s : State => indicator (∃ t ∈ candidates Q.statement Q.rounds sm,
        mutedChiRoundBad Q.statement.pub t lam (semChal s)))
        = mean (fun s : State => indicator (semChal s ∈ bad)) :=
      mean_congr (fun s => indicator_iff (hmem s))
    _ ≤ bad.card * ((1 + deltaQ) / (P ^ 4 : ℚ)) := semChal_event bad
    _ ≤ 54400 * ((1 + deltaQ) / (P ^ 4 : ℚ)) := by
      apply mul_le_mul_of_nonneg_right hcard
      apply div_nonneg
      · linarith [deltaQ_nonneg]
      · positivity

/-- Single-candidate muted pole bound as a multiple of `2^-100`: `≤ 0.0000163 · 2^-100`. -/
theorem mutedPoleBad_single_le_two_neg_100 :
    273 * ((1 + deltaQ) / (P ^ 4 : ℚ)) ≤ 163 / (10000000 * (2 : ℚ) ^ 100) := by
  unfold deltaQ
  norm_num [P]

/-- Round-1 muted pole bound (100 candidates) lower bracket: `≥ 0.0016272 · 2^-100`. -/
theorem mutedPoleBad_round1_ge_two_neg_100 :
    16272 / (10000000 * (2 : ℚ) ^ 100) ≤ 27300 * ((1 + deltaQ) / (P ^ 4 : ℚ)) := by
  unfold deltaQ
  norm_num [P]

/-- Round-1 muted pole bound (100 candidates) upper bracket: `≤ 0.0016273 · 2^-100`. -/
theorem mutedPoleBad_round1_le_two_neg_100 :
    27300 * ((1 + deltaQ) / (P ^ 4 : ℚ)) ≤ 16273 / (10000000 * (2 : ℚ) ^ 100) := by
  unfold deltaQ
  norm_num [P]

/-- Exact equality between the new muted pole term (`273 * 100`) and the old unmuted pole term
(`(1 + 272) * 100`). -/
theorem mutedPoleBad_round1_eq_old_pole_bound :
    (27300 : ℚ) * ((1 + deltaQ) / (P ^ 4 : ℚ)) =
      (100 * (1 + 272) : ℚ) * ((1 + deltaQ) / (P ^ 4 : ℚ)) := by
  norm_num

/-- Full muted χ-round bound (pole + numerator roots, 100 candidates): `≤ 0.003243 · 2^-100`. -/
theorem mutedChiRoundBad_round1_le_two_neg_100 :
    54400 * ((1 + deltaQ) / (P ^ 4 : ℚ)) ≤ 3243 / (1000000 * (2 : ℚ) ^ 100) := by
  unfold deltaQ
  norm_num [P]

/-- 25-row semantic verifier-charge pole share: `0.04068 · 2^-100 ≤ 25 * 27300 * atom ≤ 0.04069 · 2^-100`. -/
theorem mutedPoleBad_25rows_bracket_two_neg_100 :
    4068 / (100000 * (2 : ℚ) ^ 100) ≤ 25 * (27300 * ((1 + deltaQ) / (P ^ 4 : ℚ))) ∧
      25 * (27300 * ((1 + deltaQ) / (P ^ 4 : ℚ))) ≤ 4069 / (100000 * (2 : ℚ) ^ 100) := by
  unfold deltaQ
  constructor <;> norm_num [P]

end ConcreteMass

set_option pp.fullNames true in
#print axioms logupL1_muted
set_option pp.fullNames true in
#print axioms logup_step_muted_of
set_option pp.fullNames true in
#print axioms logup_step_muted
set_option pp.fullNames true in
#print axioms laneOfMuted_zero_iff_of_off_pole
set_option pp.fullNames true in
#print axioms semantic_sound_muted
set_option pp.fullNames true in
#print axioms semantic_extraction_muted
set_option pp.fullNames true in
#print axioms copy_holds_iff_unmuted_of_not_mutedPoleBad
set_option pp.fullNames true in
#print axioms poleSet_mem_imp_mutedPoleBad
set_option pp.fullNames true in
#print axioms mutedPoleBad_imp_zero_or_poleSet
set_option pp.fullNames true in
#print axioms mutedPoleBad_card_le_273
set_option pp.fullNames true in
#print axioms mutedChiRoundBad_card_le_544
set_option pp.fullNames true in
#print axioms logup_step_of_not_mutedChiRoundBad
set_option pp.fullNames true in
#print axioms mutedPoleBad_semChal_mass
set_option pp.fullNames true in
#print axioms mutedPoleBad_round1_semChal_mass
set_option pp.fullNames true in
#print axioms mutedChiRoundBad_round1_semChal_mass
set_option pp.fullNames true in
#print axioms mutedPoleBad_single_le_two_neg_100
set_option pp.fullNames true in
#print axioms mutedPoleBad_round1_ge_two_neg_100
set_option pp.fullNames true in
#print axioms mutedPoleBad_round1_le_two_neg_100
set_option pp.fullNames true in
#print axioms mutedPoleBad_round1_eq_old_pole_bound
set_option pp.fullNames true in
#print axioms mutedChiRoundBad_round1_le_two_neg_100
set_option pp.fullNames true in
#print axioms mutedPoleBad_25rows_bracket_two_neg_100
end
end R0P.HvzkModel
