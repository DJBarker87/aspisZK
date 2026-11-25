import GuardChartPivotTie

/-! The specification's scheduled search is linear rank (spec14).

`PTOP.EndLink.searchColumns` inserts the columns one at a time: each column is reduced against the
stored pivots in ascending row order (`reduceColumn`), its first nonzero row is the new pivot, and
the stored vector is normalised to a leading one (`insertColumn`).  This is ordinary echelon
elimination with the pivot chosen AFTER reduction, so it is not a fixed-order search that can
refuse a swap: it reports the true linear rank.  The fixed-schedule notion is `scheduledChart`,
which `searchColumns` does not use.

Main results (over any field `k`, any number of rows):
* `searchColumns_rank_eq`: `(searchColumns cols).rank = finrank k (span {v | v ∈ cols})`.
* `searchColumns_rank_ofFn`: for `Fin n` columns it is `Matrix.rank` of the column matrix.
* `searchRankIsLinearRank`: discharges the hypothesis `GuardChartPivot.SearchRankIsLinearRank`
  of GuardChartPivotTie for every `GuardMatrices`.
Source helper statements only; nothing here is attached to the implementation. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace PTOP.SearchRank
open PTOP.EndLink (SearchState emptyState reduceColumn insertColumn searchColumns GuardMatrices G4a G4b G4d)
open PTOP.EndLinkPivot (G4aAt)
open Module
attribute [local instance] Classical.propDecidable Classical.decEq

variable {k : Type*} [Field k] {rows : ℕ} {b : SearchState k rows}

/-- One reduction step of `reduceColumn`. -/
def stepR (b : SearchState k rows) (w : Fin rows → k) (p : Fin rows) : Fin rows → k :=
  if b.used p then fun j => if p.val ≤ j.val then w j - w p * b.basis p j else w j else w

theorem reduceColumn_eq (b : SearchState k rows) (v : Fin rows → k) :
    reduceColumn b v = (List.finRange rows).foldl (stepR b) v := rfl

/-- Invariant: every used pivot vector has a leading one at its pivot row and zeros before it;
the rank counter is the number of used rows. -/
structure Inv (b : SearchState k rows) : Prop where
  lead : ∀ p, b.used p = true → b.basis p p = 1 ∧ ∀ j : Fin rows, j < p → b.basis p j = 0
  card : b.rank = (Finset.univ.filter fun p => b.used p = true).card

/-- Span of the stored pivot vectors. -/
def bspan (b : SearchState k rows) : Submodule k (Fin rows → k) :=
  Submodule.span k (b.basis '' {p | b.used p = true})

theorem inv_empty : Inv (emptyState k rows) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp [emptyState] at hp
  · simp [emptyState]

theorem bspan_empty : bspan (emptyState k rows) = ⊥ := by
  simp [bspan, emptyState]

theorem stepR_sub_mem (h : Inv b) (w : Fin rows → k) (p : Fin rows) :
    stepR b w p - w ∈ bspan b := by
  unfold stepR
  by_cases hu : b.used p = true
  · rw [if_pos hu]
    have hfun : (fun j => if p.val ≤ j.val then w j - w p * b.basis p j else w j) - w
        = (-(w p)) • b.basis p := by
      funext j
      by_cases hj : p.val ≤ j.val
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [if_pos hj]; ring
      · have h0 := (h.lead p hu).2 j (Fin.lt_def.mpr (by omega))
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [if_neg hj, h0]; ring
    rw [hfun]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hu, rfl⟩)
  · rw [if_neg hu]; simp

theorem foldl_sub_mem (h : Inv b) :
    ∀ (L : List (Fin rows)) (w : Fin rows → k), L.foldl (stepR b) w - w ∈ bspan b
  | [], w => by simp
  | a :: L, w => by
      rw [List.foldl_cons]
      have h1 := foldl_sub_mem h L (stepR b w a)
      have h2 := stepR_sub_mem h w a
      have h3 := Submodule.add_mem _ h1 h2
      rwa [sub_add_sub_cancel] at h3

theorem stepR_apply_lt (b : SearchState k rows) (w : Fin rows → k) {p a : Fin rows} (h : a < p) :
    stepR b w p a = w a := by
  unfold stepR
  by_cases hu : b.used p = true
  · rw [if_pos hu]
    rw [if_neg (by rw [Fin.lt_def] at h; omega)]
  · rw [if_neg hu]

theorem stepR_self (h : Inv b) {p : Fin rows} (hu : b.used p = true) (w : Fin rows → k) :
    stepR b w p p = 0 := by
  unfold stepR
  rw [if_pos hu]
  rw [if_pos le_rfl, (h.lead p hu).1]
  simp

theorem foldl_coord (b : SearchState k rows) (a : Fin rows) :
    ∀ (L : List (Fin rows)) (w : Fin rows → k), (∀ q ∈ L, a < q) →
      L.foldl (stepR b) w a = w a
  | [], w, _ => rfl
  | q :: L, w, hL => by
      rw [List.foldl_cons,
        foldl_coord b a L _ (fun r hr => hL r (List.mem_cons_of_mem _ hr)),
        stepR_apply_lt b w (hL q (by simp))]

theorem foldl_zero (h : Inv b) :
    ∀ (L : List (Fin rows)), L.Pairwise (· < ·) → ∀ (w : Fin rows → k) (p : Fin rows),
      p ∈ L → b.used p = true → L.foldl (stepR b) w p = 0
  | [], _, w, p, hp, _ => by simp at hp
  | a :: L, hpw, w, p, hp, hu => by
      rw [List.pairwise_cons] at hpw
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hp with h' | hp'
      · rw [h'] at hu ⊢
        rw [foldl_coord b a L _ hpw.1]
        exact stepR_self h hu w
      · exact foldl_zero h L hpw.2 _ p hp' hu

theorem find_spec (w : Fin rows → k) (p : Fin rows)
    (h : (List.finRange rows).find? (fun q => decide (w q ≠ 0)) = some p) :
    w p ≠ 0 ∧ ∀ q, q < p → w q = 0 := by
  rw [List.find?_eq_some_iff_append] at h
  obtain ⟨hp, as, bs, hl, has⟩ := h
  refine ⟨by simpa using hp, fun q hqp => ?_⟩
  have hpw := List.pairwise_lt_finRange rows
  rw [hl] at hpw
  have hq : q ∈ as ++ p :: bs := hl ▸ List.mem_finRange q
  rcases List.mem_append.mp hq with hqa | hqb
  · have := has q hqa
    simpa using this
  · exfalso
    have hpb := (List.pairwise_append.mp hpw).2.1
    rcases List.mem_cons.mp hqb with h' | hqb'
    · rw [h'] at hqp; exact lt_irrefl _ hqp
    · have := (List.pairwise_cons.mp hpb).1 q hqb'
      exact lt_asymm hqp this

theorem insert_step (h : Inv b) (v : Fin rows → k) :
    Inv (insertColumn b v) ∧ bspan (insertColumn b v) = bspan b ⊔ Submodule.span k {v} := by
  have hdiff : reduceColumn b v - v ∈ bspan b := foldl_sub_mem h (List.finRange rows) v
  have hz : ∀ p, b.used p = true → reduceColumn b v p = 0 := fun p hu =>
    foldl_zero h _ (List.pairwise_lt_finRange rows) v p (List.mem_finRange p) hu
  unfold insertColumn
  dsimp only
  generalize reduceColumn b v = w at hdiff hz ⊢
  split
  · next hnone =>
    refine ⟨h, ?_⟩
    have hw0 : w = 0 := by
      funext j
      have := List.find?_eq_none.mp hnone j (List.mem_finRange j)
      simpa using this
    rw [hw0] at hdiff
    have hv : v ∈ bspan b := by
      have := Submodule.neg_mem _ hdiff
      simpa using this
    exact (sup_eq_left.mpr (by rwa [Submodule.span_singleton_le_iff_mem])).symm
  · next p hsome =>
    obtain ⟨hp, hlt⟩ := find_spec w p hsome
    have hup : b.used p = false := by
      by_contra hc
      have : b.used p = true := by simpa using hc
      exact hp (hz p this)
    let nb : Fin rows → k := fun j => if p.val ≤ j.val then (w p)⁻¹ * w j else w j
    have hnb : nb = (w p)⁻¹ • w := by
      funext j
      by_cases hj : p.val ≤ j.val
      · simp only [nb, Pi.smul_apply, smul_eq_mul]
        rw [if_pos hj]
      · have h0 : w j = 0 := hlt j (Fin.lt_def.mpr (by omega))
        simp only [nb, Pi.smul_apply, smul_eq_mul]
        rw [if_neg hj, h0, mul_zero]
    let b' : SearchState k rows :=
      ⟨Function.update b.basis p nb, Function.update b.used p true, b.rank + 1⟩
    show Inv b' ∧ bspan b' = bspan b ⊔ Submodule.span k {v}
    have hu1 : b'.used p = true := by simp [b']
    have hu2 : ∀ q, q ≠ p → b'.used q = b.used q := fun q hq => by simp [b', hq]
    have hb1 : b'.basis p = nb := by simp [b']
    have hb2 : ∀ q, q ≠ p → b'.basis q = b.basis q := fun q hq => by simp [b', hq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro q hq
      by_cases hqp : q = p
      · rw [hqp] at hq ⊢
        rw [hb1]
        refine ⟨?_, fun j hj => ?_⟩
        · simp [nb, hp]
        · have hj' : ¬ p.val ≤ j.val := by rw [Fin.lt_def] at hj; omega
          simp only [nb, if_neg hj']
          exact hlt j hj
      · rw [hu2 q hqp] at hq
        obtain ⟨h1, h2⟩ := h.lead q hq
        rw [hb2 q hqp]
        exact ⟨h1, h2⟩
    · have hfil : (Finset.univ.filter fun q => b'.used q = true) =
          insert p (Finset.univ.filter fun q => b.used q = true) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hqp : q = p
        · rw [hqp]; simp [hu1]
        · rw [hu2 q hqp]; simp [hqp]
      rw [hfil, Finset.card_insert_of_notMem (by simp [hup])]
      show b.rank + 1 = _
      rw [h.card]
    · have himg : b'.basis '' {q | b'.used q = true} =
          insert nb (b.basis '' {q | b.used q = true}) := by
        ext x
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨q, hq, rfl⟩
          by_cases hqp : q = p
          · left; rw [hqp]; exact hb1
          · right; exact ⟨q, by rwa [hu2 q hqp] at hq, (hb2 q hqp).symm⟩
        · rintro (rfl | ⟨q, hq, rfl⟩)
          · exact ⟨p, hu1, hb1⟩
          · have hqp : q ≠ p := fun e => by rw [e, hup] at hq; exact Bool.false_ne_true hq
            exact ⟨q, by rw [hu2 q hqp]; exact hq, hb2 q hqp⟩
      have hsp : bspan b' = Submodule.span k {nb} ⊔ bspan b := by
        unfold bspan; rw [himg, Submodule.span_insert]
      rw [hsp]
      apply le_antisymm
      · apply sup_le
        · rw [Submodule.span_singleton_le_iff_mem, hnb]
          have hwm : w ∈ bspan b ⊔ Submodule.span k {v} := by
            have h1 : w - v ∈ bspan b ⊔ Submodule.span k {v} := Submodule.mem_sup_left hdiff
            have h2 : v ∈ bspan b ⊔ Submodule.span k {v} :=
              Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
            have h3 := Submodule.add_mem _ h1 h2
            simpa using h3
          exact Submodule.smul_mem _ _ hwm
        · exact le_sup_left
      · apply sup_le
        · exact le_sup_right
        · rw [Submodule.span_singleton_le_iff_mem]
          have e : v = (w p) • nb - (w - v) := by
            rw [hnb, smul_smul, mul_inv_cancel₀ hp, one_smul]; abel
          rw [e]
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ _
              (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
            (Submodule.mem_sup_right hdiff)

theorem foldl_step :
    ∀ (cols : List (Fin rows → k)) (b : SearchState k rows), Inv b →
      Inv (cols.foldl insertColumn b) ∧
        bspan (cols.foldl insertColumn b) = bspan b ⊔ Submodule.span k {v | v ∈ cols}
  | [], b, h => by simp [h]
  | c :: cs, b, h => by
      obtain ⟨h1, h2⟩ := insert_step h c
      obtain ⟨h3, h4⟩ := foldl_step cs _ h1
      refine ⟨h3, ?_⟩
      have hset : {v | v ∈ c :: cs} = insert c {v | v ∈ cs} := by ext; simp
      rw [List.foldl_cons, h4, h2, sup_assoc, hset, Submodule.span_insert]

/-- The stored pivot vectors are linearly independent: the rank counter is their span's dimension. -/
theorem inv_rank (h : Inv b) : b.rank = finrank k (bspan b) := by
  have hli : LinearIndependent k (fun i : {p // b.used p = true} => b.basis i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ n : ℕ, ∀ i : {p // b.used p = true}, i.1.val = n → g i = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        have hcoord := congrFun hg i.1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
        rw [Finset.sum_eq_single i] at hcoord
        · rw [(h.lead i.1 i.2).1, mul_one] at hcoord; exact hcoord
        · intro j _ hji
          rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
          · rw [ih j.1.val (by rw [← hi]; exact Fin.lt_def.mp hlt) j rfl, zero_mul]
          · exact absurd (Subtype.ext heq) hji
          · rw [(h.lead j.1 j.2).2 i.1 hgt, mul_zero]
        · intro hn; exact absurd (Finset.mem_univ i) hn
    intro i; exact key _ i rfl
  have hrange : bspan b =
      Submodule.span k (Set.range fun i : {p // b.used p = true} => b.basis i) := by
    unfold bspan; congr 1; ext x; simp
  rw [hrange, finrank_span_eq_card hli, Fintype.card_subtype, h.card]

/-- (1) The scheduled search returns the linear rank of its columns. -/
theorem searchColumns_rank_eq (cols : List (Fin rows → k)) :
    (searchColumns cols).rank = finrank k (Submodule.span k {v | v ∈ cols}) := by
  obtain ⟨h1, h2⟩ := foldl_step cols (emptyState k rows) inv_empty
  have hs : searchColumns cols = cols.foldl insertColumn (emptyState k rows) := rfl
  rw [hs, inv_rank h1, h2, bspan_empty, bot_sup_eq]

/-- Matrix form: `n` columns of length `rows`. -/
theorem searchColumns_rank_ofFn {n : ℕ} (cols : Fin n → Fin rows → k) :
    (searchColumns (List.ofFn cols)).rank =
      (Matrix.of fun (r : Fin rows) (j : Fin n) => cols j r).rank := by
  have hset : {v | v ∈ List.ofFn cols} = Set.range (Matrix.of fun (r : Fin rows) (j : Fin n) => cols j r).col := by
    ext v
    simp only [Set.mem_setOf_eq, List.mem_ofFn, Set.mem_range]
    exact Iff.rfl
  rw [searchColumns_rank_eq, Matrix.rank_eq_finrank_span_cols, hset]

/-- The search rank is at most the number of columns. -/
theorem searchColumns_rank_le {n : ℕ} (cols : Fin n → Fin rows → k) :
    (searchColumns (List.ofFn cols)).rank ≤ n := by
  rw [searchColumns_rank_ofFn]
  simpa using Matrix.rank_le_width (Matrix.of fun (r : Fin rows) (j : Fin n) => cols j r)

section Guards
open PTOP.GuardChartPivot (SearchRankIsLinearRank)
variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- Discharges the hypothesis of GuardChartPivotTie. -/
theorem searchRankIsLinearRank (g : GuardMatrices f K E) : SearchRankIsLinearRank g :=
  searchColumns_rank_ofFn g.padding

theorem G4aAt_iff_linear (pivotRow : Fin 1024) (g : GuardMatrices f K E) :
    G4aAt pivotRow g ↔
      ((∀ j, g.paddingRows j ≠ pivotRow ∧ g.inactive (g.paddingRows j) = true) ∧
        (Matrix.of fun (k : Fin 94) (j : Fin 94) => g.padding j k).rank = 94) := by
  unfold G4aAt
  rw [searchColumns_rank_ofFn g.padding]

theorem G4b_iff_linear (g : GuardMatrices f K E) :
    G4b g ↔ ∀ l, (∃ i, g.semanticLane i = l) →
      (Matrix.of fun (r : Fin 112) (j : Fin 112) => g.own l j r).rank = 112 := by
  unfold G4b
  simp only [searchColumns_rank_ofFn]

theorem G4d_iff_linear (g : GuardMatrices f K E) :
    G4d g ↔ (Matrix.of fun (r : Fin 1084) (j : Fin 1080) => g.residuals j r).rank = 1080 := by
  unfold G4d
  rw [searchColumns_rank_ofFn g.residuals]

/-- G4aAt with `SearchRankIsLinearRank` discharged. -/
theorem G4aAt_iff_carrier_rank' (g : GuardMatrices f K E) (pivotRow : Fin 1024)
    (raw : Fin 1024 → Fin 94 → K) (hE : PTOP.GuardChartPivot.PaddingEntriesAreChart g pivotRow raw)
    (hI : PTOP.GuardChartPivot.PaddingRowsInjective g) :
    G4aAt pivotRow g ↔
      ((∀ j, g.paddingRows j ≠ pivotRow ∧ g.inactive (g.paddingRows j) = true) ∧
        Module.finrank K (LinearMap.range (PTOP.GuardChartPivot.functionals
          (PTOP.GuardChartPivot.paddingSupport g pivotRow) raw)) = 94) :=
  PTOP.GuardChartPivot.G4aAt_iff_carrier_rank g pivotRow raw hE hI (searchRankIsLinearRank g)

end Guards
end PTOP.SearchRank
#print axioms PTOP.SearchRank.insert_step
#print axioms PTOP.SearchRank.inv_rank
#print axioms PTOP.SearchRank.searchColumns_rank_eq
#print axioms PTOP.SearchRank.searchColumns_rank_ofFn
#print axioms PTOP.SearchRank.searchRankIsLinearRank
#print axioms PTOP.SearchRank.G4aAt_iff_linear
#print axioms PTOP.SearchRank.G4b_iff_linear
#print axioms PTOP.SearchRank.G4d_iff_linear
#print axioms PTOP.SearchRank.G4aAt_iff_carrier_rank'
