import AspisRefusalTraceG35
import AspisRefusalTailGenericG35
import AspisRefusalTailCertG35

/-!
# G35 Guard 3 (Part 1): `G4eTailPass` Linear Algebra, `C22`/`remLineCoeff`, and Cleared `WideE` Polynomials

Contains:
- Pure-`decide` metadata checks (`isInactiveNat`, `tauNat`, row/col tables, cert dimensions).
- `g4eTailPass_of_v0_and_18`: linear-algebra sufficient condition for `G4eTailPass`.
- `reducedTailFixed_fam0_ge14_zero`: `family = 0` columns vanish identically on rows `14..20`.
- `c22InvW_right_inv` and `interp_coeff_wideE_eq`: zero-denominator `remLineCoeff` bridge.
- Cleared `WideE` polynomials `v0Entry0Poly`, `a0Poly`, `a1Poly`, their `LeftDegLe`/`RightDegLe`
  bounds, and their real-challenge evaluation lemmas (`v0Entry0Poly_eval_real`,
  `a0Poly_eval_det_real`, `a1Poly_eval_det_real`).
-/

set_option autoImplicit false

namespace AspisG35.Tail

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel
open PTOP.QuickObligations
open AspisG33.Generic
open AspisG33.Pin3
open AspisG34.RankGeneric
open AspisG34.Pin3
open AspisG34.G4a
open AspisG35.QRingGeneric
open AspisG35.G4b
open AspisG35.Raw112
open AspisG35.TraceGeneric
open AspisG35.Trace
open AspisG35.TailGeneric
open AspisG35.TailCert

/-! ## 0. Pure-`decide` bridge checks (BEFORE `Classical.propDecidable`) -/

theorem tailAllRangeAux_mem (p : ℕ → Bool) :
    ∀ (fuel start len : ℕ), TailCert.allRangeAux p fuel start len = true →
      ∀ k : ℕ, start ≤ k → k < start + len → p k = true
  | 0, _, _, h, _, _, _ => by simp [TailCert.allRangeAux] at h
  | fuel + 1, start, 0, _, k, hlo, hhi => by omega
  | fuel + 1, start, 1, h, k, hlo, hhi => by
    have hk : k = start := by omega
    subst hk; simpa [TailCert.allRangeAux] using h
  | fuel + 1, start, len + 2, h, k, hlo, hhi => by
    simp only [TailCert.allRangeAux, Bool.and_eq_true] at h
    set half := (len + 2) / 2
    by_cases hlt : k < start + half
    · exact tailAllRangeAux_mem p fuel start half h.1 k hlo hlt
    · exact tailAllRangeAux_mem p fuel (start + half) (len + 2 - half) h.2 k (by omega) (by omega)

theorem tailAllRange_mem (n : ℕ) (p : ℕ → Bool) (h : TailCert.allRange n p = true)
    (k : ℕ) (hk : k < n) : p k = true :=
  tailAllRangeAux_mem p 12 0 n h k (Nat.zero_le _) (by omega)

theorem isInactiveNat_matches_copyActive :
    allRangeAuxG 11 0 1024 (fun r =>
      isInactiveNat r == decide (¬ R0P.CopyActiveRow ⟨r % 1024, Nat.mod_lt _ (by decide)⟩)) = true := by
  decide

theorem tauNat_matches_tau :
    allRangeAuxG 11 0 1024 (fun j => tauNat j == tau j) = true := by
  decide

theorem rows0_bounds_ok :
    allRangeAuxG 5 0 12 (fun i => decide (rows0List.getD i 0 < 14)) = true := by
  decide

theorem rows1_bounds_ok :
    allRangeAuxG 4 0 6 (fun i => decide (14 ≤ rows1List.getD i 0 ∧ rows1List.getD i 0 < 21)) = true := by
  decide

theorem cols0_bounds_ok :
    allRangeAuxG 5 0 12 (fun j =>
      decide (cols0Ch j < 3 ∧ 22 ≤ cols0D j ∧ cols0D j ≤ 64)) = true := by
  decide

theorem cols1_bounds_ok :
    allRangeAuxG 4 0 6 (fun j =>
      decide (cols1Ch j < 3 ∧ 22 ≤ cols1D j ∧ cols1D j ≤ 23)) = true := by
  decide

theorem cols0_sumD_ok : (∑ j : Fin 12, cols0D j.val) = 321 := by decide
theorem cols1_sumD_ok : (∑ j : Fin 6, cols1D j.val) = 135 := by decide

theorem c22_lens_ok :
    allRangeAuxG 6 0 22 (fun i =>
      decide ((c22Row i).length = 22 ∧ (c22InvRow i).length = 22 ∧ (c22InvTRow i).length = 22)) = true := by
  decide

theorem m0_lens_ok :
    allRangeAuxG 6 0 22 (fun i =>
      decide ((m0Row i).length = 22 ∧ (m0InvRow i).length = 22 ∧ (m0InvTRow i).length = 22)) = true := by
  decide

theorem a0_lens_ok :
    allRangeAuxG 5 0 12 (fun i =>
      decide ((a0Row i).length = 12 ∧ (a0InvRow i).length = 12 ∧ (a0InvTRow i).length = 12)) = true := by
  decide

theorem a1_lens_ok :
    allRangeAuxG 4 0 6 (fun i =>
      decide ((a1Row i).length = 6 ∧ (a1InvRow i).length = 6 ∧ (a1InvTRow i).length = 6)) = true := by
  decide

theorem coeffList_lens_ok :
    (coeffList 22).length = 22 ∧ (coeffList 23).length = 22 ∧ (coeffList 24).length = 22 ∧
    (coeffList 25).length = 22 ∧ (coeffList 64).length = 22 := by
  decide

theorem tailCert_d_cases_0 :
    allRangeAuxG 5 0 12 (fun j =>
      decide (cols0D j = 22 ∨ cols0D j = 23 ∨ cols0D j = 24 ∨ cols0D j = 25 ∨ cols0D j = 64)) = true := by
  decide

theorem tailCert_d_cases_1 :
    allRangeAuxG 4 0 6 (fun j =>
      decide (cols1D j = 22 ∨ cols1D j = 23)) = true := by
  decide

theorem witT0_den_modP : (1 + witT0 * witT0) % 2147483647 ≠ 0 := by decide
theorem witT1_den_modP : (1 + witT1 * witT1) % 2147483647 ≠ 0 := by decide

attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## 1. `G4eTailPass` Linear-Algebra Sufficient Condition -/

section TailLinear

open PTOP.EndLink PTOP.SearchRank

private theorem insertColumn_preserves_used0 {K : Type*} [Field K] [DecidableEq K]
    (b : SearchState K 21) (v : Fin 21 → K)
    (hu : b.used 0 = true) : (insertColumn b v).used 0 = true := by
  unfold insertColumn
  dsimp only
  split
  · exact hu
  · next p _ =>
    dsimp only
    by_cases h0 : (0 : Fin 21) = p
    · subst h0; simp [Function.update]
    · simp [Function.update, h0, hu]

private theorem reduceColumn_empty {K : Type*} [Field K] [DecidableEq K] (v : Fin 21 → K) :
    reduceColumn (emptyState K 21) v = v := by
  unfold reduceColumn
  have haux : ∀ (ps : List (Fin 21)) (w : Fin 21 → K),
      ps.foldl (fun w p => if (emptyState K 21).used p then
        fun j => w j - w p * (emptyState K 21).basis p j else w) w = w := by
    intro ps
    induction ps with
    | nil => intro w; rfl
    | cons p ps ih =>
      intro w
      simp only [List.foldl_cons, emptyState, Bool.false_eq_true, ↓reduceIte]
      exact ih w
  exact haux (List.finRange 21) v

private theorem insertColumn_empty_used0 {K : Type*} [Field K] [DecidableEq K]
    (v : Fin 21 → K) (hv0 : v 0 ≠ 0) :
    (insertColumn (emptyState K 21) v).used 0 = true := by
  unfold insertColumn
  dsimp only
  rw [reduceColumn_empty]
  have hfin : (List.finRange 21).head? = some (0 : Fin 21) := by decide
  cases hfr : List.finRange 21 with
  | nil => rw [hfr] at hfin; cases hfin
  | cons p ps =>
    rw [hfr] at hfin
    have hp0 : p = 0 := by simpa using hfin
    subst hp0
    rw [List.find?_cons]
    simp [hv0, Function.update]

private theorem tailColumns_preserves_used0 {K : Type*} [Field K] [DecidableEq K] :
    ∀ (vs : List (Fin 21 → K)) (b : SearchState K 21),
      b.used 0 = true → (tailColumns b vs).used 0 = true
  | [], b, hu => by unfold tailColumns; exact hu
  | v :: vs, b, hu => by
    unfold tailColumns
    by_cases hlt : b.rank < 18
    · rw [ite_eq_left hlt]
      exact tailColumns_preserves_used0 vs (insertColumn b v) (insertColumn_preserves_used0 b v hu)
    · rw [ite_eq_right hlt]; exact hu

private theorem foldl_tailColumns_preserves_used0 {K : Type*} [Field K] [DecidableEq K]
    (step : SearchState K 21 → (Fin 2 × Fin 3) → SearchState K 21)
    (hstep : ∀ b fc, b.used 0 = true → (step b fc).used 0 = true) :
    ∀ (xs : List (Fin 2 × Fin 3)) (b : SearchState K 21),
      b.used 0 = true → (xs.foldl step b).used 0 = true
  | [], b, hu => hu
  | fc :: rest, b, hu => by
    simp only [List.foldl_cons]
    exact foldl_tailColumns_preserves_used0 step hstep rest _ (hstep b fc hu)

private theorem insertColumn_rank_le_succ {K : Type*} [Field K] [DecidableEq K]
    (b : SearchState K 21) (v : Fin 21 → K) :
    (insertColumn b v).rank ≤ b.rank + 1 := by
  unfold insertColumn
  dsimp only
  split
  · omega
  · dsimp only; omega

private theorem tailColumns_inv_and_span {K : Type*} [Field K] [DecidableEq K] :
    ∀ (vs : List (Fin 21 → K)) (b : SearchState K 21),
      Inv b → b.rank ≤ 18 →
      Inv (tailColumns b vs) ∧ (tailColumns b vs).rank ≤ 18 ∧
        ((tailColumns b vs).rank = 18 ∨
          bspan (tailColumns b vs) = bspan b ⊔ Submodule.span K {v | v ∈ vs})
  | [], b, hinv, hle => by
    unfold tailColumns
    refine ⟨hinv, hle, Or.inr ?_⟩
    have hbot : Submodule.span K ({v : Fin 21 → K | v ∈ ([] : List _)}) = ⊥ := by simp
    rw [hbot, sup_bot_eq]
  | v :: vs, b, hinv, hle => by
    unfold tailColumns
    by_cases hlt : b.rank < 18
    · rw [ite_eq_left hlt]
      obtain ⟨hinv1, hspan1⟩ := insert_step hinv v
      have hle1 : (insertColumn b v).rank ≤ 18 :=
        (insertColumn_rank_le_succ b v).trans (by omega)
      obtain ⟨hinv2, hle2, hdisj⟩ := tailColumns_inv_and_span vs (insertColumn b v) hinv1 hle1
      refine ⟨hinv2, hle2, ?_⟩
      rcases hdisj with h18 | hsp
      · exact Or.inl h18
      · right
        have hset : {w : Fin 21 → K | w ∈ v :: vs} = insert v {w | w ∈ vs} := by ext; simp
        rw [hsp, hspan1, sup_assoc, hset, Submodule.span_insert]
    · rw [ite_eq_right hlt]
      exact ⟨hinv, hle, Or.inl (by omega)⟩

private theorem tailColumns_of_not_lt_gen {K : Type*} [Field K] [DecidableEq K]
    (b : SearchState K 21) (hb : ¬ b.rank < 18) :
    ∀ vs : List (Fin 21 → K), tailColumns b vs = b
  | [] => by unfold tailColumns; rfl
  | _ :: _ => by unfold tailColumns; simp [hb]

private theorem foldl_tailStep_inv_and_span {K : Type*} [Field K] [DecidableEq K]
    (lists : Fin 2 × Fin 3 → List (Fin 21 → K)) :
    ∀ (xs : List (Fin 2 × Fin 3)) (b : SearchState K 21),
      Inv b → b.rank ≤ 18 →
      let step := fun s fc => tailColumns s (lists fc)
      Inv (xs.foldl step b) ∧ (xs.foldl step b).rank ≤ 18 ∧
        ((xs.foldl step b).rank = 18 ∨
          (bspan b ≤ bspan (xs.foldl step b) ∧
            ∀ fc ∈ xs, ∀ v ∈ lists fc, v ∈ bspan (xs.foldl step b)))
  | [], b, hinv, hle => ⟨hinv, hle, Or.inr ⟨le_rfl, fun _ h => by cases h⟩⟩
  | fc :: rest, b, hinv, hle => by
    dsimp only
    simp only [List.foldl_cons]
    obtain ⟨hinv1, hle1, hdisj1⟩ := tailColumns_inv_and_span (lists fc) b hinv hle
    obtain ⟨hinv2, hle2, hdisj2⟩ := foldl_tailStep_inv_and_span lists rest (tailColumns b (lists fc)) hinv1 hle1
    refine ⟨hinv2, hle2, ?_⟩
    rcases hdisj2 with h18 | ⟨hsub2, hall2⟩
    · exact Or.inl h18
    · rcases hdisj1 with h18_1 | hspan1
      · left
        have hfix : ∀ (ys : List (Fin 2 × Fin 3)) (s : SearchState K 21), ¬ s.rank < 18 →
            ys.foldl (fun s fc => tailColumns s (lists fc)) s = s := by
          intro ys
          induction ys with
          | nil => intro _ _; rfl
          | cons y ys ih => intro s hs; simp only [List.foldl_cons, tailColumns_of_not_lt_gen s hs]; exact ih s hs
        rw [hfix rest _ (by omega)]; exact h18_1
      · right
        refine ⟨(le_sup_left : bspan b ≤ bspan b ⊔ _).trans (hspan1 ▸ hsub2), ?_⟩
        intro fc' hfc' v hv
        rcases List.mem_cons.mp hfc' with rfl | hmem
        · have hv1 : v ∈ bspan (tailColumns b (lists fc')) := by
            rw [hspan1]
            exact Submodule.mem_sup_right (Submodule.subset_span hv)
          exact hsub2 hv1
        · exact hall2 fc' hmem v hv

private theorem linearIndependent_of_submatrix_det_ne_zero {K : Type*} [Field K]
    {n m : ℕ} (cols : Fin n → Fin m → K) (rows : Fin n → Fin m)
    (hdet : (Matrix.of fun i j : Fin n => cols j (rows i)).det ≠ 0) :
    LinearIndependent K cols := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => cols j (rows i)
  have hMv : M.mulVec c = 0 := by
    funext i
    have hi := congrFun hc (rows i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hc0 : c = 0 := by
    have := congrArg (M⁻¹.mulVec) hMv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  intro j; exact congrFun hc0 j

private def tailPassLists {K : Type*} (t0 : Fin 3 → Fin 234 → Fin 21 → K) (t1 : Fin 3 → Fin 42 → Fin 21 → K)
    (fc : Fin 2 × Fin 3) : List (Fin 21 → K) :=
  if fc.1 = 0 then List.ofFn (t0 fc.2) else List.ofFn (t1 fc.2)

attribute [local irreducible] PTOP.EndLink.tailColumns

private noncomputable def tailPassState {K : Type*} [Field K] [DecidableEq K]
    (t0 : Fin 3 → Fin 234 → Fin 21 → K) (t1 : Fin 3 → Fin 42 → Fin 21 → K) : SearchState K 21 :=
  ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] : List (Fin 2 × Fin 3)).foldl
    (fun b fc => tailColumns b (tailPassLists t0 t1 fc)) (emptyState K 21)

private theorem tailPass_generic {K : Type*} [Field K] [DecidableEq K]
    (t0 : Fin 3 → Fin 234 → Fin 21 → K) (t1 : Fin 3 → Fin 42 → Fin 21 → K)
    (hv0 : t0 0 0 0 ≠ 0)
    (cols0 : Fin 12 → Fin 21 → K) (cols1 : Fin 6 → Fin 21 → K)
    (hcols0 : ∀ j : Fin 12, ∃ ch idx, cols0 j = t0 ch idx)
    (hcols1 : ∀ j : Fin 6, ∃ ch idx, cols1 j = t1 ch idx)
    (rows0 : Fin 12 → Fin 21) (rows1 : Fin 6 → Fin 21)
    (hzero : ∀ (i : Fin 6) (j : Fin 12), cols0 j (rows1 i) = 0)
    (hd0 : (Matrix.of fun i j : Fin 12 => cols0 j (rows0 i)).det ≠ 0)
    (hd1 : (Matrix.of fun i j : Fin 6 => cols1 j (rows1 i)).det ≠ 0) :
    (tailPassState t0 t1).rank = 18 ∧ (tailPassState t0 t1).used 0 = true := by
  let lists := tailPassLists t0 t1
  let xs : List (Fin 2 × Fin 3) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
  let step : SearchState K 21 → (Fin 2 × Fin 3) → SearchState K 21 := fun b fc => tailColumns b (lists fc)
  have hused0 : (tailPassState t0 t1).used 0 = true := by
    have hstep0 : tailPassState t0 t1 =
        ([(0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] : List (Fin 2 × Fin 3)).foldl
          step (step (emptyState K 21) (0, 0)) := by
      unfold tailPassState
      rw [List.foldl_cons]
    rw [hstep0]
    refine foldl_tailColumns_preserves_used0 step (fun b fc hu => tailColumns_preserves_used0 _ b hu) _ _ ?_
    have hlist0 : lists (0, 0) = t0 0 0 :: List.ofFn (fun i : Fin 233 => t0 0 i.succ) := by
      simp only [lists, tailPassLists, ↓reduceIte]
      rw [List.ofFn_succ]
    change (tailColumns (emptyState K 21) (lists (0, 0))).used 0 = true
    rw [hlist0]
    unfold tailColumns
    have hlt0 : (emptyState K 21).rank < 18 := by simp [emptyState]
    rw [ite_eq_left hlt0]
    exact tailColumns_preserves_used0 _ _ (insertColumn_empty_used0 (t0 0 0) hv0)
  have hrank : (tailPassState t0 t1).rank = 18 := by
    obtain ⟨hinv, hle, hdisj⟩ := foldl_tailStep_inv_and_span lists xs (emptyState K 21)
      inv_empty (by simp [emptyState])
    change Inv (tailPassState t0 t1) at hinv
    change (tailPassState t0 t1).rank ≤ 18 at hle
    rcases hdisj with h18 | ⟨_, hall⟩
    · exact h18
    · let cols18 : Fin 12 ⊕ Fin 6 → Fin 21 → K := Sum.elim cols0 cols1
      let rows18 : Fin 12 ⊕ Fin 6 → Fin 21 := Sum.elim rows0 rows1
      let M18 : Matrix (Fin 12 ⊕ Fin 6) (Fin 12 ⊕ Fin 6) K := Matrix.of fun i j => cols18 j (rows18 i)
      have hM18_det : M18.det ≠ 0 := block_upper2_det_ne_zero M18 hzero hd0 hd1
      let e18 : Equiv (Fin 18) (Sum (Fin 12) (Fin 6)) := (@finSumFinEquiv 12 6).symm
      have hdet18 : (Matrix.of fun i j : Fin 18 => cols18 (e18 j) (rows18 (e18 i))).det ≠ 0 := by
        have hsub : (Matrix.of fun i j : Fin 18 => cols18 (e18 j) (rows18 (e18 i))) =
            Matrix.reindex e18.symm e18.symm M18 := by
          apply Matrix.ext; intro i j; rfl
        rw [hsub, Matrix.det_reindex_self]
        exact hM18_det
      have hli : LinearIndependent K (fun j : Fin 18 => cols18 (e18 j)) :=
        linearIndependent_of_submatrix_det_ne_zero _ (fun i => rows18 (e18 i)) hdet18
      have hmem : ∀ j : Fin 18, cols18 (e18 j) ∈ bspan (tailPassState t0 t1) := by
        intro j
        cases he : e18 j with
        | inl j0 =>
          obtain ⟨ch, idx, hEq⟩ := hcols0 j0
          have hfc : ((0 : Fin 2), ch) ∈ xs := by fin_cases ch <;> simp [xs]
          have hv : t0 ch idx ∈ lists ((0 : Fin 2), ch) := by
            simp only [lists, tailPassLists, ↓reduceIte, List.mem_ofFn]; exact ⟨idx, rfl⟩
          have hm := hall ((0 : Fin 2), ch) hfc _ hv
          change cols0 j0 ∈ bspan (tailPassState t0 t1)
          rw [hEq]; exact hm
        | inr j1 =>
          obtain ⟨ch, idx, hEq⟩ := hcols1 j1
          have hfc : ((1 : Fin 2), ch) ∈ xs := by fin_cases ch <;> simp [xs]
          have hv : t1 ch idx ∈ lists ((1 : Fin 2), ch) := by
            simp only [lists, tailPassLists, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, List.mem_ofFn]
            exact ⟨idx, rfl⟩
          have hm := hall ((1 : Fin 2), ch) hfc _ hv
          change cols1 j1 ∈ bspan (tailPassState t0 t1)
          rw [hEq]; exact hm
      have hspan_le : Submodule.span K (Set.range (fun j : Fin 18 => cols18 (e18 j))) ≤ bspan (tailPassState t0 t1) := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hmem j
      have h18_le : 18 ≤ Module.finrank K (bspan (tailPassState t0 t1)) := by
        calc 18 = Fintype.card (Fin 18) := by simp
          _ = Module.finrank K (Submodule.span K (Set.range (fun j : Fin 18 => cols18 (e18 j)))) :=
              (finrank_span_eq_card hli).symm
          _ ≤ Module.finrank K (bspan (tailPassState t0 t1)) := Submodule.finrank_mono hspan_le
      rw [inv_rank hinv] at hle ⊢
      omega
  exact ⟨hrank, hused0⟩

private theorem div4_comm_field {K : Type*} [Field K] (a b : K) :
    a * b / 4 - b * (a / 4) = 0 := by ring

/-- Every `family = 0` `familyTailFixed` column vanishes identically on rows `14..20`. -/
theorem familyTailFixed_fam0_ge14_zero {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (channel : Fin 3) (d : ℕ) (k : Fin 21) (hk : 14 ≤ k.val) :
    familyTailFixed c 0 channel d k = 0 := by
  unfold familyTailFixed
  simp only [↓reduceIte]
  unfold tailColumnFixed
  have hk0 : k.val ≠ 0 := by omega
  have hk7 : ¬ k.val < 7 := by omega
  have hk14 : ¬ k.val < 14 := by omega
  simp only [hk0, hk7, hk14, ↓reduceIte, ↓reduceDIte]
  have hch : channel.val + 1 < 4 := by omega
  have hdiv4 : (4 * d + (channel.val + 1)) % 1024 / 4 = (4 * d) % 1024 / 4 := by omega
  have hdiv16 : (4 * d + (channel.val + 1)) % 1024 / 16 = (4 * d) % 1024 / 16 := by omega
  have hmod4_c : (4 * d + (channel.val + 1)) % 1024 % 4 = channel.val + 1 := by omega
  have hmod4_d : (4 * d) % 1024 % 4 = 0 := by omega
  simp only [hdiv4, hdiv16, hmod4_c, hmod4_d, pow_zero, mul_one]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hcond : k.val = 14 + (4 * d) % 1024 / 4 % 4 + (![0, 3, 2, 1] : Fin 4 → ℕ) t
  · rw [ite_eq_left hcond, ite_eq_left hcond, div_eq_mul_inv, div_eq_mul_inv,
        mul_assoc, mul_left_comm (foldedWeightFixed _ _), ← mul_assoc, sub_self]
  · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero, sub_self]

/-- Every `family = 0` `reducedTailFixed` column vanishes identically on rows `14..20`. -/
theorem reducedTailFixed_fam0_ge14_zero {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (channel : Fin 3) (d : ℕ) (k : Fin 21) (hk : 14 ≤ k.val) :
    reducedTailFixed c 0 channel d k = 0 := by
  unfold reducedTailFixed
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    familyTailFixed_fam0_ge14_zero c channel d k hk,
    familyTailFixed_fam0_ge14_zero c channel _ k hk, mul_zero, Finset.sum_const_zero, sub_zero]

end TailLinear

/-! ## 2. `Nat` ↔ `M31` ↔ `WideE` Casts and `C22` / `remLineCoeff` Matching -/

section NatWideECast

abbrev m31ToW : M31 →+* WideE := algebraMap M31 WideE
abbrev qm31ToW : QM31 →+* WideE := algebraMap QM31 WideE

theorem natCast_wideE_eq_m31 (n : ℕ) : (n : WideE) = m31ToW (n : M31) := by
  rw [map_natCast]

theorem modP_wideE (n : ℕ) : ((n % 2147483647 : ℕ) : WideE) = (n : WideE) := by
  rw [natCast_wideE_eq_m31, natCast_wideE_eq_m31]
  apply congrArg m31ToW
  exact ZMod.natCast_mod n 2147483647

theorem addP_wideE (a b : ℕ) : ((TailCert.addP a b : ℕ) : WideE) = (a : WideE) + (b : WideE) := by
  unfold TailCert.addP TailCert.P
  rw [modP_wideE, Nat.cast_add]

theorem subP_wideE (a b : ℕ) : ((TailCert.subP a b : ℕ) : WideE) = (a : WideE) - (b : WideE) := by
  unfold TailCert.subP TailCert.P
  rw [natCast_wideE_eq_m31, natCast_wideE_eq_m31, natCast_wideE_eq_m31, ← map_sub]
  apply congrArg m31ToW
  exact subP_cast a b

theorem mulP_wideE (a b : ℕ) : ((TailCert.mulP a b : ℕ) : WideE) = (a : WideE) * (b : WideE) := by
  unfold TailCert.mulP TailCert.P
  rw [modP_wideE, Nat.cast_mul]

theorem powP_wideE (a : ℕ) : ∀ n : ℕ, ((TailCert.powP a n : ℕ) : WideE) = (a : WideE) ^ n
  | 0 => by simp [TailCert.powP]
  | n + 1 => by simp [TailCert.powP, mulP_wideE, powP_wideE a n, pow_succ']

theorem inv4_wideE : ((TailCert.inv4Nat : ℕ) : WideE) = (4 : WideE)⁻¹ := by
  have h := beq_iff_eq.mp TailCert.inv4Nat_ok
  have h1 : (4 : WideE) * (TailCert.inv4Nat : WideE) = 1 := by
    change ((4 : ℕ) : WideE) * ((TailCert.inv4Nat : ℕ) : WideE) = 1
    rw [← mulP_wideE, h, Nat.cast_one]
  exact eq_inv_of_mul_eq_one_right h1

theorem wideE_four_ne_zero : (4 : WideE) ≠ 0 := by
  intro h4
  have h1 : m31ToW (4 : M31) = 0 := by simpa [map_ofNat] using h4
  exact (by decide : (4 : M31) ≠ 0) ((map_eq_zero_iff m31ToW (RingHom.injective m31ToW)).mp h1)

theorem lineBasis_map {R S : Type*} [Field R] [Field S] (f : R →+* S) :
    ∀ (i : ℕ) (x : R), f (PTOP.ProtocolRecords.lineBasis i x) =
      PTOP.ProtocolRecords.lineBasis i (f x) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x
    conv_lhs => rw [PTOP.ProtocolRecords.lineBasis]
    conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte, map_one]
    · simp only [h0, ↓reduceIte]
      have harg : f (2 * x * x - 1) = 2 * f x * f x - 1 := by
        simp [map_sub, map_mul, map_ofNat, map_one]
      by_cases hmod : i % 2 = 0
      · simp only [hmod, ↓reduceIte, one_mul]
        rw [ih (i / 2) (by omega), harg]
      · simp only [hmod, ↓reduceIte, map_mul]
        rw [ih (i / 2) (by omega), harg]

theorem lineBasisPolyAux_eval_gen {K : Type*} [Field K] :
    ∀ (i : ℕ) (p : Polynomial K) (x : K),
      Polynomial.eval x (lineBasisPolyAux K p i) =
        PTOP.ProtocolRecords.lineBasis i (Polynomial.eval x p) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro p x
    rw [lineBasisPolyAux, PTOP.ProtocolRecords.lineBasis]
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte, Polynomial.eval_one]
    · simp only [h0, ↓reduceDIte, ↓reduceIte]
      have harg : Polynomial.eval x (2 * p * p - 1) =
          2 * Polynomial.eval x p * Polynomial.eval x p - 1 := by
        simp [Polynomial.eval_sub, Polynomial.eval_mul]
      by_cases hmod : i % 2 = 0
      · simp only [hmod, ↓reduceIte, one_mul]
        rw [ih (i / 2) (by omega), harg]
      · simp only [hmod, ↓reduceIte, Polynomial.eval_mul]
        rw [ih (i / 2) (by omega), harg]

theorem lineBasisPoly_eval (i : ℕ) (x : WideE) :
    Polynomial.eval x (lineBasisPoly WideE i) = PTOP.ProtocolRecords.lineBasis i x := by
  unfold lineBasisPoly
  rw [lineBasisPolyAux_eval_gen, Polynomial.eval_X]

private theorem lineBasisNatAux_gen {K : Type*} [Field K]
    (hsub : ∀ a b : ℕ, ((TailCert.subP a b : ℕ) : K) = (a : K) - (b : K))
    (hmul : ∀ a b : ℕ, ((TailCert.mulP a b : ℕ) : K) = (a : K) * (b : K)) :
    ∀ (fuel i x : ℕ), i < 2 ^ fuel →
      ((lineBasisNatAux fuel i x : ℕ) : K) = PTOP.ProtocolRecords.lineBasis i (x : K)
  | 0, i, x, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [lineBasisNatAux, PTOP.ProtocolRecords.lineBasis]
  | fuel + 1, i, x, hi => by
    unfold lineBasisNatAux
    conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte, Nat.cast_one]
    · simp only [h0, ↓reduceIte]
      have hhalf : i / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hnx : ((TailCert.subP (TailCert.mulP 2 (TailCert.mulP x x)) 1 : ℕ) : K) =
          2 * (x : K) * (x : K) - 1 := by
        rw [hsub, hmul, hmul, Nat.cast_ofNat, Nat.cast_one, mul_assoc]
      have hrec := lineBasisNatAux_gen hsub hmul fuel (i / 2)
        (TailCert.subP (TailCert.mulP 2 (TailCert.mulP x x)) 1) hhalf
      rw [hnx] at hrec
      by_cases hmod : i % 2 = 0
      · simp only [hmod, ↓reduceIte, one_mul]
        exact hrec
      · simp only [hmod, ↓reduceIte, hmul]
        exact congrArg ((x : K) * ·) hrec

theorem lineBasisNat_wideE (i x : ℕ) (hi : i < 4096) :
    ((TailCert.lineBasisNat i x : ℕ) : WideE) = PTOP.ProtocolRecords.lineBasis i (x : WideE) :=
  lineBasisNatAux_gen subP_wideE mulP_wideE 12 i x (by omega)

/-- Convert a coefficient list mod `P` to a `Polynomial WideE`. -/
private noncomputable def polyOfList : List ℕ → Polynomial WideE
  | [] => 0
  | a :: xs => Polynomial.C (a : WideE) + Polynomial.X * polyOfList xs

private theorem polyOfList_coeff :
    ∀ (l : List ℕ) (k : ℕ), (polyOfList l).coeff k = ((l.getD k 0 : ℕ) : WideE)
  | [], k => by simp [polyOfList]
  | a :: xs, 0 => by simp [polyOfList]
  | a :: xs, k + 1 => by
    simp only [polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, polyOfList_coeff xs k, List.getD_cons_succ]

private theorem polyOfList_add :
    ∀ (a b : List ℕ), polyOfList (polyAddAt a b) = polyOfList a + polyOfList b
  | [], b => by simp [polyAddAt, polyOfList]
  | a :: xs, [] => by simp [polyAddAt, polyOfList]
  | a :: xs, b :: ys => by
    simp only [polyAddAt, polyOfList, addP_wideE, polyOfList_add xs ys, map_add, mul_add]
    abel

private theorem ring_neg_add_mul {R : Type*} [Ring R] (a b c : R) :
    -a + b * -c = -(a + b * c) := by
  rw [mul_neg, ← neg_add]

private theorem polyOfList_sub :
    ∀ (a b : List ℕ), polyOfList (polySubAt a b) = polyOfList a - polyOfList b
  | [], [] => by simp [polySubAt, polyOfList]
  | [], b :: ys => by
    have hmap : ∀ (l : List ℕ), polyOfList (l.map fun y => TailCert.subP 0 y) = - polyOfList l := by
      intro l
      induction l with
      | nil => simp [polyOfList]
      | cons y ys' ih =>
        simp only [List.map_cons, polyOfList, subP_wideE, Nat.cast_zero, zero_sub, ih, map_neg]
        exact ring_neg_add_mul _ _ _
    simpa [polySubAt, polyOfList] using hmap (b :: ys)
  | a :: xs, [] => by simp [polySubAt, polyOfList]
  | a :: xs, b :: ys => by
    simp only [polySubAt, polyOfList, subP_wideE, polyOfList_sub xs ys, map_sub, mul_sub]
    abel

private theorem polyOfList_scale (c : ℕ) :
    ∀ (a : List ℕ), polyOfList (polyScale c a) = Polynomial.C (c : WideE) * polyOfList a
  | [] => by simp [polyScale, polyOfList]
  | a :: xs => by
    simp only [polyScale, List.map_cons, polyOfList, mulP_wideE, map_mul,
      show polyOfList (xs.map (TailCert.mulP c)) = Polynomial.C (c : WideE) * polyOfList xs from
        polyOfList_scale c xs]
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm Polynomial.X (Polynomial.C (c : WideE))]

private theorem polyOfList_mul :
    ∀ (a b : List ℕ), polyOfList (polyMul a b) = polyOfList a * polyOfList b
  | [], b => by simp [polyMul, polyOfList]
  | a :: xs, b => by
    simp only [polyMul, polyOfList_add, polyOfList_scale, polyOfList, Nat.cast_zero, map_zero,
      zero_add, polyOfList_mul xs b]
    rw [add_mul, mul_assoc]

private theorem polyOfList_lineBasisPolyAuxNat :
    ∀ (fuel : ℕ) (p : List ℕ) (i : ℕ), i < 2 ^ fuel →
      polyOfList (lineBasisPolyAuxNat fuel p i) = lineBasisPolyAux WideE (polyOfList p) i
  | 0, p, i, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [lineBasisPolyAuxNat, lineBasisPolyAux, polyOfList]
  | fuel + 1, p, i, hi => by
    unfold lineBasisPolyAuxNat
    rw [lineBasisPolyAux]
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte, ↓reduceDIte, polyOfList, Nat.cast_one, map_one, mul_zero, add_zero]
    · simp only [h0, ↓reduceIte, ↓reduceDIte]
      have hhalf : i / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hp2 : polyOfList (polySubAt (polyScale 2 (polyMul p p)) [1]) =
          2 * polyOfList p * polyOfList p - 1 := by
        rw [polyOfList_sub, polyOfList_scale, polyOfList_mul]
        simp only [polyOfList, Nat.cast_ofNat, Nat.cast_one, map_one, mul_zero, add_zero]
        rw [show Polynomial.C (2 : WideE) = 2 from rfl, mul_assoc]
      have hrec := polyOfList_lineBasisPolyAuxNat fuel
        (polySubAt (polyScale 2 (polyMul p p)) [1]) (i / 2) hhalf
      rw [hp2] at hrec
      by_cases hmod : i % 2 = 0
      · simp only [hmod, ↓reduceIte, one_mul]; exact hrec
      · simp only [hmod, ↓reduceIte, polyOfList_mul]; exact congrArg (polyOfList p * ·) hrec

theorem c22_matches_lineBasisPoly (l i : Fin 22) :
    (lineBasisPoly WideE i.val).coeff l.val = (((c22Row l.val).getD i.val 0 : ℕ) : WideE) := by
  have hi := tailAllRange_mem 22 _ c22_matches_poly_ok i.val i.isLt
  have hl := beq_iff_eq.mp (tailAllRange_mem 22 _ hi l.val l.isLt)
  have hpoly : polyOfList (lineBasisPolyNat i.val) = lineBasisPoly WideE i.val := by
    unfold lineBasisPolyNat lineBasisPoly
    have hX : polyOfList [0, 1] = (Polynomial.X : Polynomial WideE) := by simp [polyOfList]
    rw [polyOfList_lineBasisPolyAuxNat 8 [0, 1] i.val (by omega), hX]
  rw [← hpoly, polyOfList_coeff, ← hl]

theorem dotModAux_wideE :
    ∀ (xs ys : List ℕ) (acc : ℕ), xs.length = ys.length →
      ((TailCert.dotModAux xs ys acc : ℕ) : WideE) =
        (acc : WideE) + ∑ k : Fin xs.length, ((xs.getD k.val 0 : ℕ) : WideE) * ((ys.getD k.val 0 : ℕ) : WideE)
  | [], [], acc, _ => by simp [TailCert.dotModAux, TailCert.P, modP_wideE]
  | x :: xs, y :: ys, acc, hlen => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    unfold TailCert.dotModAux
    rw [dotModAux_wideE xs ys ((acc + x * y) % TailCert.P) hlen', TailCert.P, modP_wideE,
        Nat.cast_add, Nat.cast_mul]
    have hsum : ∑ k : Fin (x :: xs).length, (((x :: xs).getD k.val 0 : ℕ) : WideE) * (((y :: ys).getD k.val 0 : ℕ) : WideE) =
        (x : WideE) * (y : WideE) +
          ∑ k : Fin xs.length, ((xs.getD k.val 0 : ℕ) : WideE) * ((ys.getD k.val 0 : ℕ) : WideE) := by
      simpa [List.getD_cons_zero, List.getD_cons_succ] using
        (Fin.sum_univ_succ (fun k : Fin (xs.length + 1) =>
          (((x :: xs).getD k.val 0 : ℕ) : WideE) * (((y :: ys).getD k.val 0 : ℕ) : WideE)))
    rw [hsum]
    abel

theorem dotMod_wideE {n : ℕ} (xs ys : List ℕ) (hx : xs.length = n) (hy : ys.length = n) :
    ((TailCert.dotMod xs ys : ℕ) : WideE) =
      ∑ k : Fin n, ((xs.getD k.val 0 : ℕ) : WideE) * ((ys.getD k.val 0 : ℕ) : WideE) := by
  unfold TailCert.dotMod
  rw [dotModAux_wideE xs ys 0 (by omega), Nat.cast_zero, zero_add]
  subst hx; rfl

/-- Constant `22 × 22` inverse of the `lineBasisPoly 0..21` monomial-expansion matrix over `WideE`. -/
def c22InvW : Matrix (Fin 22) (Fin 22) WideE :=
  Matrix.of fun i j => (((c22InvRow i.val).getD j.val 0 : ℕ) : WideE)

theorem c22InvW_right_inv (j l : Fin 22) :
    ∑ i : Fin 22, (lineBasisPoly WideE i.val).coeff l.val * c22InvW i j =
      if l = j then 1 else 0 := by
  have hl := tailAllRange_mem 22 _ c22_mul_inv_ok l.val l.isLt
  have hj := beq_iff_eq.mp (tailAllRange_mem 22 _ hl j.val j.isLt)
  have hTj := tailAllRange_mem 22 _ c22_invT_ok j.val j.isLt
  have hlen_l := decide_eq_true_eq.mp (allRangeAuxG_mem 6 0 22 _ (by decide) c22_lens_ok l.val (Nat.zero_le _) l.isLt)
  have hlen_j := decide_eq_true_eq.mp (allRangeAuxG_mem 6 0 22 _ (by decide) c22_lens_ok j.val (Nat.zero_le _) j.isLt)
  have hdot := dotMod_wideE (c22Row l.val) (c22InvTRow j.val) hlen_l.1 hlen_j.2.2
  rw [hj] at hdot
  have hsum_eq : ∑ i : Fin 22, (lineBasisPoly WideE i.val).coeff l.val * c22InvW i j =
      ∑ i : Fin 22, (((c22Row l.val).getD i.val 0 : ℕ) : WideE) * (((c22InvTRow j.val).getD i.val 0 : ℕ) : WideE) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTi := beq_iff_eq.mp (tailAllRange_mem 22 _ hTj i.val i.isLt)
    rw [c22_matches_lineBasisPoly l i, c22InvW, Matrix.of_apply, ← hTi]
  rw [hsum_eq, ← hdot]
  by_cases hlj : l = j
  · subst hlj; simp
  · have hne : (l.val == j.val) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hlj (Fin.ext h)
    simp [hlj, hne]

/-- Embedded `interpolationMatrix` coefficients equal `remLineCoeff` whenever `u : Fin 22 → WideE` is injective. -/
theorem interp_coeff_wideE_eq {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (fam : Fin 2) (u : Fin 22 → WideE) (hu_inj : Function.Injective u)
    (hu : ∀ (d : ℕ) (q : Fin 22),
      m31ToW (PTOP.GuardModel.interpolation c fam d q) = PTOP.ProtocolRecords.lineBasis d (u q))
    (d : ℕ) :
    (fun i : Fin 22 => m31ToW (((interpolationMatrix c fam)⁻¹.mulVec (PTOP.GuardModel.interpolation c fam d)) i)) =
      fun i : Fin 22 => MvPolynomial.eval u (remLineCoeff WideE 22 c22InvW d i) := by
  let M : Matrix (Fin 22) (Fin 22) M31 := interpolationMatrix c fam
  let MW : Matrix (Fin 22) (Fin 22) WideE := M.map m31ToW
  have hMW : ∀ q i : Fin 22, MW q i = (lineBasisPoly WideE i.val).eval (u q) := by
    intro q i
    change m31ToW (PTOP.GuardModel.interpolation c fam i.val q) = _
    rw [lineBasisPoly_eval]
    exact hu i.val q
  have hMW_eq : MW = Matrix.of fun q i : Fin 22 => (lineBasisPoly WideE i.val).eval (u q) := by
    apply Matrix.ext; intro q i; simp only [Matrix.of_apply]; exact hMW q i
  have hMWdet : MW.det ≠ 0 := by
    rw [hMW_eq]
    exact lineBasis_interp_det_ne_zero u hu_inj c22InvW c22InvW_right_inv
  have hMdet : M.det ≠ 0 := by
    intro h0
    apply hMWdet
    rw [show MW.det = m31ToW M.det from (RingHom.map_det m31ToW M).symm, h0, map_zero]
  have hrem := remLineCoeff_interp_eq (K := WideE) 22 (by decide) c22InvW c22InvW_right_inv u d MW hMW hMWdet
  have hvec : (fun i : Fin 22 => m31ToW ((M⁻¹.mulVec (PTOP.GuardModel.interpolation c fam d)) i)) =
      MW⁻¹.mulVec (fun q => (lineBasisPoly WideE d).eval (u q)) := by
    have hmul_M : M.mulVec (M⁻¹.mulVec (PTOP.GuardModel.interpolation c fam d)) =
        PTOP.GuardModel.interpolation c fam d := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet), Matrix.one_mulVec]
    have hmul_W : MW.mulVec (fun i => m31ToW ((M⁻¹.mulVec (PTOP.GuardModel.interpolation c fam d)) i)) =
        fun q => (lineBasisPoly WideE d).eval (u q) := by
      funext q
      have hq := congrArg m31ToW (congrFun hmul_M q)
      rw [lineBasisPoly_eval, ← hu d q, ← hq]
      simp only [MW, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    rw [← hmul_W, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMWdet),
        Matrix.one_mulVec]
  rw [hvec, hrem]

end NatWideECast

/-! ## 3. Zero-Denominator `WideE` Challenge & Joint Polynomials -/

section TailPolys

noncomputable def aVarW (c : Fin 10) : MvPolynomial (Fin 15) WideE :=
  MvPolynomial.X ⟨c.val, by omega⟩
noncomputable def t0VarW : MvPolynomial (Fin 15) WideE := MvPolynomial.X ⟨10, by omega⟩
noncomputable def t1VarW : MvPolynomial (Fin 15) WideE := MvPolynomial.X ⟨11, by omega⟩
noncomputable def kapVarW : MvPolynomial (Fin 15) WideE := MvPolynomial.X ⟨12, by omega⟩
noncomputable def a0VarW : MvPolynomial (Fin 15) WideE := MvPolynomial.X ⟨13, by omega⟩
noncomputable def a1VarW : MvPolynomial (Fin 15) WideE := MvPolynomial.X ⟨14, by omega⟩

def chalVec15Of (x : AttemptChallenge) : Fin 15 → WideE := fun i =>
  if h : i.val < 10 then PTOP.GuardModel.embed (x.alpha ⟨i.val, h⟩)
  else match i.val with
  | 10 => PTOP.GuardModel.embed x.t0
  | 11 => PTOP.GuardModel.embed x.t1
  | 12 => x.kappa
  | 13 => x.alpha0
  | _ => x.alpha1

theorem totalDegree_X_le {σ K : Type*} [CommRing K] (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ K).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

theorem totalDegree_pow_le {σ K : Type*} [CommRing K]
    (p : MvPolynomial σ K) (k B : ℕ) (hp : p.totalDegree ≤ B) :
    (p ^ k).totalDegree ≤ k * B :=
  (MvPolynomial.totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

theorem totalDegree_sum_le {σ K ι : Type*} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (B : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ B) : (∑ i ∈ s, f i).totalDegree ≤ B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem totalDegree_prod_le {σ K ι : Type*} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d i) : (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

noncomputable def eqPolyW (r : ℕ) (pts : Fin 10 → MvPolynomial (Fin 15) WideE) :
    MvPolynomial (Fin 15) WideE :=
  ∏ c : Fin 10, if r.testBit (9 - c.val) then pts c else 1 - pts c

private theorem eqPolyW_totalDegree_le (r : ℕ) (pts : Fin 10 → MvPolynomial (Fin 15) WideE)
    (d : Fin 10 → ℕ) (hd : ∀ c, (pts c).totalDegree ≤ d c) :
    (eqPolyW r pts).totalDegree ≤ ∑ c : Fin 10, d c := by
  unfold eqPolyW
  refine totalDegree_prod_le Finset.univ _ d fun c _ => ?_
  split_ifs
  · exact hd c
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hd c))

noncomputable def succCarryW : ℕ → MvPolynomial (Fin 15) WideE
  | 0 => 1
  | k + 1 => aVarW ⟨9 - k, by omega⟩ * succCarryW k

noncomputable def succPointW (c : Fin 10) : MvPolynomial (Fin 15) WideE :=
  let a := aVarW c
  let cy := succCarryW (9 - c.val)
  a + cy - 2 * a * cy

private theorem succCarryW_deg : ∀ k, (succCarryW k).totalDegree ≤ k
  | 0 => by simp [succCarryW]
  | k + 1 => by
    unfold succCarryW
    have hX : (aVarW ⟨9 - k, by omega⟩).totalDegree ≤ 1 := totalDegree_X_le (⟨9 - k, by omega⟩ : Fin 15)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by have := succCarryW_deg k; omega)

private theorem succPointW_deg (c : Fin 10) : (succPointW c).totalDegree ≤ 10 - c.val := by
  unfold succPointW
  dsimp only
  have ha : (aVarW c).totalDegree ≤ 1 := totalDegree_X_le _
  have hcy : (succCarryW (9 - c.val)).totalDegree ≤ 9 - c.val := succCarryW_deg _
  have h2a : ((2 : MvPolynomial (Fin 15) WideE) * aVarW c).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h2 : (2 : MvPolynomial (Fin 15) WideE).totalDegree = 0 := by
      rw [show (2 : MvPolynomial (Fin 15) WideE) = MvPolynomial.C 2 from rfl, MvPolynomial.totalDegree_C]
    omega
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private theorem succPointW_deg_sum : (∑ c : Fin 10, (10 - c.val)) = 55 := by decide

noncomputable def xor12PointW (c : Fin 10) : MvPolynomial (Fin 15) WideE :=
  if c.val = 6 ∨ c.val = 7 then 1 - aVarW c else aVarW c

private theorem xor12PointW_deg (c : Fin 10) : (xor12PointW c).totalDegree ≤ 1 := by
  unfold xor12PointW
  split_ifs
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le _))
  · exact totalDegree_X_le _

noncomputable def extraPolyW (j : ℕ) : MvPolynomial (Fin 15) WideE :=
  if j < 28 then (aVarW ⟨8, by omega⟩) ^ j
  else if j < 56 then (aVarW ⟨9, by omega⟩) ^ (j - 28)
  else 0

private theorem extraPolyW_deg (j : ℕ) : (extraPolyW j).totalDegree ≤ 27 := by
  unfold extraPolyW
  split_ifs with h1 h2
  · exact (totalDegree_pow_le _ j 1 (totalDegree_X_le _)).trans (by omega)
  · exact (totalDegree_pow_le _ (j - 28) 1 (totalDegree_X_le _)).trans (by omega)
  · simp

/-- Homogeneous `lineBasis` over any `[Field K]`: satisfies `homLineBasisK i num den = den^i * lineBasis i (num / den)`. -/
noncomputable def homLineBasisK {K : Type*} [Field K] (i : ℕ) (num den : MvPolynomial (Fin 15) K) :
    MvPolynomial (Fin 15) K :=
  if _h : i = 0 then 1
  else
    (if i % 2 = 0 then 1 else num) *
      homLineBasisK (i / 2) (2 * num * num - den * den) (den * den)
termination_by i
decreasing_by omega

noncomputable abbrev homLineBasisW (i : ℕ) (num den : MvPolynomial (Fin 15) WideE) :
    MvPolynomial (Fin 15) WideE :=
  homLineBasisK i num den

private theorem homLineBasisK_deg {K : Type*} [Field K] :
    ∀ (i : ℕ) (num den : MvPolynomial (Fin 15) K) (B : ℕ),
      num.totalDegree ≤ B → den.totalDegree ≤ B →
      (homLineBasisK i num den).totalDegree ≤ i * B := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro num den B hnum hden
    rw [homLineBasisK]
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceDIte, MvPolynomial.totalDegree_one, Nat.zero_le]
    · simp only [h0, ↓reduceDIte]
      have h2 : (2 : MvPolynomial (Fin 15) K).totalDegree = 0 := by
        rw [show (2 : MvPolynomial (Fin 15) K) = MvPolynomial.C 2 from rfl, MvPolynomial.totalDegree_C]
      have hnum2 : (2 * num * num - den * den).totalDegree ≤ 2 * B := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h2n : (2 * num).totalDegree ≤ B := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
          omega
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hden2 : (den * den).totalDegree ≤ 2 * B :=
        (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hrec := ih (i / 2) (by omega) (2 * num * num - den * den) (den * den) (2 * B) hnum2 hden2
      by_cases hmod : i % 2 = 0
      · simp only [hmod, ↓reduceIte, one_mul]
        have hdiv : i / 2 * 2 ≤ i := Nat.div_mul_le_self i 2
        have hle : i / 2 * (2 * B) ≤ i * B := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right B hdiv
        exact hrec.trans hle
      · simp only [hmod, ↓reduceIte]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hdiv : 1 + i / 2 * 2 = i := by omega
        have hle : B + i / 2 * (2 * B) = i * B := by
          calc B + i / 2 * (2 * B) = (1 + i / 2 * 2) * B := by ring
            _ = i * B := by rw [hdiv]
        omega

private theorem homLineBasisK_eval {K : Type*} [Field K] (v : Fin 15 → K) :
    ∀ (i : ℕ) (num den : MvPolynomial (Fin 15) K),
      MvPolynomial.eval v den ≠ 0 →
      MvPolynomial.eval v (homLineBasisK i num den) =
        (MvPolynomial.eval v den) ^ i *
          PTOP.ProtocolRecords.lineBasis i (MvPolynomial.eval v num / MvPolynomial.eval v den) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro num den hden
    conv_lhs => rw [homLineBasisK]
    conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte, map_one, pow_zero, mul_one]
    · simp only [h0, ↓reduceDIte, ↓reduceIte]
      have hden2 : MvPolynomial.eval v (den * den) ≠ 0 := by
        rw [map_mul]; exact mul_ne_zero hden hden
      have hrec := ih (i / 2) (by omega) (2 * num * num - den * den) (den * den) hden2
      have hquot : MvPolynomial.eval v (2 * num * num - den * den) / MvPolynomial.eval v (den * den) =
          2 * (MvPolynomial.eval v num / MvPolynomial.eval v den) *
            (MvPolynomial.eval v num / MvPolynomial.eval v den) - 1 := by
        simp only [map_sub, map_mul, map_ofNat]
        exact homLineBasis_quot_field _ _ hden
      rw [hquot] at hrec
      by_cases hmod : i % 2 = 0
      · simp only [hmod, ↓reduceIte, one_mul]
        rw [hrec, map_mul, ← sq, ← pow_mul, show 2 * (i / 2) = i by omega]
      · simp only [hmod, ↓reduceIte, map_mul]
        rw [hrec, map_mul, ← sq, ← pow_mul]
        have heq : 2 * (i / 2) + 1 = i := by omega
        set a := MvPolynomial.eval v num
        set b := MvPolynomial.eval v den
        set L := PTOP.ProtocolRecords.lineBasis (i / 2) (2 * (a / b) * (a / b) - 1)
        have hstep : a * (b ^ (2 * (i / 2)) * L) = b ^ (2 * (i / 2) + 1) * (a / b * L) := by
          rw [pow_succ, mul_assoc, ← mul_assoc b (a / b), mul_div_cancel₀ _ hden, mul_left_comm]
        rw [hstep, heq]

noncomputable def denPolyK {K : Type*} [Field K] (t : MvPolynomial (Fin 15) K) :
    MvPolynomial (Fin 15) K :=
  1 + t * t

noncomputable abbrev denPolyW (t : MvPolynomial (Fin 15) WideE) : MvPolynomial (Fin 15) WideE :=
  denPolyK t

private theorem denPolyK_deg {K : Type*} [Field K] (t : MvPolynomial (Fin 15) K) (ht : t.totalDegree ≤ 1) :
    (denPolyK t).totalDegree ≤ 2 := by
  unfold denPolyK
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-- Cleared circle functional for coord `j` (`j / 4 ≤ maxK`), multiplied by `(1 + t²)^(2*maxK + 2)`. -/
noncomputable def circleClearedK {K : Type*} [Field K] (maxK : ℕ) (t : MvPolynomial (Fin 15) K) (j : ℕ) :
    MvPolynomial (Fin 15) K :=
  let d := denPolyK t
  let numU := 1 - 6 * (t * t) + (t * t) * (t * t)
  let denU := d * d
  let fac := match j % 4 with
    | 0 => d * d
    | 1 => 2 * t * d
    | 2 => (1 - t * t) * d
    | _ => 2 * t * (1 - t * t)
  fac * homLineBasisK (j / 4) numU denU * d ^ (2 * (maxK - j / 4))

noncomputable abbrev circleClearedW (maxK : ℕ) (t : MvPolynomial (Fin 15) WideE) (j : ℕ) :
    MvPolynomial (Fin 15) WideE :=
  circleClearedK maxK t j

private theorem circleClearedW_deg (maxK : ℕ) (t : MvPolynomial (Fin 15) WideE) (ht : t.totalDegree ≤ 1)
    (j : ℕ) (hj : j / 4 ≤ maxK) :
    (circleClearedW maxK t j).totalDegree ≤ 4 * maxK + 4 := by
  unfold circleClearedW circleClearedK
  dsimp only
  have hd : (denPolyK t).totalDegree ≤ 2 := denPolyK_deg t ht
  have ht2 : (t * t).totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h1mt2 : (1 - t * t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ht2)
  have h2t : (2 * t).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have : (2 : MvPolynomial (Fin 15) WideE).totalDegree = 0 := by
      rw [show (2 : MvPolynomial (Fin 15) WideE) = MvPolynomial.C 2 from rfl, MvPolynomial.totalDegree_C]
    omega
  have hnumU : (1 - 6 * (t * t) + (t * t) * (t * t)).totalDegree ≤ 4 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have : (6 : MvPolynomial (Fin 15) WideE).totalDegree = 0 := by
        rw [show (6 : MvPolynomial (Fin 15) WideE) = MvPolynomial.C 6 from rfl, MvPolynomial.totalDegree_C]
      omega
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hdenU : (denPolyK t * denPolyK t).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hhom := homLineBasisK_deg (j / 4) _ _ 4 hnumU hdenU
  have hfac : (match j % 4 with
      | 0 => denPolyK t * denPolyK t
      | 1 => 2 * t * denPolyK t
      | 2 => (1 - t * t) * denPolyK t
      | _ => 2 * t * (1 - t * t)).totalDegree ≤ 4 := by
    have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> simp only [h]
    · exact hdenU
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hpad : ((denPolyK t) ^ (2 * (maxK - j / 4))).totalDegree ≤ 4 * (maxK - j / 4) :=
    (totalDegree_pow_le _ _ 2 hd).trans (by omega)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h2 := MvPolynomial.totalDegree_mul
    (match j % 4 with
      | 0 => denPolyK t * denPolyK t
      | 1 => 2 * t * denPolyK t
      | 2 => (1 - t * t) * denPolyK t
      | _ => 2 * t * (1 - t * t))
    (homLineBasisK (j / 4) (1 - 6 * (t * t) + t * t * (t * t)) (denPolyK t * denPolyK t))
  omega

theorem circleClearedW_eval {K : Type*} [Field K] (maxK : ℕ) (t : MvPolynomial (Fin 15) K)
    (v : Fin 15 → K) (j : ℕ) (hj : j / 4 ≤ maxK)
    (hden : 1 + MvPolynomial.eval v t * MvPolynomial.eval v t ≠ 0) :
    let tv := MvPolynomial.eval v t
    let d := 1 + tv * tv
    let zx := (1 - tv * tv) / d
    let zy := (2 * tv) / d
    MvPolynomial.eval v (circleClearedK maxK t j) =
      d ^ (2 * maxK + 2) *
        ((match j % 4 with | 0 => 1 | 1 => zy | 2 => zx | _ => zx * zy) *
          PTOP.ProtocolRecords.lineBasis (j / 4) (2 * zx * zx - 1)) := by
  dsimp only
  set tv := MvPolynomial.eval v t
  set d := 1 + tv * tv
  set zx := (1 - tv * tv) / d
  set zy := (2 * tv) / d
  have hdv : MvPolynomial.eval v (denPolyK t) = d := by
    simp [denPolyK, d, tv]
  have hdenU : MvPolynomial.eval v (denPolyK t * denPolyK t) ≠ 0 := by
    rw [map_mul, hdv]; exact mul_ne_zero hden hden
  unfold circleClearedK
  dsimp only
  rw [map_mul, map_mul, map_pow, hdv, homLineBasisK_eval v (j / 4) _ _ hdenU]
  have hquot : MvPolynomial.eval v (1 - 6 * (t * t) + t * t * (t * t)) /
      MvPolynomial.eval v (denPolyK t * denPolyK t) = 2 * zx * zx - 1 := by
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, hdv]
    exact circle_u_quot_field tv hden
  have hpow : (MvPolynomial.eval v (denPolyK t * denPolyK t)) ^ (j / 4) = d ^ (2 * (j / 4)) := by
    rw [map_mul, hdv, ← sq, ← pow_mul]
  rw [hquot, hpow]
  have hfac_eq : MvPolynomial.eval v (match j % 4 with
      | 0 => denPolyK t * denPolyK t
      | 1 => 2 * t * denPolyK t
      | 2 => (1 - t * t) * denPolyK t
      | _ => 2 * t * (1 - t * t)) =
      d ^ 2 * (match j % 4 with | 0 => 1 | 1 => zy | 2 => zx | _ => zx * zy) := by
    have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    have hcf := circle_fac_field tv hden j
    dsimp only at hcf
    rcases hm with h | h | h | h
    · simp only [h, map_mul, hdv] at hcf ⊢; exact hcf
    · simp only [h, map_mul, map_ofNat, hdv] at hcf ⊢; exact hcf
    · simp only [h, map_mul, map_sub, map_one, hdv] at hcf ⊢; exact hcf
    · simp only [h, map_mul, map_sub, map_one, map_ofNat] at hcf ⊢; exact hcf
  rw [hfac_eq]
  have hexp : 2 + 2 * (j / 4) + 2 * (maxK - j / 4) = 2 * maxK + 2 := by omega
  set f := match j % 4 with | 0 => 1 | 1 => zy | 2 => zx | _ => zx * zy
  set L := PTOP.ProtocolRecords.lineBasis (j / 4) (2 * zx * zx - 1)
  have hrearr : d ^ 2 * f * (d ^ (2 * (j / 4)) * L) * d ^ (2 * (maxK - j / 4)) =
      d ^ (2 + 2 * (j / 4) + 2 * (maxK - j / 4)) * (f * L) := by
    rw [pow_add, pow_add]; ring
  rw [hrearr, hexp]

noncomputable def commonDen0W (maxK : ℕ) : MvPolynomial (Fin 15) WideE :=
  (denPolyW t0VarW) ^ (2 * maxK + 2)

noncomputable def commonDen1W (maxK : ℕ) : MvPolynomial (Fin 15) WideE :=
  (denPolyW t1VarW) ^ (2 * maxK + 2)

private theorem commonDen0W_deg (maxK : ℕ) : (commonDen0W maxK).totalDegree ≤ 4 * maxK + 4 :=
  (totalDegree_pow_le _ _ 2 (denPolyK_deg t0VarW (totalDegree_X_le _))).trans (by omega)

private theorem commonDen1W_deg (maxK : ℕ) : (commonDen1W maxK).totalDegree ≤ 4 * maxK + 4 :=
  (totalDegree_pow_le _ _ 2 (denPolyK_deg t1VarW (totalDegree_X_le _))).trans (by omega)

noncomputable def weightClearedW (maxK : ℕ) (kind : Fin 7) (j : ℕ) :
    MvPolynomial (Fin 15) WideE :=
  let D0 := commonDen0W maxK
  let D1 := commonDen1W maxK
  let r := tau j
  match kind.val with
  | 0 => MvPolynomial.C (if isInactiveNat r then (1 : WideE) else 0) * D0 * D1
  | 1 => eqPolyW r aVarW * D0 * D1
  | 2 => eqPolyW r succPointW * D0 * D1
  | 3 => eqPolyW r xor12PointW * D0 * D1
  | 4 => extraPolyW j * D0 * D1
  | 5 => circleClearedW maxK t0VarW j * D1
  | _ => circleClearedW maxK t1VarW j * D0

private theorem weightClearedW_deg (maxK : ℕ) (kind : Fin 7) (j : ℕ) (hj : j / 4 ≤ maxK) :
    (weightClearedW maxK kind j).totalDegree ≤ 8 * maxK + 63 := by
  have hD0 := commonDen0W_deg maxK
  have hD1 := commonDen1W_deg maxK
  unfold weightClearedW
  dsimp only
  fin_cases kind <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  · have hC : (MvPolynomial.C (if isInactiveNat (tau j) then (1 : WideE) else 0) :
        MvPolynomial (Fin 15) WideE).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (if isInactiveNat (tau j) then (1 : WideE) else 0)) (commonDen0W maxK)
    have h2 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (if isInactiveNat (tau j) then (1 : WideE) else 0) * commonDen0W maxK) (commonDen1W maxK)
    omega
  · have h1 := eqPolyW_totalDegree_le (tau j) aVarW (fun _ => 1) (fun c => totalDegree_X_le _)
    have hsum : (∑ _ : Fin 10, 1) = 10 := by decide
    rw [hsum] at h1
    have h2 := MvPolynomial.totalDegree_mul (eqPolyW (tau j) aVarW) (commonDen0W maxK)
    have h3 := MvPolynomial.totalDegree_mul (eqPolyW (tau j) aVarW * commonDen0W maxK) (commonDen1W maxK)
    omega
  · have h1 := eqPolyW_totalDegree_le (tau j) succPointW (fun c => 10 - c.val) succPointW_deg
    rw [succPointW_deg_sum] at h1
    have h2 := MvPolynomial.totalDegree_mul (eqPolyW (tau j) succPointW) (commonDen0W maxK)
    have h3 := MvPolynomial.totalDegree_mul (eqPolyW (tau j) succPointW * commonDen0W maxK) (commonDen1W maxK)
    omega
  · have h1 := eqPolyW_totalDegree_le (tau j) xor12PointW (fun _ => 1) xor12PointW_deg
    have hsum : (∑ _ : Fin 10, 1) = 10 := by decide
    rw [hsum] at h1
    have h2 := MvPolynomial.totalDegree_mul (eqPolyW (tau j) xor12PointW) (commonDen0W maxK)
    have h3 := MvPolynomial.totalDegree_mul (eqPolyW (tau j) xor12PointW * commonDen0W maxK) (commonDen1W maxK)
    omega
  · have h1 := extraPolyW_deg j
    have h2 := MvPolynomial.totalDegree_mul (extraPolyW j) (commonDen0W maxK)
    have h3 := MvPolynomial.totalDegree_mul (extraPolyW j * commonDen0W maxK) (commonDen1W maxK)
    omega
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (by have h1 := circleClearedW_deg maxK t0VarW (totalDegree_X_le _) j hj; omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (by have h1 := circleClearedW_deg maxK t1VarW (totalDegree_X_le _) j hj; omega)

noncomputable def pubWClearedW (maxK : ℕ) (j : ℕ) : MvPolynomial (Fin 15) WideE :=
  ∑ kind : Fin 7, kapVarW ^ kind.val * weightClearedW maxK kind j

private theorem pubWClearedW_deg (maxK : ℕ) (j : ℕ) (hj : j / 4 ≤ maxK) :
    (pubWClearedW maxK j).totalDegree ≤ 8 * maxK + 69 := by
  unfold pubWClearedW
  refine totalDegree_sum_le Finset.univ _ _ fun kind _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hk := (totalDegree_pow_le kapVarW kind.val 1 (totalDegree_X_le _)).trans (by omega : kind.val * 1 ≤ 6)
  have hw := weightClearedW_deg maxK kind j hj
  omega

noncomputable def foldWClearedW (maxK : ℕ) (j : ℕ) : MvPolynomial (Fin 15) WideE :=
  MvPolynomial.C ((4 : WideE)⁻¹) *
    ∑ t : Fin 4, pubWClearedW maxK (4 * j + t.val) * a0VarW ^ ((![0, 3, 2, 1] : Fin 4 → ℕ) t)

private theorem foldWClearedW_deg (maxK : ℕ) (j : ℕ) (hj : j ≤ maxK) :
    (foldWClearedW maxK j).totalDegree ≤ 8 * maxK + 72 := by
  unfold foldWClearedW
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine totalDegree_sum_le Finset.univ _ _ fun t _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hp := pubWClearedW_deg maxK (4 * j + t.val) (by omega)
  have ha : (a0VarW ^ ((![0, 3, 2, 1] : Fin 4 → ℕ) t)).totalDegree ≤ 3 := by
    have hle : ((![0, 3, 2, 1] : Fin 4 → ℕ) t) ≤ 3 := by fin_cases t <;> decide
    exact (totalDegree_pow_le a0VarW _ 1 (totalDegree_X_le _)).trans (by omega)
  omega

noncomputable def tailColClearedW (maxK : ℕ) (j : ℕ) (k : Fin 21) :
    MvPolynomial (Fin 15) WideE :=
  if h : k.val < 7 then weightClearedW maxK ⟨k.val, h⟩ j
  else if k.val < 14 then
    MvPolynomial.C ((4 : WideE)⁻¹) *
      ∑ t : Fin 4,
        if k.val = 7 + j % 4 + ((![0, 3, 2, 1] : Fin 4 → ℕ) t) then
          pubWClearedW maxK (4 * (j / 4) + t.val)
        else 0
  else
    MvPolynomial.C ((4 : WideE)⁻¹) *
      ∑ t : Fin 4,
        if k.val = 14 + (j / 4) % 4 + ((![0, 3, 2, 1] : Fin 4 → ℕ) t) then
          foldWClearedW maxK (4 * (j / 16) + t.val) * a0VarW ^ (j % 4)
        else 0

private theorem tailColClearedW_deg_lt14 (maxK : ℕ) (j : ℕ) (hj : j / 4 ≤ maxK)
    (k : Fin 21) (hk : k.val < 14) :
    (tailColClearedW maxK j k).totalDegree ≤ 8 * maxK + 69 := by
  unfold tailColClearedW
  by_cases h7 : k.val < 7
  · rw [dite_eq_left h7]
    exact (weightClearedW_deg maxK ⟨k.val, h7⟩ j hj).trans (by omega)
  · rw [dite_eq_right h7, ite_eq_left hk]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine totalDegree_sum_le Finset.univ _ _ fun t _ => ?_
    split_ifs
    · exact pubWClearedW_deg maxK (4 * (j / 4) + t.val) (by omega)
    · simp

private theorem tailColClearedW_deg_all (maxK : ℕ) (j : ℕ) (hj : 4 * (j / 16) + 3 ≤ maxK)
    (k : Fin 21) :
    (tailColClearedW maxK j k).totalDegree ≤ 8 * maxK + 75 := by
  by_cases hk : k.val < 14
  · exact (tailColClearedW_deg_lt14 maxK j (by omega) k hk).trans (by omega)
  · unfold tailColClearedW
    have h7 : ¬ k.val < 7 := by omega
    rw [dite_eq_right h7, ite_eq_right hk]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine totalDegree_sum_le Finset.univ _ _ fun t _ => ?_
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hf := foldWClearedW_deg maxK (4 * (j / 16) + t.val) (by omega)
      have ha := (totalDegree_pow_le a0VarW (j % 4) 1 (totalDegree_X_le _)).trans (by omega : j % 4 * 1 ≤ 3)
      omega
    · simp

noncomputable def famTailClearedW (maxK : ℕ) (fam : Fin 2) (channel : Fin 3) (d : ℕ) (k : Fin 21) :
    MvPolynomial (Fin 15) WideE :=
  let ch := channel.val + 1
  let sc := (if fam = 0 then a0VarW else a1VarW) ^ ch
  let coord := (if fam = 0 then 4 * d + ch else 16 * d + 4 * ch) % 1024
  let dep := (if fam = 0 then 4 * d else 16 * d) % 1024
  tailColClearedW maxK coord k - sc * tailColClearedW maxK dep k

private theorem famTailClearedW_fam0_deg (d : ℕ) (hd : d ≤ 64) (channel : Fin 3)
    (k : Fin 21) (hk : k.val < 14) :
    (famTailClearedW 64 0 channel d k).totalDegree ≤ 584 := by
  unfold famTailClearedW
  dsimp only
  simp only [↓reduceIte]
  have h1 := tailColClearedW_deg_lt14 64 ((4 * d + (channel.val + 1)) % 1024) (by omega) k hk
  have h2 := tailColClearedW_deg_lt14 64 ((4 * d) % 1024) (by omega) k hk
  have hsc : (a0VarW ^ (channel.val + 1)).totalDegree ≤ 3 :=
    (totalDegree_pow_le a0VarW (channel.val + 1) 1 (totalDegree_X_le _)).trans (by omega)
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private theorem famTailClearedW_fam1_deg (d : ℕ) (hd : d ≤ 23) (channel : Fin 3) (k : Fin 21) :
    (famTailClearedW 95 1 channel d k).totalDegree ≤ 838 := by
  unfold famTailClearedW
  dsimp only
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
  have h1 := tailColClearedW_deg_all 95 ((16 * d + 4 * (channel.val + 1)) % 1024) (by omega) k
  have h2 := tailColClearedW_deg_all 95 ((16 * d) % 1024) (by omega) k
  have hsc : (a1VarW ^ (channel.val + 1)).totalDegree ≤ 3 :=
    (totalDegree_pow_le a1VarW (channel.val + 1) 1 (totalDegree_X_le _)).trans (by omega)
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

noncomputable def redTailClearedPoly (maxK : ℕ) (fam : Fin 2) (channel : Fin 3) (d : ℕ) (k : Fin 21) :
    MvPolynomial (Fin 22 ⊕ Fin 15) WideE :=
  MvPolynomial.rename Sum.inr (famTailClearedW maxK fam channel d k) -
    ∑ i : Fin 22,
      MvPolynomial.rename Sum.inl (remLineCoeff WideE 22 c22InvW d i) *
        MvPolynomial.rename Sum.inr (famTailClearedW maxK fam channel i.val k)

private theorem redTailClearedPoly_leftDeg (maxK : ℕ) (fam : Fin 2) (channel : Fin 3) (d : ℕ) (k : Fin 21) :
    LeftDegLe d (redTailClearedPoly maxK fam channel d k) := by
  unfold redTailClearedPoly
  refine leftDegLe_mono (leftDegLe_sub (leftDegLe_rename_inr _) ?_) (max_le (Nat.zero_le d) le_rfl)
  refine leftDegLe_sum Finset.univ _ fun i _ => ?_
  have h1 := leftDegLe_mono (leftDegLe_rename_inl (n := 15) (remLineCoeff WideE 22 c22InvW d i))
    (remLineCoeff_totalDegree_le 22 c22InvW d i)
  have h2 := leftDegLe_rename_inr (m := 22) (famTailClearedW maxK fam channel i.val k)
  simpa using leftDegLe_mul h1 h2

private theorem redTailClearedPoly_fam0_rightDeg (d : ℕ) (hd : d ≤ 64) (channel : Fin 3)
    (k : Fin 21) (hk : k.val < 14) :
    RightDegLe 584 (redTailClearedPoly 64 0 channel d k) := by
  unfold redTailClearedPoly
  refine rightDegLe_mono (rightDegLe_sub
    (rightDegLe_mono (rightDegLe_rename_inr _) (famTailClearedW_fam0_deg d hd channel k hk)) ?_)
    (max_le le_rfl le_rfl)
  refine rightDegLe_sum Finset.univ _ fun i _ => ?_
  have h1 := rightDegLe_rename_inl (n := 15) (remLineCoeff WideE 22 c22InvW d i)
  have h2 := rightDegLe_mono (rightDegLe_rename_inr (m := 22) (famTailClearedW 64 0 channel i.val k))
    (famTailClearedW_fam0_deg i.val (by omega) channel k hk)
  simpa using rightDegLe_mul h1 h2

private theorem redTailClearedPoly_fam1_rightDeg (d : ℕ) (hd : d ≤ 23) (channel : Fin 3) (k : Fin 21) :
    RightDegLe 838 (redTailClearedPoly 95 1 channel d k) := by
  unfold redTailClearedPoly
  refine rightDegLe_mono (rightDegLe_sub
    (rightDegLe_mono (rightDegLe_rename_inr _) (famTailClearedW_fam1_deg d hd channel k)) ?_)
    (max_le le_rfl le_rfl)
  refine rightDegLe_sum Finset.univ _ fun i _ => ?_
  have h1 := rightDegLe_rename_inl (n := 15) (remLineCoeff WideE 22 c22InvW d i)
  have h2 := rightDegLe_mono (rightDegLe_rename_inr (m := 22) (famTailClearedW 95 1 channel i.val k))
    (famTailClearedW_fam1_deg i.val (by omega) channel k)
  simpa using rightDegLe_mul h1 h2

/-- Uncleared row-0 polynomial for `v₀ 0 = reducedTailFixed c 0 0 22 0`. -/
noncomputable def fam0Row0Poly (d : ℕ) : MvPolynomial (Fin 15) WideE :=
  let c1 : WideE := if isInactiveNat (tau ((4 * d + 1) % 1024)) then 1 else 0
  let c0 : WideE := if isInactiveNat (tau ((4 * d) % 1024)) then 1 else 0
  MvPolynomial.C c1 - a0VarW * MvPolynomial.C c0

private theorem fam0Row0Poly_deg (d : ℕ) : (fam0Row0Poly d).totalDegree ≤ 1 := by
  unfold fam0Row0Poly
  dsimp only
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    exact totalDegree_X_le _

noncomputable def v0Entry0Poly : MvPolynomial (Fin 22 ⊕ Fin 15) WideE :=
  MvPolynomial.rename Sum.inr (fam0Row0Poly 22) -
    ∑ i : Fin 22,
      MvPolynomial.rename Sum.inl (remLineCoeff WideE 22 c22InvW 22 i) *
        MvPolynomial.rename Sum.inr (fam0Row0Poly i.val)

theorem v0Entry0Poly_leftDeg : LeftDegLe 22 v0Entry0Poly := by
  unfold v0Entry0Poly
  refine leftDegLe_mono (leftDegLe_sub (leftDegLe_rename_inr _) ?_) (max_le (Nat.zero_le 22) le_rfl)
  refine leftDegLe_sum Finset.univ _ fun i _ => ?_
  have h1 := leftDegLe_mono (leftDegLe_rename_inl (n := 15) (remLineCoeff WideE 22 c22InvW 22 i))
    (remLineCoeff_totalDegree_le 22 c22InvW 22 i)
  have h2 := leftDegLe_rename_inr (m := 22) (fam0Row0Poly i.val)
  simpa using leftDegLe_mul h1 h2

theorem v0Entry0Poly_rightDeg : RightDegLe 1 v0Entry0Poly := by
  unfold v0Entry0Poly
  refine rightDegLe_mono (rightDegLe_sub
    (rightDegLe_mono (rightDegLe_rename_inr _) (fam0Row0Poly_deg 22)) ?_) (max_le le_rfl le_rfl)
  refine rightDegLe_sum Finset.univ _ fun i _ => ?_
  have h1 := rightDegLe_rename_inl (n := 15) (remLineCoeff WideE 22 c22InvW 22 i)
  have h2 := rightDegLe_mono (rightDegLe_rename_inr (m := 22) (fam0Row0Poly i.val)) (fam0Row0Poly_deg i.val)
  simpa using rightDegLe_mul h1 h2

def row0Fin (i : Fin 12) : Fin 21 :=
  ⟨rows0List.getD i.val 0, by
    have h := allRangeAuxG_mem 5 0 12 _ (by decide) rows0_bounds_ok i.val (Nat.zero_le _) i.isLt
    rw [decide_eq_true_eq] at h; omega⟩

theorem row0Fin_lt14 (i : Fin 12) : (row0Fin i).val < 14 := by
  have h := allRangeAuxG_mem 5 0 12 _ (by decide) rows0_bounds_ok i.val (Nat.zero_le _) i.isLt
  exact decide_eq_true_eq.mp h

def row1Fin (i : Fin 6) : Fin 21 :=
  ⟨rows1List.getD i.val 0, by
    have h := allRangeAuxG_mem 4 0 6 _ (by decide) rows1_bounds_ok i.val (Nat.zero_le _) i.isLt
    exact (decide_eq_true_eq.mp h).2⟩

theorem row1Fin_ge14 (i : Fin 6) : 14 ≤ (row1Fin i).val := by
  have h := allRangeAuxG_mem 4 0 6 _ (by decide) rows1_bounds_ok i.val (Nat.zero_le _) i.isLt
  exact (decide_eq_true_eq.mp h).1

def col0ChFin (j : Fin 12) : Fin 3 :=
  ⟨cols0Ch j.val, by
    have h := allRangeAuxG_mem 5 0 12 _ (by decide) cols0_bounds_ok j.val (Nat.zero_le _) j.isLt
    exact (decide_eq_true_eq.mp h).1⟩

def col0DFin (j : Fin 12) : Fin 234 :=
  ⟨cols0D j.val - 22, by
    have h := allRangeAuxG_mem 5 0 12 _ (by decide) cols0_bounds_ok j.val (Nat.zero_le _) j.isLt
    have h' := decide_eq_true_eq.mp h; omega⟩

theorem col0D_eq (j : Fin 12) : 22 + (col0DFin j).val = cols0D j.val := by
  have h := allRangeAuxG_mem 5 0 12 _ (by decide) cols0_bounds_ok j.val (Nat.zero_le _) j.isLt
  have h' := decide_eq_true_eq.mp h; dsimp [col0DFin]; omega

theorem col0D_le64 (j : Fin 12) : cols0D j.val ≤ 64 := by
  have h := allRangeAuxG_mem 5 0 12 _ (by decide) cols0_bounds_ok j.val (Nat.zero_le _) j.isLt
  exact (decide_eq_true_eq.mp h).2.2

def col1ChFin (j : Fin 6) : Fin 3 :=
  ⟨cols1Ch j.val, by
    have h := allRangeAuxG_mem 4 0 6 _ (by decide) cols1_bounds_ok j.val (Nat.zero_le _) j.isLt
    exact (decide_eq_true_eq.mp h).1⟩

def col1DFin (j : Fin 6) : Fin 42 :=
  ⟨cols1D j.val - 22, by
    have h := allRangeAuxG_mem 4 0 6 _ (by decide) cols1_bounds_ok j.val (Nat.zero_le _) j.isLt
    have h' := decide_eq_true_eq.mp h; omega⟩

theorem col1D_eq (j : Fin 6) : 22 + (col1DFin j).val = cols1D j.val := by
  have h := allRangeAuxG_mem 4 0 6 _ (by decide) cols1_bounds_ok j.val (Nat.zero_le _) j.isLt
  have h' := decide_eq_true_eq.mp h; dsimp [col1DFin]; omega

theorem col1D_le23 (j : Fin 6) : cols1D j.val ≤ 23 := by
  have h := allRangeAuxG_mem 4 0 6 _ (by decide) cols1_bounds_ok j.val (Nat.zero_le _) j.isLt
  exact (decide_eq_true_eq.mp h).2.2

noncomputable def a0Poly : Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 22 ⊕ Fin 15) WideE) :=
  Matrix.of fun i j => redTailClearedPoly 64 0 (col0ChFin j) (cols0D j.val) (row0Fin i)

noncomputable def a1Poly : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 22 ⊕ Fin 15) WideE) :=
  Matrix.of fun i j => redTailClearedPoly 95 1 (col1ChFin j) (cols1D j.val) (row1Fin i)

theorem a0Poly_det_leftDeg : LeftDegLe 321 a0Poly.det := by
  have h := leftDegLe_det a0Poly (fun j => cols0D j.val) fun i j =>
    redTailClearedPoly_leftDeg 64 0 (col0ChFin j) (cols0D j.val) (row0Fin i)
  rwa [cols0_sumD_ok] at h

theorem a0Poly_det_rightDeg : RightDegLe 7008 a0Poly.det := by
  have h := rightDegLe_det a0Poly (fun _ => 584) fun i j =>
    redTailClearedPoly_fam0_rightDeg (cols0D j.val) (col0D_le64 j) (col0ChFin j) (row0Fin i) (row0Fin_lt14 i)
  simpa using h

theorem a1Poly_det_leftDeg : LeftDegLe 135 a1Poly.det := by
  have h := leftDegLe_det a1Poly (fun j => cols1D j.val) fun i j =>
    redTailClearedPoly_leftDeg 95 1 (col1ChFin j) (cols1D j.val) (row1Fin i)
  rwa [cols1_sumD_ok] at h

theorem a1Poly_det_rightDeg : RightDegLe 5028 a1Poly.det := by
  have h := rightDegLe_det a1Poly (fun _ => 838) fun i j =>
    redTailClearedPoly_fam1_rightDeg (cols1D j.val) (col1D_le23 j) (col1ChFin j) (row1Fin i)
  simpa using h

end TailPolys

/-! ## 4. Evaluation Bridge: `AttemptChallenge` ↔ `WideE` Polynomials -/

section RealEval

theorem isInactiveNat_iff_mem_copyInactive (r : Fin 1024) :
    isInactiveNat r.val = true ↔ r ∈ R0P.copyInactiveRows := by
  have h := allRangeAuxG_mem 11 0 1024 _ (by decide) isInactiveNat_matches_copyActive r.val (Nat.zero_le _) r.isLt
  rw [beq_iff_eq] at h
  have hfin : (⟨r.val % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = r :=
    Fin.ext (Nat.mod_eq_of_lt r.isLt)
  rw [hfin] at h
  rw [h, decide_eq_true_eq, R0P.copyInactiveRows, Finset.mem_filter]
  exact ⟨fun hr => ⟨Finset.mem_univ _, hr⟩, fun hr => hr.2⟩

theorem tau_lt_1024 (j : ℕ) (hj : j < 1024) : tau j < 1024 := by
  have h := allRangeAuxG_mem 11 0 1024 _ (by decide) tauNat_matches_tau j (Nat.zero_le _) hj
  rw [beq_iff_eq] at h
  rw [← h]; unfold tauNat; omega

private theorem issuedOf_order_eq (fallback : QM31 × QM31) (x : AttemptChallenge) (j : Fin 1024) :
    (issuedOf fallback x).order j = physicalRow ⟨tau j.val, tau_lt_1024 j.val j.isLt⟩ := by
  rw [issuedOf_order]
  congr 1; apply Fin.ext; exact source_tau j

private theorem embed_eq_eval (pts : Fin 10 → QM31) (ptsW : Fin 10 → MvPolynomial (Fin 15) WideE)
    (v : Fin 15 → WideE) (hpts : ∀ c : Fin 10, MvPolynomial.eval v (ptsW c) = qm31ToW (pts c))
    (row : Fin 1024) :
    MvPolynomial.eval v (eqPolyW row.val ptsW) =
      qm31ToW (PTOP.EarlyRows.mle (Pi.single (physicalRow row) 1) (List.ofFn pts)) := by
  have h_eq : PTOP.EarlyRows.mle (Pi.single (physicalRow row) (1 : QM31)) (List.ofFn pts) =
      ∏ c : Fin 10, if row.val.testBit (9 - c.val) then pts c else 1 - pts c := by
    have h1 := eqPoly_eval_mle row (fun c => MvPolynomial.X ⟨c.val, by omega⟩)
      (fun i : Fin 12 => if h : i.val < 10 then pts ⟨i.val, h⟩ else 0)
    have hpts_list : List.ofFn (fun c : Fin 10 =>
        MvPolynomial.eval (fun i : Fin 12 => if h : i.val < 10 then pts ⟨i.val, h⟩ else 0)
          (MvPolynomial.X ⟨c.val, by omega⟩)) = List.ofFn pts := by
      congr 1; funext c; simp [c.isLt]
    rw [hpts_list] at h1
    rw [← h1]
    unfold eqPoly
    rw [map_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    split_ifs <;> simp [c.isLt]
  rw [h_eq, map_prod]
  unfold eqPolyW
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs
  · exact hpts c
  · rw [map_sub, map_one, map_sub, map_one, hpts c]

private theorem ringHom_succ_comb {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a p : R) :
    f a + f p - 2 * f a * f p = f (a + p - (a * p + a * p)) := by
  simp only [map_sub, map_add, map_mul]
  ring

private theorem commRing_succ_eq {R : Type*} [CommRing R] (a p : R) :
    a + p - (a * p + a * p) = a + p - 2 * a * p := by ring

private theorem succPointW_eval (x : AttemptChallenge) (c : Fin 10) :
    MvPolynomial.eval (chalVec15Of x) (succPointW c) =
      qm31ToW (R0P.SemSource.successorPoint x.alpha c) := by
  have hcarry : ∀ k : ℕ, k ≤ 9 →
      MvPolynomial.eval (chalVec15Of x) (succCarryW k) =
        qm31ToW (R0P.SemSource.succCarry x.alpha k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [succCarryW, R0P.SemSource.succCarry]
    | succ k ih =>
      intro hk
      rw [succCarryW, R0P.SemSource.succCarry, map_mul, ih (by omega),
          dif_pos (by omega : k < 10)]
      have ha : MvPolynomial.eval (chalVec15Of x) (aVarW ⟨9 - k, by omega⟩) =
          qm31ToW (x.alpha ⟨9 - k, by omega⟩) := by
        simp [aVarW, chalVec15Of, PTOP.GuardModel.embed, show 9 - k < 10 by omega]
      rw [ha, ← map_mul, mul_comm]
  unfold succPointW
  dsimp only
  have ha : MvPolynomial.eval (chalVec15Of x) (aVarW c) = qm31ToW (x.alpha c) := by
    simp [aVarW, chalVec15Of, PTOP.GuardModel.embed, c.isLt]
  rw [map_sub, map_add, map_mul, map_mul, map_ofNat, ha, hcarry (9 - c.val) (by omega),
      ringHom_succ_comb]
  rfl

private theorem xor12PointW_eval (x : AttemptChallenge) (c : Fin 10) :
    MvPolynomial.eval (chalVec15Of x) (xor12PointW c) =
      qm31ToW (R0P.SemSource.xor12Point x.alpha c) := by
  fin_cases c <;>
    simp [xor12PointW, R0P.SemSource.xor12Point, aVarW, chalVec15Of, PTOP.GuardModel.embed]

private theorem weightClearedW_eval_real_0 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (maxK : ℕ) (j : Fin 1024) :
    MvPolynomial.eval (chalVec15Of x) (weightClearedW maxK 0 j.val) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2) *
      qm31ToW (weightAtFixed (issuedOf fallback x) 0 ((issuedOf fallback x).order j)) := by
  rw [issuedOf_order_eq fallback x j]
  set row : Fin 1024 := ⟨tau j.val, tau_lt_1024 j.val j.isLt⟩
  unfold weightClearedW weightAtFixed
  simp only [Fin.val_zero, ↓reduceIte, map_mul, MvPolynomial.eval_C,
    commonDen0W, commonDen1W, denPolyW, denPolyK, t0VarW, t1VarW, chalVec15Of, PTOP.GuardModel.embed,
    show ¬ (10 < 10) by omega, show ¬ (11 < 10) by omega, ↓reduceDIte, map_pow, map_add, map_one,
    MvPolynomial.eval_X]
  have hiff : physicalRow row ∈ PTOP.LinkModelPivot.allInactive (physicalRow 0) (issuedOf fallback x) ↔
      isInactiveNat row.val = true := by
    have h1 : physicalRow row ∈ PTOP.LinkModelPivot.allInactive (physicalRow 0) (issuedOf fallback x) ↔
        PTOP.GuardModel.inactive (issuedOf fallback x) row := Iff.rfl
    rw [h1, issuedOf_inactive_iff, ← isInactiveNat_iff_mem_copyInactive]
  by_cases hia : isInactiveNat row.val = true
  · have hia' : isInactiveNat (tau j.val) = true := hia
    rw [ite_eq_left hia', ite_eq_left (hiff.mpr hia), map_one, one_mul, mul_one]
  · have hia' : ¬ isInactiveNat (tau j.val) = true := hia
    rw [ite_eq_right hia', ite_eq_right (fun h => hia (hiff.mp h)), map_zero, zero_mul, zero_mul, mul_zero]

private theorem weightClearedW_eval_real_1234 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (maxK : ℕ) (kind : Fin 7) (hk1 : 1 ≤ kind.val) (hk4 : kind.val ≤ 4) (j : Fin 1024) :
    MvPolynomial.eval (chalVec15Of x) (weightClearedW maxK kind j.val) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2) *
      qm31ToW (weightAtFixed (issuedOf fallback x) kind ((issuedOf fallback x).order j)) := by
  rw [issuedOf_order_eq fallback x j]
  set row : Fin 1024 := ⟨tau j.val, tau_lt_1024 j.val j.isLt⟩
  set D0 : WideE := (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2)
  set D1 : WideE := (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2)
  have hD0 : MvPolynomial.eval (chalVec15Of x) (commonDen0W maxK) = D0 := by
    simp only [commonDen0W, denPolyW, denPolyK, t0VarW, chalVec15Of, PTOP.GuardModel.embed,
      map_pow, map_add, map_one, map_mul, MvPolynomial.eval_X, show ¬ (10 < 10) by omega, ↓reduceDIte, D0]
  have hD1 : MvPolynomial.eval (chalVec15Of x) (commonDen1W maxK) = D1 := by
    simp only [commonDen1W, denPolyW, denPolyK, t1VarW, chalVec15Of, PTOP.GuardModel.embed,
      map_pow, map_add, map_one, map_mul, MvPolynomial.eval_X, show ¬ (11 < 10) by omega, ↓reduceDIte, D1]
  have hkne0 : kind ≠ 0 := fun h => by subst h; omega
  have hwf : weightAtFixed (issuedOf fallback x) kind (physicalRow row) =
      rawWeight (issuedOf fallback x) kind row := by
    unfold weightAtFixed; rw [ite_eq_right hkne0]; rfl
  rw [hwf]
  have hcases : kind = ⟨1, by omega⟩ ∨ kind = ⟨2, by omega⟩ ∨ kind = ⟨3, by omega⟩ ∨ kind = ⟨4, by omega⟩ := by
    have : kind.val = 1 ∨ kind.val = 2 ∨ kind.val = 3 ∨ kind.val = 4 := by omega
    rcases this with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases hcases with h | h | h | h
  · rw [h]
    unfold weightClearedW
    dsimp only
    simp only [map_mul, hD0, hD1]
    rw [rawWeight_eval_1 fallback x row]
    have heq : MvPolynomial.eval (chalVec15Of x) (eqPolyW (tau j.val) aVarW) =
        qm31ToW (qEvalM (limbVec48Of x) (qEqPoly row.val qAlpha)) := by
      rw [qEqPoly_eval x row.val qAlpha aVar (fun c => by rw [qEvalM_qAlpha_of_x]; simp [aVar, chalVecOf, c.isLt]),
          eqPoly_eval_mle row aVar (chalVecOf x)]
      have halpha : List.ofFn (fun c : Fin 10 => MvPolynomial.eval (chalVecOf x) (aVar c)) = List.ofFn x.alpha := by
        congr 1; funext c; simp [aVar, chalVecOf, c.isLt]
      rw [halpha]
      exact embed_eq_eval x.alpha aVarW (chalVec15Of x)
        (fun c => by simp [aVarW, chalVec15Of, PTOP.GuardModel.embed, c.isLt]) row
    rw [heq, mul_assoc, mul_comm _ (D0 * D1)]
  · rw [h]
    unfold weightClearedW
    dsimp only
    simp only [map_mul, hD0, hD1]
    rw [rawWeight_eval_2 fallback x row]
    have heq : MvPolynomial.eval (chalVec15Of x) (eqPolyW (tau j.val) succPointW) =
        qm31ToW (qEvalM (limbVec48Of x) (qEqPoly row.val qSuccPoint)) := by
      rw [qEqPoly_eval x row.val qSuccPoint succPointPoly (qSuccPoint_eval x),
          eqPoly_eval_mle row succPointPoly (chalVecOf x)]
      have hpts : List.ofFn (fun c : Fin 10 => MvPolynomial.eval (chalVecOf x) (succPointPoly c)) =
          List.ofFn (R0P.SemSource.successorPoint x.alpha) := by
        congr 1; funext c; rw [succPointPoly_eval]; congr 1; funext k; simp [chalVecOf, k.isLt]
      rw [hpts]
      exact embed_eq_eval _ succPointW (chalVec15Of x) (succPointW_eval x) row
    rw [heq, mul_assoc, mul_comm _ (D0 * D1)]
  · rw [h]
    unfold weightClearedW
    dsimp only
    simp only [map_mul, hD0, hD1]
    rw [rawWeight_eval_3 fallback x row]
    have heq : MvPolynomial.eval (chalVec15Of x) (eqPolyW (tau j.val) xor12PointW) =
        qm31ToW (qEvalM (limbVec48Of x) (qEqPoly row.val qXor12Point)) := by
      rw [qEqPoly_eval x row.val qXor12Point xor12PointPoly (qXor12Point_eval x),
          eqPoly_eval_mle row xor12PointPoly (chalVecOf x)]
      have hpts : List.ofFn (fun c : Fin 10 => MvPolynomial.eval (chalVecOf x) (xor12PointPoly c)) =
          List.ofFn (R0P.SemSource.xor12Point x.alpha) := by
        congr 1; funext c; rw [xor12PointPoly_eval]; congr 1; funext k; simp [chalVecOf, k.isLt]
      rw [hpts]
      exact embed_eq_eval _ xor12PointW (chalVec15Of x) (xor12PointW_eval x) row
    rw [heq, mul_assoc, mul_comm _ (D0 * D1)]
  · rw [h]
    unfold weightClearedW
    dsimp only
    simp only [map_mul, hD0, hD1]
    rw [rawWeight_eval_4 fallback x j row rfl, qExtraPoly_eval x j.val]
    have heq : MvPolynomial.eval (chalVec15Of x) (extraPolyW j.val) =
        qm31ToW (MvPolynomial.eval (chalVecOf x) (extraPoly j.val)) := by
      unfold extraPolyW extraPoly
      split_ifs <;> simp [aVarW, aVar, chalVec15Of, chalVecOf, PTOP.GuardModel.embed, map_pow]
    rw [heq, mul_assoc, mul_comm _ (D0 * D1)]

private theorem weightClearedW_eval_real_56 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (maxK : ℕ) (p : Fin 2) (j : Fin 1024) (hj : j.val / 4 ≤ maxK) :
    MvPolynomial.eval (chalVec15Of x) (weightClearedW maxK ⟨5 + p.val, by omega⟩ j.val) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2) *
      qm31ToW (weightAtFixed (issuedOf fallback x) ⟨5 + p.val, by omega⟩ ((issuedOf fallback x).order j)) := by
  rw [issuedOf_order_eq fallback x j]
  set row : Fin 1024 := ⟨tau j.val, tau_lt_1024 j.val j.isLt⟩
  set D0 : WideE := (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2)
  set D1 : WideE := (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2)
  have hD0 : MvPolynomial.eval (chalVec15Of x) (commonDen0W maxK) = D0 := by
    simp only [commonDen0W, denPolyW, denPolyK, t0VarW, chalVec15Of, PTOP.GuardModel.embed,
      map_pow, map_add, map_one, map_mul, MvPolynomial.eval_X, show ¬ (10 < 10) by omega, ↓reduceDIte, D0]
  have hD1 : MvPolynomial.eval (chalVec15Of x) (commonDen1W maxK) = D1 := by
    simp only [commonDen1W, denPolyW, denPolyK, t1VarW, chalVec15Of, PTOP.GuardModel.embed,
      map_pow, map_add, map_one, map_mul, MvPolynomial.eval_X, show ¬ (11 < 10) by omega, ↓reduceDIte, D1]
  have hwf : weightAtFixed (issuedOf fallback x) ⟨5 + p.val, by omega⟩ (physicalRow row) =
      rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ row := by
    unfold weightAtFixed
    have hne : (⟨5 + p.val, by omega⟩ : Fin 7) ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne]; rfl
  rw [hwf, rawWeight_eval_circle fallback x p j row rfl]
  fin_cases p
  · have ht0W : 1 + MvPolynomial.eval (chalVec15Of x) t0VarW * MvPolynomial.eval (chalVec15Of x) t0VarW ≠ 0 := by
      simp only [t0VarW, MvPolynomial.eval_X, chalVec15Of, PTOP.GuardModel.embed,
        show ¬ (10 < 10) by omega, ↓reduceDIte]
      rw [← map_mul, ← map_one qm31ToW, ← map_add]
      exact fun h => ht0 ((map_eq_zero_iff qm31ToW (RingHom.injective _)).mp h)
    have hzx : (issuedOf fallback x).zx 0 = (1 - x.t0 * x.t0) / (1 + x.t0 * x.t0) := by
      rw [issuedOf_zx, ite_eq_left rfl]; unfold circleOf; rw [sq, ite_eq_right ht0]
    have hzy : (issuedOf fallback x).zy 0 = (2 * x.t0) / (1 + x.t0 * x.t0) := by
      rw [issuedOf_zy, ite_eq_left rfl]; unfold circleOf; rw [sq, ite_eq_right ht0]
    have hzxW : qm31ToW ((issuedOf fallback x).zx 0) =
        (1 - qm31ToW x.t0 * qm31ToW x.t0) / (1 + qm31ToW x.t0 * qm31ToW x.t0) := by
      rw [hzx, map_div₀, map_sub, map_add, map_one, map_mul]
    have hzyW : qm31ToW ((issuedOf fallback x).zy 0) =
        (2 * qm31ToW x.t0) / (1 + qm31ToW x.t0 * qm31ToW x.t0) := by
      rw [hzy, map_div₀, map_mul, map_add, map_one, map_mul, map_ofNat]
    unfold weightClearedW
    dsimp only
    simp only [Fin.val_zero, Nat.add_zero, map_mul, hD1]
    rw [circleClearedW_eval maxK t0VarW (chalVec15Of x) j.val hj ht0W]
    simp only [t0VarW, MvPolynomial.eval_X, chalVec15Of, PTOP.GuardModel.embed,
      show ¬ (10 < 10) by omega, ↓reduceDIte]
    have h0f : ∀ h : 0 < 2, (⟨0, h⟩ : Fin 2) = 0 := fun _ => rfl
    simp only [h0f]
    rw [lineBasis_map qm31ToW, map_sub, map_mul, map_mul, map_ofNat, map_one, hzxW]
    have hm : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> simp only [h, map_one, map_mul, hzxW, hzyW] <;> rw [mul_right_comm]
  · have ht1W : 1 + MvPolynomial.eval (chalVec15Of x) t1VarW * MvPolynomial.eval (chalVec15Of x) t1VarW ≠ 0 := by
      simp only [t1VarW, MvPolynomial.eval_X, chalVec15Of, PTOP.GuardModel.embed,
        show ¬ (11 < 10) by omega, ↓reduceDIte]
      rw [← map_mul, ← map_one qm31ToW, ← map_add]
      exact fun h => ht1 ((map_eq_zero_iff qm31ToW (RingHom.injective _)).mp h)
    have hzx : (issuedOf fallback x).zx 1 = (1 - x.t1 * x.t1) / (1 + x.t1 * x.t1) := by
      rw [issuedOf_zx, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; unfold circleOf; rw [sq, ite_eq_right ht1]
    have hzy : (issuedOf fallback x).zy 1 = (2 * x.t1) / (1 + x.t1 * x.t1) := by
      rw [issuedOf_zy, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; unfold circleOf; rw [sq, ite_eq_right ht1]
    have hzxW : qm31ToW ((issuedOf fallback x).zx 1) =
        (1 - qm31ToW x.t1 * qm31ToW x.t1) / (1 + qm31ToW x.t1 * qm31ToW x.t1) := by
      rw [hzx, map_div₀, map_sub, map_add, map_one, map_mul]
    have hzyW : qm31ToW ((issuedOf fallback x).zy 1) =
        (2 * qm31ToW x.t1) / (1 + qm31ToW x.t1 * qm31ToW x.t1) := by
      rw [hzy, map_div₀, map_mul, map_add, map_one, map_mul, map_ofNat]
    unfold weightClearedW
    dsimp only
    simp only [Fin.val_one, map_mul, hD0]
    rw [circleClearedW_eval maxK t1VarW (chalVec15Of x) j.val hj ht1W]
    simp only [t1VarW, MvPolynomial.eval_X, chalVec15Of, PTOP.GuardModel.embed,
      show ¬ (11 < 10) by omega, ↓reduceDIte]
    have h1f : ∀ h : 1 < 2, (⟨1, h⟩ : Fin 2) = 1 := fun _ => rfl
    simp only [h1f]
    rw [lineBasis_map qm31ToW, map_sub, map_mul, map_mul, map_ofNat, map_one, hzxW]
    have hm : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> simp only [h, map_one, map_mul, hzxW, hzyW] <;> rw [mul_right_comm, mul_comm D1 D0]

private theorem weightClearedW_eval_real (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (maxK : ℕ) (kind : Fin 7) (j : Fin 1024) (hj : j.val / 4 ≤ maxK) :
    MvPolynomial.eval (chalVec15Of x) (weightClearedW maxK kind j.val) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2) *
      qm31ToW (weightAtFixed (issuedOf fallback x) kind ((issuedOf fallback x).order j)) := by
  by_cases h0 : kind.val = 0
  · have hk : kind = 0 := Fin.ext h0; subst hk
    exact weightClearedW_eval_real_0 fallback x maxK j
  · by_cases h4 : kind.val ≤ 4
    · exact weightClearedW_eval_real_1234 fallback x maxK kind (by omega) h4 j
    · by_cases h5 : kind.val = 5
      · have hk : kind = ⟨5 + (0 : Fin 2).val, by omega⟩ := Fin.ext h5
        rw [hk]; exact weightClearedW_eval_real_56 fallback x ht0 ht1 maxK 0 j hj
      · have h6 : kind.val = 6 := by have := kind.isLt; omega
        have hk : kind = ⟨5 + (1 : Fin 2).val, by omega⟩ := Fin.ext h6
        rw [hk]; exact weightClearedW_eval_real_56 fallback x ht0 ht1 maxK 1 j hj

private theorem pubWClearedW_eval_real (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (maxK : ℕ) (j : Fin 1024) (hj : j.val / 4 ≤ maxK) :
    MvPolynomial.eval (chalVec15Of x) (pubWClearedW maxK j.val) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2) *
      publicWeightFixed (issuedOf fallback x) j := by
  unfold pubWClearedW publicWeightFixed
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kind _ => ?_
  rw [map_mul, map_pow, weightClearedW_eval_real fallback x ht0 ht1 maxK kind j hj]
  have hkap : MvPolynomial.eval (chalVec15Of x) kapVarW = (issuedOf fallback x).kappa := by
    rw [issuedOf_kappa]; simp [kapVarW, chalVec15Of]
  rw [hkap, PTOP.GuardModel.embed, mul_left_comm]

private theorem mul_inv4_rearr {K : Type*} [Field K] (c D x y : K) :
    c * (D * x * y) = D * (x * y * c) := by ring

private theorem foldWClearedW_eval_real (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (maxK : ℕ) (j : Fin 256) (hj : j.val ≤ maxK) :
    MvPolynomial.eval (chalVec15Of x) (foldWClearedW maxK j.val) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2) *
      foldedWeightFixed (issuedOf fallback x) j := by
  unfold foldWClearedW foldedWeightFixed
  rw [map_mul, MvPolynomial.eval_C, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h4j : 4 * j.val + t.val < 1024 := by omega
  rw [map_mul, map_pow,
      pubWClearedW_eval_real fallback x ht0 ht1 maxK ⟨4 * j.val + t.val, h4j⟩ (by dsimp; omega)]
  have ha0 : MvPolynomial.eval (chalVec15Of x) a0VarW = (issuedOf fallback x).alpha0 := by
    rw [issuedOf_alpha0]; simp [a0VarW, chalVec15Of]
  rw [ha0, div_eq_mul_inv, mul_assoc ((1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2)),
      mul_left_comm (4 : WideE)⁻¹, mul_comm (4 : WideE)⁻¹]

private theorem tailColClearedW_eval_real_lt14 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (maxK : ℕ) (j : Fin 1024) (hj : j.val / 4 ≤ maxK) (k : Fin 21) (hk : k.val < 14) :
    MvPolynomial.eval (chalVec15Of x) (tailColClearedW maxK j.val k) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2) *
      tailColumnFixed (issuedOf fallback x) j k := by
  unfold tailColClearedW tailColumnFixed
  dsimp only
  by_cases h0 : k.val = 0
  · have h7 : k.val < 7 := by omega
    rw [dite_eq_left h7, ite_eq_left h0]
    have hk0 : (⟨k.val, h7⟩ : Fin 7) = 0 := Fin.ext h0
    rw [hk0]
    unfold PTOP.GuardModel.embed
    rw [weightClearedW_eval_real fallback x ht0 ht1 maxK 0 j hj]
  · by_cases h7 : k.val < 7
    · rw [dite_eq_left h7, ite_eq_right h0, dite_eq_left h7]
      unfold PTOP.GuardModel.embed
      rw [weightClearedW_eval_real fallback x ht0 ht1 maxK ⟨k.val, h7⟩ j hj]
    · rw [dite_eq_right h7, ite_eq_left hk, ite_eq_right h0, dite_eq_right h7, ite_eq_left hk]
      rw [map_mul, MvPolynomial.eval_C, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs
      · rw [pubWClearedW_eval_real fallback x ht0 ht1 maxK ⟨4 * (j.val / 4) + t.val, by omega⟩ (by dsimp; omega),
            div_eq_mul_inv, mul_left_comm (4 : WideE)⁻¹, mul_comm (4 : WideE)⁻¹, mul_assoc]
      · rw [map_zero, mul_zero, mul_zero]

private theorem tailColClearedW_eval_real_all (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (maxK : ℕ) (j : Fin 1024) (hj : 4 * (j.val / 16) + 3 ≤ maxK) (k : Fin 21) :
    MvPolynomial.eval (chalVec15Of x) (tailColClearedW maxK j.val k) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2) *
      tailColumnFixed (issuedOf fallback x) j k := by
  by_cases hk : k.val < 14
  · exact tailColClearedW_eval_real_lt14 fallback x ht0 ht1 maxK j (by omega) k hk
  · unfold tailColClearedW tailColumnFixed
    dsimp only
    have h0 : k.val ≠ 0 := by omega
    have h7 : ¬ k.val < 7 := by omega
    rw [dite_eq_right h7, ite_eq_right hk, ite_eq_right h0, dite_eq_right h7, ite_eq_right hk]
    rw [map_mul, MvPolynomial.eval_C, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [map_mul, map_pow,
          foldWClearedW_eval_real fallback x ht0 ht1 maxK ⟨4 * (j.val / 16) + t.val, by omega⟩ (by dsimp; omega)]
      have ha0 : MvPolynomial.eval (chalVec15Of x) a0VarW = (issuedOf fallback x).alpha0 := by
        rw [issuedOf_alpha0]; simp [a0VarW, chalVec15Of]
      rw [ha0, div_eq_mul_inv, mul_assoc ((1 + qm31ToW x.t0 * qm31ToW x.t0) ^ (2 * maxK + 2) *
          (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ (2 * maxK + 2)),
          mul_left_comm (4 : WideE)⁻¹, mul_comm (4 : WideE)⁻¹]
    · rw [map_zero, mul_zero, mul_zero]

private theorem issuedOf_alpha1 (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).alpha1 = x.alpha1 := rfl

private theorem famTailClearedW_fam0_eval_real (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (channel : Fin 3) (d : ℕ) (hd : d ≤ 64) (k : Fin 21) (hk : k.val < 14) :
    MvPolynomial.eval (chalVec15Of x) (famTailClearedW 64 0 channel d k) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ 130 *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ 130 *
      familyTailFixed (issuedOf fallback x) 0 channel d k := by
  unfold famTailClearedW familyTailFixed
  dsimp only
  simp only [↓reduceIte, map_sub, map_mul, map_pow]
  have ha0 : MvPolynomial.eval (chalVec15Of x) a0VarW = (issuedOf fallback x).alpha0 := by
    rw [issuedOf_alpha0]; simp [a0VarW, chalVec15Of]
  rw [ha0,
      tailColClearedW_eval_real_lt14 fallback x ht0 ht1 64 ⟨(4 * d + (channel.val + 1)) % 1024, by omega⟩
        (by dsimp; omega) k hk,
      tailColClearedW_eval_real_lt14 fallback x ht0 ht1 64 ⟨(4 * d) % 1024, by omega⟩
        (by dsimp; omega) k hk,
      mul_left_comm ((issuedOf fallback x).alpha0 ^ (channel.val + 1)), ← mul_sub]

private theorem famTailClearedW_fam1_eval_real (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (channel : Fin 3) (d : ℕ) (hd : d ≤ 23) (k : Fin 21) :
    MvPolynomial.eval (chalVec15Of x) (famTailClearedW 95 1 channel d k) =
      (1 + qm31ToW x.t0 * qm31ToW x.t0) ^ 192 *
      (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ 192 *
      familyTailFixed (issuedOf fallback x) 1 channel d k := by
  unfold famTailClearedW familyTailFixed
  dsimp only
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, map_sub, map_mul, map_pow]
  have ha1 : MvPolynomial.eval (chalVec15Of x) a1VarW = (issuedOf fallback x).alpha1 := by
    rw [issuedOf_alpha1]; simp [a1VarW, chalVec15Of]
  rw [ha1,
      tailColClearedW_eval_real_all fallback x ht0 ht1 95 ⟨(16 * d + 4 * (channel.val + 1)) % 1024, by omega⟩
        (by dsimp; omega) k,
      tailColClearedW_eval_real_all fallback x ht0 ht1 95 ⟨(16 * d) % 1024, by omega⟩
        (by dsimp; omega) k,
      mul_left_comm ((issuedOf fallback x).alpha1 ^ (channel.val + 1)), ← mul_sub]

def u0VecOf (q : Fin 22 ↪ Fin (4 * 65536)) : Fin 22 → WideE :=
  fun i => m31ToW (nativeLineNode (q i).val)

def u1NodeOfCoset (c : Fin 65536) : WideE :=
  m31ToW (let u := nativeLineNode (4 * c.val); 2 * (2 * u * u - 1) * (2 * u * u - 1) - 1)

def u1VecOf (q : Fin 22 ↪ Fin (4 * 65536)) : Fin 22 → WideE :=
  fun i => u1NodeOfCoset (coset4Tuple q i)

private theorem u0VecOf_injective (q : Fin 22 ↪ Fin (4 * 65536)) : Function.Injective (u0VecOf q) := by
  intro i j hij
  have h1 : nativeLineNode (q i).val = nativeLineNode (q j).val := (RingHom.injective m31ToW) hij
  have h2 : (⟨(q i).val, (q i).isLt⟩ : Fin 262144) = ⟨(q j).val, (q j).isLt⟩ :=
    nativeLineNode_injective_fin262144 h1
  exact q.injective (Fin.ext (congrArg Fin.val h2))

private theorem u1VecOf_injective (q : Fin 22 ↪ Fin (4 * 65536)) (hno : ¬ HasCoset4CollisionN q) :
    Function.Injective (u1VecOf q) := by
  intro i j hij
  have h1 : (let u := nativeLineNode (4 * (coset4Tuple q i).val); 2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) =
      (let u := nativeLineNode (4 * (coset4Tuple q j).val); 2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) :=
    (RingHom.injective m31ToW) hij
  have hcos : coset4Tuple q i = coset4Tuple q j := cheb2_nativeLineNode_injective_fin65536 h1
  by_contra hne
  exact hno ⟨i, j, hne, congrArg Fin.val hcos⟩

private theorem limb_m31ToW_re_zero (a : M31) :
    PTOP.GuardModel.limb (algebraMap M31 WideE a).re 0 = a := rfl

private theorem interp0_wideE (fallback : QM31 × QM31) (x : AttemptChallenge) (d : ℕ) (q : Fin 22) :
    m31ToW (PTOP.GuardModel.interpolation (issuedOf fallback x) 0 d q) =
      PTOP.ProtocolRecords.lineBasis d (u0VecOf x.queries q) := by
  unfold PTOP.GuardModel.interpolation
  simp only [↓reduceIte, issuedOf_queries, issuedOf_node, limb_m31ToW_re_zero]
  exact lineBasis_map m31ToW d (nativeLineNode (x.queries q).val)

private theorem interp1_wideE (fallback : QM31 × QM31) (x : AttemptChallenge) (d : ℕ) (q : Fin 22) :
    m31ToW (PTOP.GuardModel.interpolation (issuedOf fallback x) 1 d q) =
      PTOP.ProtocolRecords.lineBasis d (u1VecOf x.queries q) := by
  unfold PTOP.GuardModel.interpolation
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, issuedOf_queries, issuedOf_node, limb_m31ToW_re_zero]
  rw [lineBasis_four_mul d (nativeLineNode (4 * ((x.queries q).val / 4)))]
  exact lineBasis_map m31ToW d _

theorem v0Entry0Poly_eval_real (fallback : QM31 × QM31) (x : AttemptChallenge) :
    MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x)) v0Entry0Poly =
      reducedTailFixed (issuedOf fallback x) 0 0 22 0 := by
  have hcoeff := interp_coeff_wideE_eq (issuedOf fallback x) 0 (u0VecOf x.queries)
    (u0VecOf_injective x.queries) (interp0_wideE fallback x) 22
  have hfam0_r0 : ∀ d : ℕ, MvPolynomial.eval (chalVec15Of x) (fam0Row0Poly d) =
      familyTailFixed (issuedOf fallback x) 0 0 d 0 := by
    intro d
    unfold fam0Row0Poly familyTailFixed tailColumnFixed weightAtFixed
    simp only [↓reduceIte, Fin.val_zero, map_sub, map_mul, MvPolynomial.eval_C, PTOP.GuardModel.embed]
    have ha0 : MvPolynomial.eval (chalVec15Of x) a0VarW = (issuedOf fallback x).alpha0 := by
      rw [issuedOf_alpha0]; simp [a0VarW, chalVec15Of]
    rw [ha0, pow_one]
    have hcell : ∀ idx : Fin 1024,
        (if isInactiveNat (tau idx.val) then (1 : WideE) else 0) =
          qm31ToW (if (issuedOf fallback x).order idx ∈
            PTOP.LinkModelPivot.allInactive (physicalRow 0) (issuedOf fallback x) then 1 else 0) := by
      intro idx
      rw [issuedOf_order_eq fallback x idx]
      set row : Fin 1024 := ⟨tau idx.val, tau_lt_1024 idx.val idx.isLt⟩
      have hiff : physicalRow row ∈ PTOP.LinkModelPivot.allInactive (physicalRow 0) (issuedOf fallback x) ↔
          isInactiveNat row.val = true := by
        have h1 : physicalRow row ∈ PTOP.LinkModelPivot.allInactive (physicalRow 0) (issuedOf fallback x) ↔
            PTOP.GuardModel.inactive (issuedOf fallback x) row := Iff.rfl
        rw [h1, issuedOf_inactive_iff, ← isInactiveNat_iff_mem_copyInactive]
      by_cases hia : isInactiveNat row.val = true
      · have hia' : isInactiveNat (tau idx.val) = true := hia
        rw [ite_eq_left hia', ite_eq_left (hiff.mpr hia), map_one]
      · have hia' : ¬ isInactiveNat (tau idx.val) = true := hia
        rw [ite_eq_right hia', ite_eq_right (fun h => hia (hiff.mp h)), map_zero]
    rw [hcell ⟨(4 * d + 1) % 1024, by omega⟩, hcell ⟨(4 * d) % 1024, by omega⟩]
  unfold v0Entry0Poly reducedTailFixed
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    MvPolynomial.eval_rename]
  have hcompL : Sum.elim (u0VecOf x.queries) (chalVec15Of x) ∘ Sum.inl = u0VecOf x.queries := rfl
  have hcompR : Sum.elim (u0VecOf x.queries) (chalVec15Of x) ∘ Sum.inr = chalVec15Of x := rfl
  rw [hcompL, hcompR, hfam0_r0 22]
  refine congrArg (familyTailFixed (issuedOf fallback x) 0 0 22 0 - ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hfam0_r0 i.val, ← congrFun hcoeff i]

noncomputable def a0RealMat (fallback : QM31 × QM31) (x : AttemptChallenge) : Matrix (Fin 12) (Fin 12) WideE :=
  Matrix.of fun i j => reducedTailFixed (issuedOf fallback x) 0 (col0ChFin j) (cols0D j.val) (row0Fin i)

noncomputable def a1RealMat (fallback : QM31 × QM31) (x : AttemptChallenge) : Matrix (Fin 6) (Fin 6) WideE :=
  Matrix.of fun i j => reducedTailFixed (issuedOf fallback x) 1 (col1ChFin j) (cols1D j.val) (row1Fin i)

theorem sub_eq_sub {α : Type*} [Sub α] {a b c d : α} (h1 : a = c) (h2 : b = d) : a - b = c - d := by
  rw [h1, h2]

theorem a0Poly_eval_det_real (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0) :
    MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x)) a0Poly.det =
      ((1 + qm31ToW x.t0 * qm31ToW x.t0) ^ 130 *
       (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ 130) ^ 12 *
      (a0RealMat fallback x).det := by
  have hmat : a0Poly.map (MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x))) =
      ((1 + qm31ToW x.t0 * qm31ToW x.t0) ^ 130 *
       (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ 130) • a0RealMat fallback x := by
    apply Matrix.ext; intro i j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [a0Poly, a0RealMat, Matrix.of_apply]
    have hcoeff := interp_coeff_wideE_eq (issuedOf fallback x) 0 (u0VecOf x.queries)
      (u0VecOf_injective x.queries) (interp0_wideE fallback x) (cols0D j.val)
    unfold redTailClearedPoly reducedTailFixed
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
      MvPolynomial.eval_rename]
    have hcompL : Sum.elim (u0VecOf x.queries) (chalVec15Of x) ∘ Sum.inl = u0VecOf x.queries := rfl
    have hcompR : Sum.elim (u0VecOf x.queries) (chalVec15Of x) ∘ Sum.inr = chalVec15Of x := rfl
    have hterm0 := famTailClearedW_fam0_eval_real fallback x ht0 ht1 (col0ChFin j) (cols0D j.val)
      (col0D_le64 j) (row0Fin i) (row0Fin_lt14 i)
    have hsum : ∑ idx : Fin 22,
        MvPolynomial.eval (u0VecOf x.queries) (remLineCoeff WideE 22 c22InvW (cols0D j.val) idx) *
          MvPolynomial.eval (chalVec15Of x) (famTailClearedW 64 0 (col0ChFin j) idx.val (row0Fin i)) =
        ((1 + qm31ToW x.t0 * qm31ToW x.t0) ^ 130 *
         (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ 130) *
        ∑ idx : Fin 22,
          m31ToW (((interpolationMatrix (issuedOf fallback x) 0)⁻¹.mulVec
            (PTOP.GuardModel.interpolation (issuedOf fallback x) 0 (cols0D j.val))) idx) *
            familyTailFixed (issuedOf fallback x) 0 (col0ChFin j) idx.val (row0Fin i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [famTailClearedW_fam0_eval_real fallback x ht0 ht1 (col0ChFin j) idx.val (by omega)
            (row0Fin i) (row0Fin_lt14 i), ← congrFun hcoeff idx, mul_left_comm]
    rw [hcompL, hcompR, hterm0, hsum, ← mul_sub]
  rw [RingHom.map_det (MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x))) a0Poly,
      show (MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x))).mapMatrix a0Poly =
        a0Poly.map (MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x))) from rfl,
      hmat, Matrix.det_smul, Fintype.card_fin]

theorem a1Poly_eval_det_real (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 * x.t0 ≠ 0) (ht1 : 1 + x.t1 * x.t1 ≠ 0)
    (hno : ¬ HasCoset4CollisionN x.queries) :
    MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x)) a1Poly.det =
      ((1 + qm31ToW x.t0 * qm31ToW x.t0) ^ 192 *
       (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ 192) ^ 6 *
      (a1RealMat fallback x).det := by
  have hmat : a1Poly.map (MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x))) =
      ((1 + qm31ToW x.t0 * qm31ToW x.t0) ^ 192 *
       (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ 192) • a1RealMat fallback x := by
    apply Matrix.ext; intro i j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [a1Poly, a1RealMat, Matrix.of_apply]
    have hcoeff := interp_coeff_wideE_eq (issuedOf fallback x) 1 (u1VecOf x.queries)
      (u1VecOf_injective x.queries hno) (interp1_wideE fallback x) (cols1D j.val)
    unfold redTailClearedPoly reducedTailFixed
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
      MvPolynomial.eval_rename]
    have hcompL : Sum.elim (u1VecOf x.queries) (chalVec15Of x) ∘ Sum.inl = u1VecOf x.queries := rfl
    have hcompR : Sum.elim (u1VecOf x.queries) (chalVec15Of x) ∘ Sum.inr = chalVec15Of x := rfl
    have hterm0 := famTailClearedW_fam1_eval_real fallback x ht0 ht1 (col1ChFin j) (cols1D j.val)
      (col1D_le23 j) (row1Fin i)
    have hsum : ∑ idx : Fin 22,
        MvPolynomial.eval (u1VecOf x.queries) (remLineCoeff WideE 22 c22InvW (cols1D j.val) idx) *
          MvPolynomial.eval (chalVec15Of x) (famTailClearedW 95 1 (col1ChFin j) idx.val (row1Fin i)) =
        ((1 + qm31ToW x.t0 * qm31ToW x.t0) ^ 192 *
         (1 + qm31ToW x.t1 * qm31ToW x.t1) ^ 192) *
        ∑ idx : Fin 22,
          m31ToW (((interpolationMatrix (issuedOf fallback x) 1)⁻¹.mulVec
            (PTOP.GuardModel.interpolation (issuedOf fallback x) 1 (cols1D j.val))) idx) *
            familyTailFixed (issuedOf fallback x) 1 (col1ChFin j) idx.val (row1Fin i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [famTailClearedW_fam1_eval_real fallback x ht0 ht1 (col1ChFin j) idx.val (by omega) (row1Fin i),
          ← congrFun hcoeff idx, mul_left_comm]
    rw [hcompL, hcompR, hterm0, hsum, ← mul_sub]
  rw [RingHom.map_det (MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x))) a1Poly,
      show (MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x))).mapMatrix a1Poly =
        a1Poly.map (MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x))) from rfl,
      hmat, Matrix.det_smul, Fintype.card_fin]

attribute [local irreducible] PTOP.EndLink.tailColumns

/-- Combine `v₀ 0 ≠ 0`, `det a0RealMat ≠ 0`, `det a1RealMat ≠ 0` into `G4eTailPass`. -/
theorem g4eTailPass_of_v0_a0_a1 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hv0 : reducedTailFixed (issuedOf fallback x) 0 0 22 0 ≠ 0)
    (ha0 : (a0RealMat fallback x).det ≠ 0)
    (ha1 : (a1RealMat fallback x).det ≠ 0) :
    G4eTailPass (matricesFixed (issuedOf fallback x)) := by
  let g := matricesFixed (issuedOf fallback x)
  have hst : ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] : List (Fin 2 × Fin 3)).foldl
      (tailColumnsStep g) (PTOP.EndLink.emptyState WideE 21) = tailPassState g.tails0 g.tails1 := by
    have hfn : tailColumnsStep g = fun b fc => PTOP.EndLink.tailColumns b (tailPassLists g.tails0 g.tails1 fc) := by
      funext b fc; unfold tailColumnsStep tailPassLists; rfl
    unfold tailPassState
    rw [hfn]
  have hv0' : g.tails0 0 0 0 ≠ 0 := by
    dsimp only [g, matricesFixed]
    simpa only [Fin.val_zero, Nat.add_zero] using hv0
  unfold G4eTailPass
  dsimp only
  rw [hst]
  refine tailPass_generic g.tails0 g.tails1 hv0'
    (fun j => g.tails0 (col0ChFin j) (col0DFin j))
    (fun j => g.tails1 (col1ChFin j) (col1DFin j))
    (fun j => ⟨col0ChFin j, col0DFin j, rfl⟩)
    (fun j => ⟨col1ChFin j, col1DFin j, rfl⟩)
    row0Fin row1Fin ?_ ?_ ?_
  · intro i j
    dsimp only [g, matricesFixed]
    exact reducedTailFixed_fam0_ge14_zero _ _ _ _ (row1Fin_ge14 i)
  · have heq : (Matrix.of fun i j : Fin 12 => g.tails0 (col0ChFin j) (col0DFin j) (row0Fin i)) =
        a0RealMat fallback x := by
      apply Matrix.ext; intro i j
      dsimp only [g, matricesFixed, a0RealMat, Matrix.of_apply]
      rw [col0D_eq j]
    rw [heq]; exact ha0
  · have heq : (Matrix.of fun i j : Fin 6 => g.tails1 (col1ChFin j) (col1DFin j) (row1Fin i)) =
        a1RealMat fallback x := by
      apply Matrix.ext; intro i j
      dsimp only [g, matricesFixed, a1RealMat, Matrix.of_apply]
      rw [col1D_eq j]
    rw [heq]; exact ha1

end RealEval

end AspisG35.Tail
