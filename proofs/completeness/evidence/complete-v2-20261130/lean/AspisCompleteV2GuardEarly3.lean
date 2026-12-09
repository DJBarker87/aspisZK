import AspisCompleteV2GuardEarly2
import GuardSufficiencySearch

/-! COMPLETENESS row 15, guard refusals, part 5 (30 November 2026): early16 assembled.
Status: target not yet established.

`early16_fail_fraction`: for a family of guard records `recOf a` that differ only in the
challenge vector `a` (order, first, inactive rows fixed; shift = `nativeShiftCopy`, the named
identification with `PTOP.QpnNonvac.nativeShift`), any set T of challenge-limb vectors in S^40
on which lane 0 of early16 is rank deficient has at most a 16*110/|S| fraction, given ONE named
witness: 16 eligible lane-0 rows whose 16 x 16 early16 minor is nonzero at some challenge
`alpha0` (to come from the 16-column projection of `real_trace_rank0`, qpnonvac2). Lane 0 full
implies every lane (eligibility is monotone in the lane, `eligibleRows_zero_subset` in qpnonvac2),
so the early16 failure event is contained in the lane-0 event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2Guard
open MvPolynomial FieldInstance54
open PTOP.GuardModel
attribute [local instance] Classical.propDecidable

theorem succ_rep (a : Fin 10 → QM31) (i : Fin 10) :
    Rep (alphaLimbs a) (succS i) ((nativeShiftCopy 0 (List.ofFn a)).getD i.val 0) := by
  have hcarry : Rep (alphaLimbs a) (carryS i) (∏ t : Fin 10, if i < t then a t else 1) := by
    rw [← List.prod_ofFn]
    apply rep_prod _ _ (by simp)
    intro m h1 h2
    simp only [List.getElem_ofFn]
    split
    · exact rep_alpha a _
    · exact rep_const _ 1
  have hs := rep_sub (rep_add (rep_alpha a i) hcarry)
    (rep_add (rep_mul (rep_alpha a i) hcarry) (rep_mul (rep_alpha a i) hcarry))
  apply rep_congr hs
  unfold nativeShiftCopy
  rw [getD_ofFn10]
  simp only [ite_true, getD_ofFn10]
  ring

theorem absorb_rep (a : Fin 10 → QM31) (i : Fin 10) :
    Rep (alphaLimbs a) (absorbS i) ((nativeShiftCopy 1 (List.ofFn a)).getD i.val 0) := by
  unfold nativeShiftCopy
  rw [getD_ofFn10]
  simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false, getD_ofFn10]
  unfold absorbS
  split
  · exact rep_sub (rep_const _ 1) (rep_alpha a i)
  · exact rep_alpha a i

/-- The 0/1 extra coefficients of a row. -/
def dcOf (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (row : Fin 10 → Bool) : Fin 56 → QM31 := fun j => if ord (fst j) = row then 1 else 0

/-- Symbolic weight of kind `1 + m` at a row. -/
def kindS (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (m : Fin 4) (row : Fin 10 → Bool) : Fin 4 → PV :=
  if m.val = 0 then kind1S row
  else if m.val = 1 then kindPtS succS row
  else if m.val = 2 then kindPtS absorbS row
  else kind4S (dcOf ord fst row)

theorem kindS_deg (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (m : Fin 4) (row : Fin 10 → Bool) : Deg (kindS ord fst m row) 110 := by
  unfold kindS
  split
  · exact deg_mono (kind1_deg row) (by omega)
  · split
    · exact kindPt_deg succS 11 succ_deg row
    · split
      · exact deg_mono (kindPt_deg absorbS 1 absorb_deg row) (by omega)
      · exact deg_mono (kind4_deg _) (by omega)

/-- Symbolic early16 entry (column k < 16) of row r. -/
def entryS (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (r : Fin 1024) (k : Fin 16) : PV :=
  kindS ord fst ⟨k.val / 4, by omega⟩ (physicalRow r) ⟨k.val % 4, by omega⟩

theorem gm_limb (x : QM31) (i : Fin 4) : PTOP.GuardModel.limb x i = limb x i := by
  fin_cases i <;> rfl

section Family
variable {Ch : Type} (recOf : (Fin 10 → QM31) → Public Ch)
  (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
  (h_alpha : ∀ a, (recOf a).alpha = a) (h_shift : ∀ a, (recOf a).shift = nativeShiftCopy)
  (h_order : ∀ a, (recOf a).order = ord) (h_first : ∀ a, (recOf a).first = fst)
include h_alpha h_shift h_order h_first

theorem kindS_rep (a : Fin 10 → QM31) (m : Fin 4) (row : Fin 10 → Bool) :
    Rep (alphaLimbs a) (kindS ord fst m row) (weightAt (recOf a) ⟨1 + m.val, by omega⟩ row) := by
  rw [weightAt_def]
  have hx : (List.ofFn (recOf a).alpha) = List.ofFn a := by rw [h_alpha]
  fin_cases m
  · show Rep _ (kind1S row) (PTOP.LateRows.functionals _ _ _ _ _ _ _ 1 _)
    rw [functionals_kind1, mleL_apply]
    show Rep _ _ (PTOP.EarlyRows.mle (Pi.single row 1) (List.ofFn (recOf a).alpha))
    rw [h_alpha, mle_single]
    exact kind1_rep a row
  · show Rep _ (kindPtS succS row) (PTOP.LateRows.functionals _ _ _ _ _ _ _ 2 _)
    rw [functionals_kind2, mleL_apply]
    show Rep _ _ (PTOP.EarlyRows.mle (Pi.single row 1) ((recOf a).shift 0 (List.ofFn (recOf a).alpha)))
    rw [h_shift, h_alpha, mle_single_list]
    exact kindPt_rep _ succS _ (succ_rep a) row
  · show Rep _ (kindPtS absorbS row) (PTOP.LateRows.functionals _ _ _ _ _ _ _ 3 _)
    rw [functionals_kind3, mleL_apply]
    show Rep _ _ (PTOP.EarlyRows.mle (Pi.single row 1) ((recOf a).shift 1 (List.ofFn (recOf a).alpha)))
    rw [h_shift, h_alpha, mle_single_list]
    exact kindPt_rep _ absorbS _ (absorb_rep a) row
  · show Rep _ (kind4S (dcOf ord fst row)) (PTOP.LateRows.functionals _ _ _ _ _ _ _ 4 _)
    rw [functionals_kind4, extraL_apply]
    apply rep_congr (kind4_rep a (dcOf ord fst row))
    rw [hx]
    have h8 : (List.ofFn a).getD (10 - 2) 0 = a 8 := getD_ofFn10 a 8
    have h9 : (List.ofFn a).getD (10 - 1) 0 = a 9 := getD_ofFn10 a 9
    rw [h8, h9]
    apply Finset.sum_congr rfl
    intro i _
    have hd : ∀ j : Fin 56, PTOP.LateRows.extraCoefficients (recOf a).order (recOf a).first
        (Pi.single (M := fun _ => QM31) row 1) j = dcOf ord fst row j := by
      intro j
      rw [h_order, h_first]
      show Pi.single (M := fun _ => QM31) row 1 (ord (fst j)) = _
      simp [Pi.single_apply, dcOf]
    rw [hd, hd]

theorem raw_entry (a : Fin 10 → QM31) (r : Fin 1024) (k : Fin 16) :
    raw (recOf a) r (Fin.castLE (by omega) k) = eval (alphaLimbs a) (entryS ord fst r k) := by
  have hk : (Fin.castLE (by omega : 16 ≤ 112) k).val < 24 := by simp; omega
  unfold raw
  rw [dif_pos hk]
  have h := kindS_rep recOf ord fst h_alpha h_shift h_order h_first a ⟨k.val / 4, by omega⟩ (physicalRow r)
  have hi := congrFun h ⟨k.val % 4, by omega⟩
  simp only [evS] at hi
  unfold entryS
  rw [hi, gm_limb]
  rfl

end Family

/-- A nonzero 16 x 16 minor of row vectors from a list forces span rank 16. -/
theorem span_rank_of_det (vs : List (Fin 16 → M31)) (v : Fin 16 → Fin 16 → M31)
    (hv : ∀ i, v i ∈ vs) (hdet : (Matrix.of v).det ≠ 0) :
    16 ≤ Module.finrank M31 (Submodule.span M31 {x | x ∈ vs}) := by
  have hli : LinearIndependent M31 (fun i => (Matrix.of v) i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have h1 : Module.finrank M31 (Submodule.span M31 (Set.range (fun i => (Matrix.of v) i))) = 16 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle : Submodule.span M31 (Set.range (fun i => (Matrix.of v) i)) ≤ Submodule.span M31 {x | x ∈ vs} := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact hv i
  have := Submodule.finrank_mono hle
  omega

#print axioms succ_rep
#print axioms absorb_rep
#print axioms kindS_deg
#print axioms kindS_rep
#print axioms raw_entry
#print axioms span_rank_of_det

/-! ### Assembly -/

/-- Balanced symbolic entry (pivot row 1023), with the challenge-free inactive predicate. -/
def balS (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (inactB : Fin 1024 → Prop) (r : Fin 1024) (k : Fin 16) : PV :=
  if inactB r then entryS ord fst r k - entryS ord fst 1023 k else entryS ord fst r k

theorem entryS_deg (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (r : Fin 1024) (k : Fin 16) : (entryS ord fst r k).totalDegree ≤ 110 :=
  kindS_deg ord fst _ _ _

theorem balS_deg (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (inactB : Fin 1024 → Prop) (r : Fin 1024) (k : Fin 16) : (balS ord fst inactB r k).totalDegree ≤ 110 := by
  unfold balS
  split
  · exact (totalDegree_sub _ _).trans (max_le (entryS_deg _ _ _ _) (entryS_deg _ _ _ _))
  · exact entryS_deg _ _ _ _

theorem ofLimb_limb (x : QM31) : ofLimb (limb x) = x := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> rfl

/-- Variables renamed to `Fin (10*4)`. -/
abbrev vEquiv : _root_.Equiv V (Fin (10 * 4)) := finProdFinEquiv

def alphaOf (w : Fin (10 * 4) → M31) : Fin 10 → QM31 := fun i => ofLimb (fun l => w (vEquiv (i, l)))

theorem alphaLimbs_alphaOf (w : Fin (10 * 4) → M31) : alphaLimbs (alphaOf w) = w ∘ vEquiv := by
  funext v
  simp only [alphaLimbs, alphaOf, limb_ofLimb, Function.comp]

section Final
variable {Ch : Type} (recOf : (Fin 10 → QM31) → Public Ch)
  (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
  (h_alpha : ∀ a, (recOf a).alpha = a) (h_shift : ∀ a, (recOf a).shift = nativeShiftCopy)
  (h_order : ∀ a, (recOf a).order = ord) (h_first : ∀ a, (recOf a).first = fst)
  (inactB : Fin 1024 → Prop) (h_inact : ∀ a r, inactive (recOf a) r ↔ inactB r)
include h_alpha h_shift h_order h_first h_inact

theorem bal_entry (a : Fin 10 → QM31) (r : Fin 1024) (k : Fin 16) :
    balancedRaw (recOf a) 1023 r (Fin.castLE (by omega) k) = eval (alphaLimbs a) (balS ord fst inactB r k) := by
  unfold balancedRaw balS
  by_cases hb : inactB r
  · rw [if_pos ((h_inact a r).mpr hb), if_pos hb]
    simp only [Pi.sub_apply, map_sub]
    rw [raw_entry recOf ord fst h_alpha h_shift h_order h_first, raw_entry recOf ord fst h_alpha h_shift h_order h_first]
  · rw [if_neg (fun h => hb ((h_inact a r).mp h)), if_neg hb]
    exact raw_entry recOf ord fst h_alpha h_shift h_order h_first a r k

/-- EARLY16, lane 0, assembled: at most a 16*110/|S| fraction of challenge-limb vectors in S^40
make lane 0 rank deficient, given the named witness (16 eligible rows, nonzero minor at alpha0). -/
theorem early16_fail_fraction (rowsρ : Fin 16 → Fin 1024) (hρ : ∀ i, rowsρ i ∈ eligibleRows 0)
    (alpha0 : Fin 10 → QM31)
    (witness : (Matrix.of fun i (k : Fin 16) =>
      balancedRaw (recOf alpha0) 1023 (rowsρ i) (Fin.castLE (by omega) k)).det ≠ 0)
    (S : Finset M31) (T : Finset (Fin (10 * 4) → M31)) (hTS : T ⊆ Fintype.piFinset (fun _ => S))
    (hT : ∀ w ∈ T, (PTOP.EndLink.searchColumns ((eligibleRows 0).map
      (fun r (k : Fin 16) => balancedRaw (recOf (alphaOf w)) 1023 r (Fin.castLE (by omega) k)))).rank < 16) :
    (Finset.card T : NNRat) / (Finset.card S ^ (10 * 4) : NNRat) ≤
      (((16 : ℕ) : NNRat) * ((110 : ℕ) : NNRat)) / Finset.card S := by
  let Mat : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin (10 * 4)) M31) :=
    Matrix.of fun i k => rename vEquiv (balS ord fst inactB (rowsρ i) k)
  have hdeg : ∀ i k, (Mat i k).totalDegree ≤ 110 :=
    fun i k => (totalDegree_rename_le _ _).trans (balS_deg _ _ _ _ _)
  have hmap : ∀ w, Mat.map (eval w) = Matrix.of fun i (k : Fin 16) =>
      balancedRaw (recOf (alphaOf w)) 1023 (rowsρ i) (Fin.castLE (by omega) k) := by
    intro w
    ext i k
    show eval w (rename vEquiv (balS ord fst inactB (rowsρ i) k)) =
      balancedRaw (recOf (alphaOf w)) 1023 (rowsρ i) (Fin.castLE (by omega) k)
    rw [eval_rename, bal_entry recOf ord fst h_alpha h_shift h_order h_first inactB h_inact,
      alphaLimbs_alphaOf]
  have hw0 : alphaOf ((alphaLimbs alpha0) ∘ vEquiv.symm) = alpha0 := by
    funext i
    simp only [alphaOf, Function.comp, Equiv.symm_apply_apply, alphaLimbs]
    exact ofLimb_limb (alpha0 i)
  have hne : Mat.det ≠ 0 := by
    apply det_ne_zero_of_witness Mat ((alphaLimbs alpha0) ∘ vEquiv.symm)
    rw [hmap, hw0]
    exact witness
  refine minor_zero_set Mat 110 hdeg hne S T hTS ?_
  intro w hw
  by_contra hd
  rw [hmap] at hd
  have h16 := span_rank_of_det ((eligibleRows 0).map
      (fun r (k : Fin 16) => balancedRaw (recOf (alphaOf w)) 1023 r (Fin.castLE (by omega) k)))
    (fun i (k : Fin 16) => balancedRaw (recOf (alphaOf w)) 1023 (rowsρ i) (Fin.castLE (by omega) k))
    (fun i => List.mem_map_of_mem (hρ i)) hd
  have hr := hT w hw
  rw [PTOP.GuardSufficiencySearch.searchColumns_rank_eq] at hr
  omega

end Final

#print axioms bal_entry
#print axioms early16_fail_fraction
end AspisRefine.CompleteV2Guard
end
