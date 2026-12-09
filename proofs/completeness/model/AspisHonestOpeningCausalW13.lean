import AspisHonestFrontCausalW13
import AspisHonestOpeningRustW12
import AspisHonestNonVacuityW12

/-! W13, part 2 (2 December 2026): causal opening rule, row-25 correspondence between
`HonestOpeningClaims.row25` and `ComposeW8.beforeZ0`, and simultaneous inhabitation of
`HonestRunW5.Holds`, `MatchW9.MatchW9`, `AspisOneTx.verifyMergedAll`, and
`AspisR33.arithmeticSR33` on the SAME parsed wire `p` for an arbitrary wallet-honest
payment `WalletW11.WalletHonest x w` and arbitrary oracle `H`, off the two counted events
(copy-helper pole at rows 0/1 and row-31 refusal).

Scope boundary:
- External Aeneas stdlib contracts (`ContractMap`, `ContractClone`, `ContractOpt`) remain
  explicit premises.
- Source public witness `(pubR, sp)` with `r0.Public.semantic pubR = .ok sp`, `PubCanon sp`,
  `SourceTransitionProvenance sp` (which requires `x.nextPairIndex < 2^20`, Finding F-W12-1),
  and `CanonicalFee` remains an explicit premise.
- `crates/aspis-r1-cost-probe` has no Aeneas extraction in this closure; the prover rules and
  word packing are Lean transcriptions of the pinned Rust at `ca8ecf2f3c4`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningCausalW13
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestMerkleWireW5 HonestFrontCausalW13
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8 AspisRefine.NonVacuityW12
open AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-! ### 1. S2 permutation equality and `RustSem` coefficient tuple -/

theorem rowS2Nat_eq_rowNat (j : Nat) : LibraW6.rowS2Nat j = AspisR1.rowNat j := by
  unfold LibraW6.rowS2Nat AspisR1.rowNat
  omega

theorem rowS2_eq_row (j : Fin 1024) : LibraW6.rowS2 j = AspisR1.row j :=
  Fin.ext (rowS2Nat_eq_rowNat j.val)

theorem piS2_eq_rowEquiv : LibraW6.piS2 = AspisR1.rowEquiv :=
  Equiv.ext rowS2_eq_row

def mBaseOf (T : R0P.Trace HonestSpend.M31) : Fin 26 → InitialMessage M31Exact :=
  fun l i => T ⟨l.val, by omega⟩ (LibraW6.rowS2 i)

def mC2Of (h1 g : Fin 1024 → QM31Exact) : Fin 2 → InitialMessage QM31Exact :=
  fun k i => if k.val = 0 then h1 (LibraW6.rowS2 i) else g (LibraW6.rowS2 i)

def m28Of (d : Fin 1024 → QM31Exact) : InitialMessage QM31Exact :=
  fun i => d (LibraW6.rowS2 i)

def coeffsOfRust (r : RustSem) : HonestOpeningClaims.Coeffs :=
  OpeningRustW12.mixedCoeffs (mBaseOf r.C) (mC2Of r.h1 r.g) (m28Of r.d)

theorem coeffsOfRust_val (r : RustSem) (l : Fin 29) (i : Fin 1024) :
    (coeffsOfRust r l i).val = IdentifyW6.lift (r.cols l (LibraW6.rowS2 i)) := by
  unfold coeffsOfRust OpeningRustW12.mixedCoeffs RustSem.cols
  by_cases hb : l.val < 26
  · have h26 : l.val ≠ 26 := by omega
    have h27 : l.val ≠ 27 := by omega
    have h28 : l.val ≠ 28 := by omega
    simp only [dif_pos hb, if_neg h26, if_neg h27, if_neg h28, ComposeW8.lowOf, mBaseOf]
    have hfl : (⟨l.val, by omega⟩ : Fin 29) = l := Fin.ext rfl
    rw [hfl]
    exact congrArg IdentifyW6.lift (IsScalarTower.algebraMap_apply M31Exact CM31Exact QM31Exact _).symm
  · by_cases h26 : l.val = 26
    · simp only [dif_neg hb, if_pos h26, ComposeW8.lowOf, mC2Of]
      rfl
    · by_cases h27 : l.val = 27
      · simp only [dif_neg hb, if_neg h26, if_pos h27, ComposeW8.lowOf, mC2Of]
        rfl
      · have h28 : l.val = 28 := by have := l.isLt; omega
        simp only [dif_neg hb, if_neg h26, if_neg h27, if_pos h28, ComposeW8.lowOf, m28Of]

/-! ### 2. `HonestOpeningClaims.row25` equals `ComposeW8.beforeZ0` -/

theorem points_eq_pts {K : Type} [Field K] (a : Fin 10 → K) (j : Fin 3) :
    AspisR1.SemanticTransport.points a j = PointClaimsW7.pts a j := by
  fin_cases j <;> rfl

theorem sum_tensorPoint_eq_dense {K : Type} [Field K] [DecidableEq K]
    (p : Fin 10 → K) (col : Fin 1024 → K) :
    ∑ i : Fin 1024, col (LibraW6.rowS2 i) * AspisR1.tensorPoint p i =
      PointClaimsW7.dense p col := by
  unfold PointClaimsW7.dense
  refine Fintype.sum_equiv AspisR1.rowEquiv _ _ (fun i => ?_)
  rw [← AspisR1.rowPoint_eq_tensorPoint, mul_comm, rowS2_eq_row i]
  rfl

theorem sum_libraWeight_eq_extraRust {K : Type} [Field K]
    (col : Fin 1024 → K) (a : Fin 10 → K) :
    ∑ i : Fin 1024, col (LibraW6.rowS2 i) * R0P.SemSource.libraWeight a i =
      LibraW6.extraRust (LibraW6.dcOf col) (a 8) (a 9) := by
  rw [LibraW6.extraRust_eq]
  let f : Fin 1024 → K := fun i => col (LibraW6.rowS2 i) * R0P.SemSource.libraWeight a i
  have hzero : ∀ i : Fin 1024, ¬ (i.val < 56) → f i = 0 := by
    intro i hi
    simp only [f, R0P.SemSource.libraWeight, if_neg (show ¬ i.val < 28 by omega),
      if_neg hi, mul_zero]
  have hsub : ∑ i : Fin 1024, f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 1024 => i.val < 56), f i := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => hzero i (by simpa using hi))
  rw [hsub]
  have hsplit : Finset.univ.filter (fun i : Fin 1024 => i.val < 56) =
      Finset.univ.filter (fun i : Fin 1024 => i.val < 28) ∪
      Finset.univ.filter (fun i : Fin 1024 => 28 ≤ i.val ∧ i.val < 56) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin 1024 => i.val < 28))
      (Finset.univ.filter (fun i : Fin 1024 => 28 ≤ i.val ∧ i.val < 56)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i1 _ i2 _ h; exact Fin.ext h
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, by simp [hk'], rfl⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [f, R0P.SemSource.libraWeight, if_pos hi, LibraW6.dcOf, dif_pos i.isLt]
  · refine Finset.sum_bij (fun i _ => i.val - 28) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i1 h1 i2 h2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Fin.ext (by omega)
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨28 + k, by omega⟩, by simp; omega, by dsimp; omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnot28 : ¬ i.val < 28 := by omega
      have hadd : 28 + (i.val - 28) = i.val := by omega
      simp only [f, R0P.SemSource.libraWeight, if_neg hnot28, if_pos hi.2, LibraW6.dcOf,
        hadd, dif_pos i.isLt]

private theorem semantic_rows_0 {E : Type} [Field E] [DecidableEq E]
    (inactive : Finset (Fin 1024)) (points : Fin 3 → Fin 10 → E)
    (extra : Fin 1024 → E) (circle : Fin 2 → Fin 1024 → E) :
    SemanticOpening.rows inactive points extra circle 0 =
      AspisR0.Opening.coeffWeight AspisR1.rowEquiv (AspisR0.Opening.indicator inactive) := rfl

private theorem sel_rows_0 {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E) :
    SelectedOpeningFunctionals.rows cs z 0 =
      AspisR0.Opening.coeffWeight AspisR1.rowEquiv (AspisR0.Opening.indicator R0P.copyInactiveRows) :=
  semantic_rows_0 R0P.copyInactiveRows
    (AspisR1.SemanticTransport.points (SelectedOpeningFunctionals.alpha cs))
    (R0P.SemSource.libraWeight (SelectedOpeningFunctionals.alpha cs))
    (SelectedOpeningFunctionals.circle z)

private theorem sel_rows_0_eq {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (cs cs' : List E) (z z' : Fin 2 → AspisR0.ChordGeometry.Point E) :
    SelectedOpeningFunctionals.rows cs z 0 = SelectedOpeningFunctionals.rows cs' z' 0 :=
  (sel_rows_0 cs z).trans (sel_rows_0 cs' z').symm

private theorem sel_rows_1 {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E) :
    SelectedOpeningFunctionals.rows cs z 1 =
      AspisR1.tensorPoint (AspisR1.SemanticTransport.points (SelectedOpeningFunctionals.alpha cs) 0) := rfl

private theorem sel_rows_2 {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E) :
    SelectedOpeningFunctionals.rows cs z 2 =
      AspisR1.tensorPoint (AspisR1.SemanticTransport.points (SelectedOpeningFunctionals.alpha cs) 1) := rfl

private theorem sel_rows_3 {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E) :
    SelectedOpeningFunctionals.rows cs z 3 =
      AspisR1.tensorPoint (AspisR1.SemanticTransport.points (SelectedOpeningFunctionals.alpha cs) 2) := rfl

private theorem sel_rows_4 {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E) :
    SelectedOpeningFunctionals.rows cs z 4 =
      R0P.SemSource.libraWeight (SelectedOpeningFunctionals.alpha cs) := rfl

private theorem sel_rows_5 {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E) :
    SelectedOpeningFunctionals.rows cs z 5 = SelectedOpeningFunctionals.circle z 0 := rfl

private theorem sel_rows_6 {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E) :
    SelectedOpeningFunctionals.rows cs z 6 = SelectedOpeningFunctionals.circle z 1 := rfl

private theorem rows_succ_val (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 : WideExact) (j : Fin 3) (i : Fin 1024) :
    (HonestOpeningRows.rows cs z0 z1 ⟨j.val + 1, by omega⟩ i).val =
      AspisR1.tensorPoint (PointClaimsW7.pts (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) j) i := by
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ =>
    exact congrFun ((sel_rows_1 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)).trans
      (congrArg AspisR1.tensorPoint (points_eq_pts (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) 0))) i
  | 1, _ =>
    exact congrFun ((sel_rows_2 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)).trans
      (congrArg AspisR1.tensorPoint (points_eq_pts (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) 1))) i
  | 2, _ =>
    exact congrFun ((sel_rows_3 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)).trans
      (congrArg AspisR1.tensorPoint (points_eq_pts (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) 2))) i

private theorem rows_4_val (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 : WideExact) (i : Fin 1024) :
    (HonestOpeningRows.rows cs z0 z1 4 i).val =
      R0P.SemSource.libraWeight (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) i :=
  congrFun (sel_rows_4 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)) i

private theorem value_val (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) :
    (HonestOpeningClaims.value m r j l).val =
      ∑ i : Fin 1024, (m l i).val * (r ⟨j.val + 1, by omega⟩ i).val := by
  unfold HonestOpeningClaims.value HonestOpeningClaims.lowDot
  dsimp only

private theorem row25_branch1_generic {K : Type} [Field K] [DecidableEq K]
    (φ : QM31Exact →+* K) (r : RustSem) (j : Fin 3) (l : Fin 29)
    (f : Fin 1024 → K)
    (hf : ∀ i : Fin 1024, f i = φ (r.cols l (LibraW6.rowS2 i)) *
      AspisR1.tensorPoint (PointClaimsW7.pts (fun k => φ (r.alpha k)) j) i) :
    ∑ i : Fin 1024, f i = φ (PointClaimsW7.claimsRust r r.alpha j l) := by
  simp_rw [hf]
  rw [sum_tensorPoint_eq_dense (col := fun x => φ (r.cols l x))]
  unfold PointClaimsW7.claimsRust
  rw [PointClaimsW7.mleRust_eq, PointClaimsW7.map_dense]
  have hpts : (fun k => φ (PointClaimsW7.pts r.alpha j k)) =
      PointClaimsW7.pts (fun k => φ (r.alpha k)) j :=
    funext (PointClaimsW7.map_pts φ r.alpha j)
  rw [hpts]

private theorem row25_branch2_generic {K : Type} [Field K] [DecidableEq K]
    (φ : QM31Exact →+* K) (r : RustSem) (l : Fin 29) :
    ∑ i : Fin 1024, φ (r.cols l (LibraW6.rowS2 i)) *
      R0P.SemSource.libraWeight (fun k => φ (r.alpha k)) i =
    φ (LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) := by
  rw [← sum_libraWeight_eq_extraRust (r.cols l) r.alpha, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul]
  refine congrArg (φ (r.cols l (LibraW6.rowS2 i)) * ·) ?_
  unfold R0P.SemSource.libraWeight
  split_ifs <;> simp only [map_pow, map_zero]

theorem row25_eq_beforeZ0 (r : RustSem) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 : WideExact)
    (halpha : ∀ k : Fin 10, SelectedOpeningFunctionals.alpha (cs.map Subtype.val) k =
      IdentifyW6.lift (r.alpha k)) :
    HonestOpeningClaims.row25 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) =
      ComposeW8.beforeZ0 (PointClaimsW7.claimsRust r r.alpha)
        (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) := by
  have halphaFun : SelectedOpeningFunctionals.alpha (cs.map Subtype.val) =
      fun k => IdentifyW6.lift (r.alpha k) := funext halpha
  funext k
  apply Subtype.ext
  unfold HonestOpeningClaims.row25 ComposeW8.beforeZ0
  by_cases hk : k.val < 87
  · rw [dif_pos hk]
    let j : Fin 3 := ⟨k.val / 29, by omega⟩
    let l : Fin 29 := ⟨k.val % 29, Nat.mod_lt _ (by omega)⟩
    have hj6 : (⟨k.val / 29, by have := k.isLt; change k.val < 116 at this; omega⟩ : Fin 6) =
        ⟨j.val, by omega⟩ := Fin.ext rfl
    have hl29 : (⟨k.val % 29, Nat.mod_lt _ (by omega)⟩ : Fin 29) = l := Fin.ext rfl
    rw [hj6, hl29, value_val]
    simp only [ComposeW8.lowOf]
    have hj3 : (⟨k.val / 29, by omega⟩ : Fin 3) = j := Fin.ext rfl
    rw [hj3]
    exact row25_branch1_generic IdentifyW6.lift r j l
      (fun i => (coeffsOfRust r l i).val * (HonestOpeningRows.rows cs z0 z1 ⟨j.val + 1, by omega⟩ i).val)
      (fun i => by rw [rows_succ_val, halphaFun, coeffsOfRust_val])
  · rw [dif_neg hk]
    have hklt : k.val < 116 := k.isLt
    have hdiv : k.val / 29 = 3 := by omega
    have hmod : k.val % 29 = k.val - 87 := by omega
    let l : Fin 29 := ⟨k.val - 87, by omega⟩
    have h1 : (⟨k.val / 29, by omega⟩ : Fin 6) = 3 := Fin.ext hdiv
    have h2 : (⟨k.val % 29, Nat.mod_lt _ (by omega)⟩ : Fin 29) = l := Fin.ext hmod
    rw [h1, h2, value_val]
    have h4 : (⟨(3 : Fin 6).val + 1, by omega⟩ : Fin 7) = 4 := rfl
    rw [h4]
    have hrow : ∀ i : Fin 1024,
        (coeffsOfRust r l i).val * (HonestOpeningRows.rows cs z0 z1 4 i).val =
        IdentifyW6.lift (r.cols l (LibraW6.rowS2 i)) *
          R0P.SemSource.libraWeight (fun k => IdentifyW6.lift (r.alpha k)) i := by
      intro i
      rw [rows_4_val, halphaFun, coeffsOfRust_val]
    simp_rw [hrow]
    simp only [ComposeW8.lowOf]
    have hl2 : (⟨k.val - 87, by omega⟩ : Fin 29) = l := Fin.ext rfl
    rw [hl2]
    exact row25_branch2_generic IdentifyW6.lift r l

/-! ### 3. Causality of `HonestOpeningRows.rows` and `HonestOpeningFolds.payloads` -/

theorem rows_eq_0 (cs cs' : List SemanticCoefficientCodec.LowWide)
    (z0 z0' z1 z1' : WideExact) :
    HonestOpeningRows.rows cs z0 z1 0 = HonestOpeningRows.rows cs' z0' z1' 0 := by
  funext i; apply Subtype.ext
  unfold HonestOpeningRows.rows
  dsimp only
  exact congrFun (sel_rows_0_eq (cs.map Subtype.val) (cs'.map Subtype.val)
    (HonestOpeningRows.circles z0 z1) (HonestOpeningRows.circles z0' z1')) i

theorem rows_eq_1 (cs cs' : List SemanticCoefficientCodec.LowWide)
    (z0 z0' z1 z1' : WideExact) (hcs : cs = cs') :
    HonestOpeningRows.rows cs z0 z1 1 = HonestOpeningRows.rows cs' z0' z1' 1 := by
  subst hcs; funext i; apply Subtype.ext
  have hl := congrFun (sel_rows_1 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)) i
  have hr := congrFun (sel_rows_1 (cs.map Subtype.val) (HonestOpeningRows.circles z0' z1')) i
  exact hl.trans hr.symm

theorem rows_eq_2 (cs cs' : List SemanticCoefficientCodec.LowWide)
    (z0 z0' z1 z1' : WideExact) (hcs : cs = cs') :
    HonestOpeningRows.rows cs z0 z1 2 = HonestOpeningRows.rows cs' z0' z1' 2 := by
  subst hcs; funext i; apply Subtype.ext
  have hl := congrFun (sel_rows_2 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)) i
  have hr := congrFun (sel_rows_2 (cs.map Subtype.val) (HonestOpeningRows.circles z0' z1')) i
  exact hl.trans hr.symm

theorem rows_eq_3 (cs cs' : List SemanticCoefficientCodec.LowWide)
    (z0 z0' z1 z1' : WideExact) (hcs : cs = cs') :
    HonestOpeningRows.rows cs z0 z1 3 = HonestOpeningRows.rows cs' z0' z1' 3 := by
  subst hcs; funext i; apply Subtype.ext
  have hl := congrFun (sel_rows_3 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)) i
  have hr := congrFun (sel_rows_3 (cs.map Subtype.val) (HonestOpeningRows.circles z0' z1')) i
  exact hl.trans hr.symm

theorem rows_eq_4 (cs cs' : List SemanticCoefficientCodec.LowWide)
    (z0 z0' z1 z1' : WideExact) (hcs : cs = cs') :
    HonestOpeningRows.rows cs z0 z1 4 = HonestOpeningRows.rows cs' z0' z1' 4 := by
  subst hcs; funext i; apply Subtype.ext
  have hl := congrFun (sel_rows_4 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)) i
  have hr := congrFun (sel_rows_4 (cs.map Subtype.val) (HonestOpeningRows.circles z0' z1')) i
  exact hl.trans hr.symm

theorem rows_eq_5 (cs cs' : List SemanticCoefficientCodec.LowWide)
    (z0 z0' z1 z1' : WideExact) (hz0 : z0 = z0') :
    HonestOpeningRows.rows cs z0 z1 5 = HonestOpeningRows.rows cs' z0' z1' 5 := by
  subst hz0
  funext i
  apply Subtype.ext
  have hl := congrFun (sel_rows_5 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)) i
  have hr := congrFun (sel_rows_5 (cs'.map Subtype.val) (HonestOpeningRows.circles z0 z1')) i
  refine hl.trans (Eq.trans ?_ hr.symm)
  unfold SelectedOpeningFunctionals.circle
  have h0 : HonestOpeningRows.circles z0 z1 0 = HonestOpeningRows.circles z0 z1' 0 := by
    simp only [HonestOpeningRows.circles]; rfl
  rw [h0]

theorem rows_eq_6 (cs cs' : List SemanticCoefficientCodec.LowWide)
    (z0 z0' z1 z1' : WideExact) (hz1 : z1 = z1') :
    HonestOpeningRows.rows cs z0 z1 6 = HonestOpeningRows.rows cs' z0' z1' 6 := by
  subst hz1
  funext i
  apply Subtype.ext
  have hl := congrFun (sel_rows_6 (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)) i
  have hr := congrFun (sel_rows_6 (cs'.map Subtype.val) (HonestOpeningRows.circles z0' z1)) i
  refine hl.trans (Eq.trans ?_ hr.symm)
  unfold SelectedOpeningFunctionals.circle
  have h1 : HonestOpeningRows.circles z0 z1 1 = HonestOpeningRows.circles z0' z1 1 := by
    simp only [HonestOpeningRows.circles]; rfl
  rw [h1]

theorem row25_congr_rows (m : Coeffs) (r r' : Rows)
    (h1 : r 1 = r' 1) (h2 : r 2 = r' 2) (h3 : r 3 = r' 3) (h4 : r 4 = r' 4) :
    HonestOpeningClaims.row25 m r = HonestOpeningClaims.row25 m r' := by
  funext k
  unfold HonestOpeningClaims.row25 HonestOpeningClaims.value
  have hlt : k.val < 116 := k.isLt
  change k.val < 116 at hlt
  by_cases h0 : k.val / 29 = 0
  · have hf : (⟨k.val / 29 + 1, by omega⟩ : Fin 7) = 1 := Fin.ext (by dsimp; omega)
    rw [hf, h1]
  · by_cases h1' : k.val / 29 = 1
    · have hf : (⟨k.val / 29 + 1, by omega⟩ : Fin 7) = 2 := Fin.ext (by dsimp; omega)
      rw [hf, h2]
    · by_cases h2' : k.val / 29 = 2
      · have hf : (⟨k.val / 29 + 1, by omega⟩ : Fin 7) = 3 := Fin.ext (by dsimp; omega)
        rw [hf, h3]
      · have hf : (⟨k.val / 29 + 1, by omega⟩ : Fin 7) = 4 := Fin.ext (by dsimp; omega)
        rw [hf, h4]

theorem row26_congr_rows (m : Coeffs) (r r' : Rows) (h : r 5 = r' 5) :
    HonestOpeningClaims.row26 m r = HonestOpeningClaims.row26 m r' := by
  funext l
  exact congrArg (fun v => HonestOpeningClaims.lowDot (m ⟨l.val, l.isLt⟩) v) h

theorem row27_congr_rows (m : Coeffs) (r r' : Rows) (h : r 6 = r' 6) :
    HonestOpeningClaims.row27 m r = HonestOpeningClaims.row27 m r' := by
  funext l
  exact congrArg (fun v => HonestOpeningClaims.lowDot (m ⟨l.val, l.isLt⟩) v) h

theorem row28_congr_rows (m : Coeffs) (r r' : Rows) (gamma : WideExact) (h : r 0 = r' 0) :
    HonestOpeningClaims.row28 m r gamma = HonestOpeningClaims.row28 m r' gamma := by
  unfold HonestOpeningClaims.row28 HonestOpeningClaims.F0 RawFunctionalWeights.rawBaseFunctional
    HonestOpeningClaims.raw
  rw [h]

private theorem withQ_self (r : RustSem) : PayloadW10.withQ r r.chQ = r := rfl

private theorem setRoot_claimAt14 (p : SemanticPrefixCodec.Full) (rt : State) :
    SemanticPayloadView.claimAt14 (HonestStoredRoots.setRoot p rt) =
      SemanticPayloadView.claimAt14 p := by
  simp only [HonestStoredRoots.setRoot, SemanticPayloadView.claimAt14,
    SemanticPayloadView.claimPayloadAt14, dif_neg (show (14 : Nat) ≠ 2 by omega)]

private theorem setRoot_coeffAt (p : SemanticPrefixCodec.Full) (rt : State) (j : Fin 10) :
    SemanticPayloadView.coeffAt (HonestStoredRoots.setRoot p rt) j =
      SemanticPayloadView.coeffAt p j := by
  funext k
  simp only [HonestStoredRoots.setRoot, SemanticPayloadView.coeffAt,
    dif_neg (show 15 + j.val ≠ 2 by omega)]

private theorem payloads_row25 (m : Coeffs) (r : Rows)
    (g27 g28 g29 g30 : WideExact) (rt : State) :
    (HonestOpeningFolds.payloads m r g27 g28 g29 g30 rt).row25 =
      HonestOpeningClaims.row25 m r := rfl

private theorem maskSum_eq_of_fields (r1 r2 : RustSem)
    (hC : r1.C = r2.C) (hh1 : r1.h1 = r2.h1) (hg : r1.g = r2.g)
    (hd : r1.d = r2.d) (hm : r1.maskFn = r2.maskFn) :
    r1.maskSum = r2.maskSum := by
  unfold RustSem.maskSum RustSem.rowMask RustSem.cols
  rw [hC, hh1, hg, hd, hm]

private theorem claimsRust_eq_of_cols (r1 r2 : RustSem)
    (hC : r1.C = r2.C) (hh1 : r1.h1 = r2.h1) (hg : r1.g = r2.g) (hd : r1.d = r2.d) :
    PointClaimsW7.claimsRust r1 = PointClaimsW7.claimsRust r2 := by
  funext α j l
  unfold PointClaimsW7.claimsRust RustSem.cols
  rw [hC, hh1, hg, hd]

private theorem setFoldedRoot_payloads_row30 (m : Coeffs) (r : Rows)
    (g27 g28 g29 g30 : WideExact) (rtOld rtNew : State) :
    (HonestStoredRoots.setFoldedRoot
      (HonestOpeningFolds.payloads m r g27 g28 g29 g30 rtOld) rtNew).row30 =
    second m r g27 g28 g29 rtNew := rfl

private theorem payloads_eq_of_fields {p q : SelectedOpeningData.Payloads}
    (h25 : p.row25 = q.row25) (h26 : p.row26 = q.row26) (h27 : p.row27 = q.row27)
    (h28 : p.row28 = q.row28) (h29 : p.row29 = q.row29) (h30 : p.row30 = q.row30)
    (h31 : p.row31 = q.row31) : p = q := by
  cases p; cases q
  dsimp only at h25 h26 h27 h28 h29 h30 h31
  rw [h25, h26, h27, h28, h29, h30, h31]

private theorem oOf_setFolded_payloads_eq
    (Pf : Nat → LiteralTranscript.Prefix)
    (mRule : LiteralTranscript.Prefix → Coeffs)
    (rRule : LiteralTranscript.Prefix → Rows)
    (rtOldRule rtNewRule : LiteralTranscript.Prefix → State)
    (mH : Coeffs) (rr : Rows) (g27 g28 g29 g30 : WideExact) (rt2 : State)
    (hm : ∀ n, 25 ≤ n → n ≤ 31 → mRule (Pf n) = mH)
    (hr25 : HonestOpeningClaims.row25 mH (rRule (Pf 25)) = HonestOpeningClaims.row25 mH rr)
    (hr26 : HonestOpeningClaims.row26 mH (rRule (Pf 26)) = HonestOpeningClaims.row26 mH rr)
    (hr27 : HonestOpeningClaims.row27 mH (rRule (Pf 27)) = HonestOpeningClaims.row27 mH rr)
    (hr28 : HonestOpeningClaims.row28 mH (rRule (Pf 28)) g27 = HonestOpeningClaims.row28 mH rr g27)
    (hr29 : rRule (Pf 29) = rr) (hr30 : rRule (Pf 30) = rr)
    (hg27 : ∀ n, 28 ≤ n → n ≤ 31 → readChal (Pf n) 27 = g27)
    (hg28 : ∀ n, 29 ≤ n → n ≤ 30 → readChal (Pf n) 28 = g28)
    (hg29 : ∀ n, 30 ≤ n → n ≤ 31 → readChal (Pf n) 29 = g29)
    (hg30 : readChal (Pf 31) 30 = g30)
    (hrt : rtNewRule (Pf 30) = rt2) :
    oOf Pf (fun P => HonestStoredRoots.setFoldedRoot
      (HonestOpeningFolds.payloads (mRule P) (rRule P)
        (readChal P 27) (readChal P 28) (readChal P 29) (readChal P 30) (rtOldRule P))
      (rtNewRule P)) =
    HonestOpeningFolds.payloads mH rr g27 g28 g29 g30 rt2 := by
  refine payloads_eq_of_fields ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show HonestOpeningClaims.row25 (mRule (Pf 25)) (rRule (Pf 25)) = _
    rw [hm 25 (by omega) (by omega), hr25]; rfl
  · show HonestOpeningClaims.row26 (mRule (Pf 26)) (rRule (Pf 26)) = _
    rw [hm 26 (by omega) (by omega), hr26]; rfl
  · show HonestOpeningClaims.row27 (mRule (Pf 27)) (rRule (Pf 27)) = _
    rw [hm 27 (by omega) (by omega), hr27]; rfl
  · show HonestOpeningClaims.row28 (mRule (Pf 28)) (rRule (Pf 28)) (readChal (Pf 28) 27) = _
    rw [hm 28 (by omega) (by omega), hg27 28 (by omega) (by omega), hr28]; rfl
  · show first (mRule (Pf 29)) (rRule (Pf 29)) (readChal (Pf 29) 27) (readChal (Pf 29) 28) = _
    rw [hm 29 (by omega) (by omega), hr29, hg27 29 (by omega) (by omega), hg28 29 (by omega) (by omega)]; rfl
  · change (HonestStoredRoots.setFoldedRoot (HonestOpeningFolds.payloads (mRule (Pf 30)) (rRule (Pf 30))
      (readChal (Pf 30) 27) (readChal (Pf 30) 28) (readChal (Pf 30) 29) (readChal (Pf 30) 30)
      (rtOldRule (Pf 30))) (rtNewRule (Pf 30))).row30 = _
    rw [hm 30 (by omega) (by omega), hr30, hg27 30 (by omega) (by omega),
      hg28 30 (by omega) (by omega), hg29 30 (by omega) (by omega), hrt]
    exact setFoldedRoot_payloads_row30 mH rr g27 g28 g29 (readChal (Pf 30) 30) _ rt2
  · show final (mRule (Pf 31)) (readChal (Pf 31) 27) (readChal (Pf 31) 29) (readChal (Pf 31) 30) = _
    rw [hm 31 (by omega) (by omega), hg27 31 (by omega) (by omega), hg29 31 (by omega) (by omega), hg30]; rfl

/-! ### 4. Causal wallet-honest prover rules -/

section CausalWallet
variable
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w) (H : Bytes → State)
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (hpub : SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic sp) =
      AspisRefine.WideW1X.pubE x)
    (pc : TerminalW7.PubCanon sp)
    (hprov : TransitionW11.SourceTransitionProvenance sp)
    (hfeeCanon : Semantic.CanonicalFee sp.fee_amount sp.fee_payout_token_account)
    (s : Nat → Nat → State)

def h1OfPrefix (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P : LiteralTranscript.Prefix) : Fin 1024 → QM31Exact :=
  ((HelperColumnW8.helperRust (PayloadW10.prefixQ P 0) (PayloadW10.prefixQ P 1) reg).bind
    (HelperColumnW8.applyPad (fun b => ActiveW10.activeRows sorted b = true) padQ)).getD (fun _ => 0)

def rustSemOfPrefix (T : R0P.Trace HonestSpend.M31)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact)
    (checks : TerminalW10.PublicChecks sp) (P : LiteralTranscript.Prefix) : RustSem :=
  let h1 := h1OfPrefix reg sorted padQ P
  let pre : Fin 14 → QM31Exact := fun i => PayloadW10.prefixQ P ⟨i.val, by omega⟩
  let base0 : RustSem :=
    { C := T, h1 := h1, g := fun _ => 0, d := fun _ => 0,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  { C := T, h1 := h1, g := fun _ => 0, d := fun _ => 0,
    pad := fun b => IdentifyW6.lift (padQ b), chQ := PayloadW10.prefixQ P,
    maskFn := honestMaskFn,
    claimsFn := PointClaimsW7.claimsRust base0,
    termFn := honestTermFn pubR sp hsem pc checks pre }

def c2RuleOf (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P : LiteralTranscript.Prefix) : LiteralTranscript.C2Word :=
  rustC2Word (mC2Of (h1OfPrefix reg sorted padQ P) (fun _ => 0))

def coeffsRuleOf (T : R0P.Trace HonestSpend.M31)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P : LiteralTranscript.Prefix) : Coeffs :=
  OpeningRustW12.mixedCoeffs (mBaseOf T) (mC2Of (h1OfPrefix reg sorted padQ P) (fun _ => 0))
    (m28Of (fun _ => 0))

def rowsRuleOf (P : LiteralTranscript.Prefix) : Rows :=
  HonestOpeningRows.rows (List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ P i)))
    (readChal P 25) (readChal P 26)

def vRuleOf (T : R0P.Trace HonestSpend.M31)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P : LiteralTranscript.Prefix) : LiteralTranscript.VWord :=
  HonestOpeningFolds.V (coeffsRuleOf T reg sorted padQ P) (readChal P 27) (readChal P 29)

def openRuleOf (T : R0P.Trace HonestSpend.M31)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P : LiteralTranscript.Prefix) : SelectedOpeningData.Payloads :=
  HonestOpeningFolds.payloads (coeffsRuleOf T reg sorted padQ P) (rowsRuleOf P)
    (readChal P 27) (readChal P 28) (readChal P 29) (readChal P 30)
    (root2Of H (HonestFoldedPadded.foldedPadded (vRuleOf T reg sorted padQ P)) s)

def semRuleRawOf (T : R0P.Trace HonestSpend.M31)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (checks : TerminalW10.PublicChecks sp)
    (P : LiteralTranscript.Prefix) : SemanticPrefixCodec.Full :=
  PayloadW10.payloads (rustSemOfPrefix pubR sp hsem pc T reg sorted padQ checks P)
    (root1Of H (HonestWordPacking.c2 (c2RuleOf reg sorted padQ P)) s)

private theorem rustSem_ext_withQ (r1 r2 : RustSem) (q : Fin 25 → QM31Exact)
    (hC : r1.C = r2.C) (hh1 : r1.h1 = r2.h1) (hg : r1.g = r2.g) (hd : r1.d = r2.d)
    (hpad : r1.pad = r2.pad) (hq : r1.chQ = q) (hm : r1.maskFn = r2.maskFn)
    (hc : r1.claimsFn = r2.claimsFn) (ht : r1.termFn = r2.termFn) :
    r1 = PayloadW10.withQ r2 q := by
  cases r1; cases r2
  dsimp only [PayloadW10.withQ] at *
  subst hC; subst hh1; subst hg; subst hd; subst hpad; subst hq; subst hm; subst hc; subst ht
  rfl

/-- Zero-randomness instance of simultaneous inhabitation of `Holds`, `MatchW9`,
`verifyMergedAll`, and `arithmeticSR33` on the SAME parsed wire `p`, for an arbitrary
wallet-honest payment `WalletW11.WalletHonest x w` and an arbitrary oracle `H`, off the two
counted events (copy-helper pole at rows 0/1 and row-31 refusal).

RESTRICTION (recorded in W14): this theorem exhibits only the zero-randomness prover run
(`C := T` unmasked, `g := 0`, `d := 0`, `padQ := HonestHelperW2.samplePad (fun _ => 0)`),
and authenticates Merkle trees under `AspisRR.RoundKS14.oldNode` (`AspisOneTx.verifyMergedAll`)
rather than `AspisRR.RoundKS23.node`. See `AspisRefine.HonestOpeningCausalW14` for the
general theorem over arbitrary masks, `g`, `d`, `ProverPad` padding, Merkle salts, and
`AspisRR.RoundKS23.node`. -/
theorem complete_w13_wallet
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    let T := honestTrace x w hw
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let padQ := HonestHelperW2.samplePad (K := QM31Exact) (fun _ => 0)
    let checks := PublicW12.publicChecks_of_wallet_w12 sp x w hw hpub pc hprov hfeeCanon
    let c1w := rustC1Word (mBaseOf T) (m28Of (fun _ => 0))
    let r0 := root0Of H (HonestWordPacking.c1 c1w) s
    let c2Rule := c2RuleOf reg sorted padQ
    let vRule := vRuleOf T reg sorted padQ
    let semRule := fun P => HonestStoredRoots.setRoot
      (semRuleRawOf H pubR sp hsem pc s T reg sorted padQ checks P)
      (root1Of H (HonestWordPacking.c2 (c2Rule P)) s)
    let openRule := fun P => HonestStoredRoots.setFoldedRoot
      (openRuleOf H s T reg sorted padQ P)
      (root2Of H (HonestFoldedPadded.foldedPadded (vRule P)) s)
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    ∃ pub : LiteralTranscript.Public,
      pub.tag = 2 ∧ SemanticPublicWire.parsePublic pub.pubBytes = some x ∧
      let lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
      let chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
      HonestCopyHelper.OffPole lam chi
          (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
      ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
      ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
        (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)
        (c : Choices),
        Holds c x H p q tr data ∧
        MatchW9.MatchW9 data q q0 ∧
        AspisOneTx.parseSummed p.wire = some p ∧
        (eval H (AspisOneTx.verifyMergedAll p q)).2 = true ∧
        AspisR33.arithmeticSR33 p q tr = true := by
  dsimp only
  let T := honestTrace x w hw
  let reg := honestReg x T
  let sched := reg.map HelperColumnW8.RLink.row
  let sorted := ActiveW10.schedRows sched
  let padQ := HonestHelperW2.samplePad (K := QM31Exact) (fun _ => 0)
  let checks := PublicW12.publicChecks_of_wallet_w12 sp x w hw hpub pc hprov hfeeCanon
  let c1w := rustC1Word (mBaseOf T) (m28Of (fun _ => 0))
  let r0 := root0Of H (HonestWordPacking.c1 c1w) s
  let c2Rule := c2RuleOf reg sorted padQ
  let vRule := vRuleOf T reg sorted padQ
  let semRaw := semRuleRawOf H pubR sp hsem pc s T reg sorted padQ checks
  let semRule := fun P => HonestStoredRoots.setRoot (semRaw P)
    (root1Of H (HonestWordPacking.c2 (c2Rule P)) s)
  let openRaw := openRuleOf H s T reg sorted padQ
  let openRule := fun P => HonestStoredRoots.setFoldedRoot (openRaw P)
    (root2Of H (HonestFoldedPadded.foldedPadded (vRule P)) s)
  let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  obtain ⟨pub, htag, hpubW⟩ := HonestNonVacuousW5.exists_public x hw.1.1.1.1 hw.1.2
  refine ⟨pub, htag, hpubW, ?_⟩
  intro hpole0 hnotref
  let Pf := prefixOf [] H pub B
  -- Stage 1+2+3: causal authenticated packed run gives Holds + PackedW10.result + verifyMergedAll
  obtain ⟨n0, n1, n2, pairs, q, tr, data, c, hh, hc_pub, hc_base, hc_sem, hc_root, hc_c1, hc_c2,
    hc_o, hc_v, hparse, hall⟩ :=
    holds_authenticated_packed_causal D E x H pub htag hpubW semRaw c1w c2Rule openRaw vRule s hnotref
  set p := PackedW10.result q r0 (semOf Pf semRule) (oOf Pf openRule)
    c1w (c2Rule (Pf 2)) (vRule (Pf 30)) s n0 n1 n2 pairs
  -- Low-row agreement between c.st data q and B
  have hlow : ∀ i < 34, ∀ P, c.st data q i P = B i P := fun i hi P =>
    (HonestExistsW5.finalStep_low _ _ c.base i hi P).trans (congrFun (congrFun hc_base i) P)
  have hpf_eq : ∀ n ≤ 33, prefixOf (c.S H data q) H c.pub (c.st data q) n = Pf n := by
    intro n hn
    rw [hc_pub]
    exact HonestExistsW5.prefix_base (c.S H data q) [] H pub (c.st data q) B hlow n hn
  have hchal_eq : ∀ k < 33, chalAt (c.S H data q) H c.pub (c.st data q) k = chalAt [] H pub B k := by
    intro k hk
    rw [hc_pub]
    exact HonestExistsW5.chal_base (c.S H data q) [] H pub (c.st data q) B hlow k hk
  -- Realized semantic challenges
  let runQ : Fin 25 → QM31Exact :=
    chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows
  have hprefixQ_read : ∀ n ≤ 33, ∀ i : Fin 25, i.val < n →
      PayloadW10.prefixQ (Pf n) i = runQ i := by
    intro n hn i hi
    rw [← hpf_eq n hn]
    unfold PayloadW10.prefixQ
    rw [readChal_prefix (c.S H data q) H c.pub (c.st data q) n i.val hi,
      ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows i,
      PayloadW10.unlift_lift]
  have hreadChal_eq : ∀ n ≤ 33, ∀ k < n,
      readChal (Pf n) k = g (c.S H data q) H c.pub (c.st data q) k := by
    intro n hn k hk
    rw [← hpf_eq n hn]
    exact readChal_prefix (c.S H data q) H c.pub (c.st data q) n k hk
  -- OffPole at runQ 0, runQ 1
  have hrunQ0 : runQ 0 = PayloadW10.unlift (chalVal (chalAt [] H pub B 0)) := by
    have hc0 := ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows 0
    have h0 := congrArg chalVal (hchal_eq 0 (by omega))
    have hu := congrArg PayloadW10.unlift (hc0.symm.trans h0)
    rw [PayloadW10.unlift_lift] at hu
    exact hu
  have hrunQ1 : runQ 1 = PayloadW10.unlift (chalVal (chalAt [] H pub B 1)) := by
    have hc1 := ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows 1
    have h1 := congrArg chalVal (hchal_eq 1 (by omega))
    have hu := congrArg PayloadW10.unlift (hc1.symm.trans h1)
    rw [PayloadW10.unlift_lift] at hu
    exact hu
  have hpole_run : HonestCopyHelper.OffPole (runQ 0) (runQ 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) := by
    rw [hrunQ0, hrunQ1]; exact hpole0
  -- Helper column existence & agreement for all prefixes n ≥ 2
  have hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg := honestReg_reads x T
  have hact : ∀ b, (ActiveW10.activeRows sorted b = true) ↔ R0P.CopyActiveRow b :=
    ActiveW10.hact_rust IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg hreg sched rfl sorted (fun _ => Iff.rfl)
  have hp : HonestHelperW2.ProverPad padQ := HonestHelperW2.samplePad_prover _
  have hpoleW : HonestCopyHelper.OffPole (IdentifyW6.lift (runQ 0)) (IdentifyW6.lift (runQ 1))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    AspisRefine.WideW1X.offPole_wide (runQ 0) (runQ 1) T hpole_run
  obtain ⟨h1H, hh1H, -⟩ := HelperColumnW8.col26_generic IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (runQ 0) (runQ 1) reg (fun b => ActiveW10.activeRows sorted b = true) padQ hreg hpoleW hp hact
    (fun _ _ _ => rfl)
  have hh1_prefix : ∀ n, 2 ≤ n → n ≤ 33 → h1OfPrefix reg sorted padQ (Pf n) = h1H := by
    intro n hlo hhi
    unfold h1OfPrefix
    rw [hprefixQ_read n hhi 0 (by omega), hprefixQ_read n hhi 1 (by omega), hh1H]
    rfl
  -- Realized RustSem r
  let preRun : Fin 14 → QM31Exact := fun i => runQ ⟨i.val, by omega⟩
  let base0 : RustSem :=
    { C := T, h1 := h1H, g := fun _ => 0, d := fun _ => 0,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  let r : RustSem :=
    { C := T, h1 := h1H, g := fun _ => 0, d := fun _ => 0,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := runQ,
      maskFn := honestMaskFn,
      claimsFn := PointClaimsW7.claimsRust base0,
      termFn := honestTermFn pubR sp hsem pc checks preRun }
  -- Realized Coeffs mH, runRows, and root2H
  let mH : Coeffs := OpeningRustW12.mixedCoeffs (mBaseOf T) (mC2Of h1H (fun _ => 0)) (m28Of (fun _ => 0))
  have hmH_eq : mH = coeffsOfRust r := rfl
  have hcoeffs_prefix : ∀ n, 2 ≤ n → n ≤ 33 → coeffsRuleOf T reg sorted padQ (Pf n) = mH := by
    intro n hlo hhi
    unfold coeffsRuleOf
    rw [hh1_prefix n hlo hhi]
  let rr : Rows := OpeningW10.runRows (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows
  let g27 := g (c.S H data q) H c.pub (c.st data q) 27
  let g28 := g (c.S H data q) H c.pub (c.st data q) 28
  let g29 := g (c.S H data q) H c.pub (c.st data q) 29
  let g30 := g (c.S H data q) H c.pub (c.st data q) 30
  have hvC_eq : vRule (Pf 30) = HonestOpeningFolds.V mH g27 g29 := by
    unfold vRule vRuleOf
    rw [hcoeffs_prefix 30 (by omega) (by omega),
      hreadChal_eq 30 (by omega) 27 (by omega),
      hreadChal_eq 30 (by omega) 29 (by omega)]
  have hc2C_eq : c2Rule (Pf 2) = rustC2Word (mC2Of h1H (fun _ => 0)) := by
    unfold c2Rule c2RuleOf
    rw [hh1_prefix 2 (by omega) (by omega)]
  let rt2 : State := root2Of H (HonestFoldedPadded.foldedPadded (HonestOpeningFolds.V mH g27 g29)) s
  -- Prefix-to-runRows agreement for rows 25..31
  have hcs_eq : ∀ n, 25 ≤ n → n ≤ 33 →
      List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf n) i)) =
        OpeningW10.lowChallenges (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows := by
    intro n hlo hhi
    unfold OpeningW10.lowChallenges
    exact congrArg List.ofFn (funext fun i =>
      congrArg ComposeW8.lowOf (hprefixQ_read n hhi i (by have := i.isLt; omega)))
  -- Causal opening payloads equal HonestOpeningFolds.payloads mH rr g27 g28 g29 g30 rt2
  have ho_eq : oOf Pf openRule = HonestOpeningFolds.payloads mH rr g27 g28 g29 g30 rt2 := by
    refine oOf_setFolded_payloads_eq Pf (coeffsRuleOf T reg sorted padQ) rowsRuleOf
      (fun P => root2Of H (HonestFoldedPadded.foldedPadded (vRuleOf T reg sorted padQ P)) s)
      (fun P => root2Of H (HonestFoldedPadded.foldedPadded (vRule P)) s)
      mH rr g27 g28 g29 g30 rt2
      (fun n hlo hhi => hcoeffs_prefix n (by omega) (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_
      (fun n hlo hhi => hreadChal_eq n (by omega) 27 (by omega))
      (fun n hlo hhi => hreadChal_eq n (by omega) 28 (by omega))
      (fun n hlo hhi => hreadChal_eq n (by omega) 29 (by omega))
      (hreadChal_eq 31 (by omega) 30 (by omega))
      (congrArg (fun v => root2Of H (HonestFoldedPadded.foldedPadded v) s) hvC_eq)
    · have hcs25 := hcs_eq 25 (by omega) (by omega)
      exact row25_congr_rows mH (rowsRuleOf (Pf 25)) rr
        (rows_eq_1 _ _ _ _ _ _ hcs25) (rows_eq_2 _ _ _ _ _ _ hcs25)
        (rows_eq_3 _ _ _ _ _ _ hcs25) (rows_eq_4 _ _ _ _ _ _ hcs25)
    · exact row26_congr_rows mH (rowsRuleOf (Pf 26)) rr
        (rows_eq_5 _ _ _ _ _ _ (hreadChal_eq 26 (by omega) 25 (by omega)))
    · exact row27_congr_rows mH (rowsRuleOf (Pf 27)) rr
        (rows_eq_6 _ _ _ _ _ _ (hreadChal_eq 27 (by omega) 26 (by omega)))
    · exact row28_congr_rows mH (rowsRuleOf (Pf 28)) rr g27 (rows_eq_0 _ _ _ _ _ _)
    · unfold rowsRuleOf rr OpeningW10.runRows
      rw [hcs_eq 29 (by omega) (by omega),
        hreadChal_eq 29 (by omega) 25 (by omega),
        hreadChal_eq 29 (by omega) 26 (by omega)]
    · unfold rowsRuleOf rr OpeningW10.runRows
      rw [hcs_eq 30 (by omega) (by omega),
        hreadChal_eq 30 (by omega) 25 (by omega),
        hreadChal_eq 30 (by omega) 26 (by omega)]
  -- MatchW9 on the EXACT SAME p, q, data!
  have hmatch : MatchW9.MatchW9 data q (batch mH g27) := by
    have hm := OpeningW10.match_of_rows (c.S H data q) H c.pub (c.st data q)
      c.semRule c.root c.c1 c.c2 hh.sem_rows
      mH (oOf Pf openRule) rt2 q (semOf Pf semRule)
      c1w (rustC2Word (mC2Of h1H (fun _ => 0))) s n0 n1 n2 pairs
      ho_eq (OpeningRustW12.rustWords_eq_hw (mBaseOf T) (mC2Of h1H (fun _ => 0)) (m28Of (fun _ => 0)))
    have hp_match : PackedW10.result q c.root (semOf Pf semRule) (oOf Pf openRule)
        c1w (rustC2Word (mC2Of h1H (fun _ => 0))) (HonestOpeningFolds.V mH g27 g29) s n0 n1 n2 pairs = p := by
      simp only [p, hc_root, hc2C_eq, hvC_eq]
      rfl
    rw [hp_match] at hm
    have hdata_eq : data = dataOf (c.S H data q) H c.pub (c.st data q) (oOf Pf openRule) c.semRule p q := by
      rw [← hc_o]
      exact hh.data_eq
    rw [hdata_eq]
    exact hm
  -- Semantic payload equations h14, hcoef, h25 for ComposeW11.complete_w11_wallet
  have h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) =
      IdentifyW6.lift r.maskSum := by
    rw [PayloadW10.claim_semAt, hc_sem, hpf_eq 14 (by omega), setRoot_claimAt14]
    dsimp only [semRaw, semRuleRawOf]
    rw [PayloadW10.payload_claim]
    refine congrArg IdentifyW6.lift (maskSum_eq_of_fields
      (rustSemOfPrefix pubR sp hsem pc T reg sorted padQ checks (Pf 14))
      r rfl (hh1_prefix 14 (by omega) (by omega)) rfl rfl rfl)
  have hcoef : ∀ j k, (SemanticPayloadView.coeffAt
        (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val) := by
    intro j k
    rw [PayloadW10.coeff_semAt, hc_sem, hpf_eq (15 + j.val) (by have := j.isLt; omega),
      setRoot_coeffAt]
    dsimp only [semRaw, semRuleRawOf]
    rw [PayloadW10.payload_coeff]
    dsimp only [ComposeW8.lowOf]
    refine congrArg (fun p : Polynomial QM31Exact => IdentifyW6.lift (p.coeff k.val)) ?_
    have hh1j : h1OfPrefix reg sorted padQ (Pf (15 + j.val)) = h1H :=
      hh1_prefix (15 + j.val) (by omega) (by have := j.isLt; omega)
    have hprej : (fun i : Fin 14 => PayloadW10.prefixQ (Pf (15 + j.val)) ⟨i.val, by omega⟩) = preRun :=
      funext fun i => hprefixQ_read (15 + j.val) (by have := j.isLt; omega) ⟨i.val, by omega⟩
        (by change i.val < 15 + j.val; have := i.isLt; omega)
    have hsem_eq : rustSemOfPrefix pubR sp hsem pc T reg sorted padQ
        checks (Pf (15 + j.val)) = PayloadW10.withQ r (PayloadW10.prefixQ (Pf (15 + j.val))) := by
      unfold rustSemOfPrefix PayloadW10.withQ
      dsimp only
      rw [hh1j, hprej]
    rw [hsem_eq]
    exact (PayloadW10.round_causal r (PayloadW10.prefixQ (Pf (15 + j.val))) r.chQ j
      (hprefixQ_read (15 + j.val) (by have := j.isLt; omega) 14 (by omega))
      (fun i hi => hprefixQ_read (15 + j.val) (by have := j.isLt; omega) ⟨15 + i.val, by omega⟩
        (by change 15 + i.val < 15 + j.val; omega))).trans
      (congrArg (fun s => s.round j) (withQ_self r))
  have hclaims_eq : r.claimsFn = PointClaimsW7.claimsRust r :=
    claimsRust_eq_of_cols base0 r rfl rfl rfl rfl
  have h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) := by
    rw [hc_o, ho_eq, hclaims_eq, payloads_row25, hmH_eq]
    refine row25_eq_beforeZ0 r
      (OpeningW10.lowChallenges (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows)
      (g (c.S H data q) H c.pub (c.st data q) 25) (g (c.S H data q) H c.pub (c.st data q) 26) ?_
    intro k
    unfold SelectedOpeningFunctionals.alpha OpeningW10.lowChallenges
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dif_pos (show 15 + k.val < 25 by omega), Option.getD_some]
    rfl
  -- Remaining ComposeW11 premises
  have ht : TerminalW7.TermRun r x :=
    honestTermRun x w hw pubR sp hsem hpub pc hprov hfeeCanon r rfl
  have htrace : TraceOK r x w := by
    refine ⟨hw.1.1, HelperColumnW8.proverPad_map IdentifyW6.lift padQ hp, ?_⟩
    by_cases hv : x.variant = .withdrawal
    · left
      have hT : T = HonestCopyHelper.traceOf x w hw.1.1.1 hv := by
        show honestTrace x w hw = _
        unfold honestTrace
        split
        · rfl
        · rename_i h; rw [hv] at h; cases h
      refine ⟨hv, ?_, ?_⟩
      · intro c' b' _; exact congrFun (congrFun hT c') b'
      · rw [← hT]; exact hpole_run
    · right
      have hv' : x.variant = .privateTransfer := by
        cases hxv : x.variant
        · rfl
        · exact absurd hxv hv
      have hT : T = HonestCopyHelper.traceOfT x w hw.1.1 hv' := by
        show honestTrace x w hw = _
        unfold honestTrace
        split
        · rename_i h; rw [hv'] at h; cases h
        · rfl
      refine ⟨hv', ?_, ?_⟩
      · intro c' b' _; exact congrFun (congrFun hT c') b'
      · rw [← hT]; exact hpole_run
  have harith : AspisR33.arithmeticSR33 p q tr = true :=
    ComposeW11.complete_w11_wallet x w hw H p q tr data (batch mH g27) c hh r
      rfl h14 hcoef h25 T reg sched rfl sorted (fun _ => Iff.rfl)
      padQ hh1H rfl hp hreg (fun _ _ _ => rfl) hpole_run (honestMaskFn_def r rfl) hclaims_eq ht htrace hmatch
  exact ⟨p, q, tr, data, batch mH g27, c, hh, hmatch, hparse, hall, harith⟩

end CausalWallet

#print axioms rowS2Nat_eq_rowNat
#print axioms rowS2_eq_row
#print axioms piS2_eq_rowEquiv
#print axioms coeffsOfRust_val
#print axioms sum_tensorPoint_eq_dense
#print axioms sum_libraWeight_eq_extraRust
#print axioms row25_eq_beforeZ0
#print axioms complete_w13_wallet
end AspisRefine.HonestOpeningCausalW13
