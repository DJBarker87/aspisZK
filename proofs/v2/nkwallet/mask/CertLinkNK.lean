import nkwallet.mask.RankUpperNK
import Rank5.Priv.P12.Fast
import Rank5.Priv.P12.High

/-!
# Concrete Certificate-to-Matrix Link for `V2-PIN-8` / `NKSPLIT`

Links the four Lean-verified GF(`2^31 - 1`) right-inverse certificates in
`nkmodel/certs/{Mask,Trace,Helper,D}.lean` directly to the actual NK matrices at the
sample points (`artificial test`, `artificial dTest`, `Base.sample vector`):

- `maskMinorNK`: `Minor (maskW_NK (artificial test)) 91`
- `helperMinorNK`: `Minor (helperMatrixNK (artificial test)) 209`
- `directMinorNK`: `Minor (directMatrixNK (artificial dTest)) 319`
- `traceMinorNK`: `Minor (traceMatrixNK (Base.sample vector)) 119`

Uses the symbolic difference `dualAtNK j = dualAt j - (if j = 0 ∨ j = 752 then (1, 0) else 0)`
to reuse the precomputed `WeightsTable.cached` table in `O(1)` time without duplicating any
large numeral table, together with pre-resolved column indices and 2-row slices on dual-fold rows.
-/

noncomputable section
namespace V2.NKWallet.Mask.CertLink

open V2.Sound V2.Sound.RO
open V2.ZK5.Concrete V2.ZK5.Concrete.Dependence V2.ZK5.Concrete.Fibre
open V2.ZK5.Honest V2.ZK5.Honest.Trial V2.ZK5.Packed V2.ZK5.Packed.Eval
open V2Model.NK.Rank
open V2.NKWallet.Mask.RankUpper
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "ι" => algebraMap M F

/-! ## 1. Symbolic NK evaluator and `O(1)` cached dual table -/

def frontNK (i j : ℕ) : M :=
  if i = 0 then (if inactiveBoolNK j then 1 else 0) else front i j

def fullNK (i j : ℕ) : M :=
  if i = 0 then (if inactiveBoolNK j then 1 else 0) else full i j

theorem frontNK_eq {a : Points} (h : Fixed a) (i j : ℕ) (hz : i = 4 → W_NK a 4 j = 0) :
    W_NK a i j = ι (frontNK i j) := by
  by_cases hi : i = 0
  · subst hi; simp only [W_NK, frontNK, if_true, apply_ite ι, map_one, map_zero]
  · rw [W_NK_eq_W_of_ne_zero a i j hi]
    simp only [frontNK, if_neg hi]
    exact front_eq h i j (fun h4 => by rw [← W_NK_eq_W_of_ne_zero a 4 j (by decide)]; exact hz h4)

theorem fullNK_eq {a : Points} (h : Fixed a) (i j : ℕ) :
    W_NK a i j = ι (fullNK i j) := by
  by_cases hi : i = 0
  · subst hi; simp only [W_NK, fullNK, if_true, apply_ite ι, map_one, map_zero]
  · rw [W_NK_eq_W_of_ne_zero a i j hi]
    simp only [fullNK, if_neg hi]
    exact full_eq h i j

def dualAtNK (j : ℕ) : Pair := sum (fun k => real (43 ^ k * fullNK k j)) 8

def dualPairNK (A : Pair) (i : ℕ) : Pair :=
  quarter (sum (fun h => times (dualAtNK (4 * i + h)) (power A ((4 - h) % 4))) 4)

def foldNK (A B : Pair) (r j : ℕ) : Pair :=
  let i := j / 4
  let t := j % 4
  let s := i % 4
  if r < 64 then if j / 16 = r then times (power A t) (power B s) else 0
  else if r < 148 then
    if s = (r - 64) % 4 then times (power A t)
      (real (basisAt (101 + ((((r - 64) / 4) % 21 : ℕ) : M)) (4 * (j / 16)) 8))
    else 0
  else
    let d := (r - 148) / 2
    if r % 2 = 0 then
      if t ≤ d ∧ d < t + 4 then quarter (dualAtNK (4 * i + (t + 8 - d) % 4)) else 0
    else if s ≤ d ∧ d < s + 4 then quarter (times (power A t) (dualPairNK A (4 * (i / 4) + (s + 8 - d) % 4))) else 0

theorem dualAtNK_eq {a : Points} (h : Fixed a) (hk : a.kappa = 43) (j : ℕ) :
    dualWeight_NK a j = embed (dualAtNK j) := by
  simp only [dualWeight_NK, dualAtNK, embSum, embReal, map_sum, map_mul, map_pow, hk, map_ofNat,
    fullNK_eq h, ← IsScalarTower.algebraMap_apply M F G]

theorem dualPairNK_eq {a : Points} {A : Pair} (h : Fixed a) (hk : a.kappa = 43)
    (ha : a.alpha = embed A) (i : ℕ) :
    dual_NK a i = embed (dualPairNK A i) := by
  simp only [dual_NK, dualPairNK, embQuarter, embSum, embTimes, embPow, ha, dualAtNK_eq h hk]

theorem foldNK_eq {a : Points} {A B : Pair} (h : Fixed a) (hk : a.kappa = 43)
    (ha : a.alpha = embed A) (hb : a.beta = embed B) (r j : ℕ) :
    L_NK a r j = embed (foldNK A B r j) := by
  have ez : embed 0 = 0 := by simp [embed]
  simp only [L_NK, foldNK, apply_ite embed, ez, embQuarter, embTimes, embPow, embReal, ha, hb,
    dualAtNK_eq h hk, dualPairNK_eq h hk ha, h.2.2, fixedNodes, basis_eq,
    ← IsScalarTower.algebraMap_apply M F G]

theorem dFoldNK (r j : ℕ) :
    L_NK (artificial dTest) r j = embed (foldNK (23, 11) (31, 13) r j) := by
  apply foldNK_eq fixedD <;> norm_num [artificial, dTest, test, embed, Fin.ext_iff, map_ofNat]

theorem hFoldNK (r j : ℕ) :
    L_NK (artificial test) r j = embed (foldNK (23, 0) (31, 0) r j) := by
  apply foldNK_eq testFixed <;> norm_num [artificial, test, embed, map_ofNat]

private theorem inactive_sub_spec : ∀ j : Fin 1024,
    (if inactiveBoolNK j.val then (1 : M) else 0) =
      (if inactive j.val then (1 : M) else 0) - (if j.val = 0 ∨ j.val = 752 then (1 : M) else 0) := by
  decide

private theorem sum_snd_zero (f : ℕ → Pair) (hf : ∀ k, (f k).2 = 0) (n : ℕ) :
    (sum f n).2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg₂ (· + ·) ih (hf n)).trans (zero_add _)

theorem dualAtNK_eq_sub (j : ℕ) (hj : j < 1024) :
    dualAtNK j = if j = 0 ∨ j = 752 then real ((Eval.dualAt j).1 - 1) else Eval.dualAt j := by
  have hspec := inactive_sub_spec ⟨j, hj⟩
  have h0_old : Eval.full 0 j = if inactive j then 1 else 0 := by
    simp [Eval.full, front]
  have h0_new : fullNK 0 j = if inactiveBoolNK j then 1 else 0 := by
    simp [fullNK]
  have hrest : ∀ k, k ≠ 0 → fullNK k j = Eval.full k j := fun k hk => by simp [fullNK, hk]
  have hsnd_old : (Eval.dualAt j).2 = 0 := sum_snd_zero (fun k => real (43 ^ k * Eval.full k j)) (fun _ => rfl) 8
  have hsnd_new : (dualAtNK j).2 = 0 := sum_snd_zero (fun k => real (43 ^ k * fullNK k j)) (fun _ => rfl) 8
  have h1 : (dualAtNK j).1 = (Eval.dualAt j).1 - (if j = 0 ∨ j = 752 then 1 else 0) := by
    simp only [dualAtNK, Eval.dualAt, sum, Prod.fst_add, real, pow_zero, one_mul, h0_old, h0_new,
      hrest 1 (by decide), hrest 2 (by decide), hrest 3 (by decide), hrest 4 (by decide),
      hrest 5 (by decide), hrest 6 (by decide), hrest 7 (by decide), zero_add]
    rw [hspec]
    ring
  split_ifs with h
  · apply Prod.ext
    · simp only [real, h1, if_pos h]
    · exact hsnd_new
  · apply Prod.ext
    · simp only [h1, if_neg h, sub_zero]
    · exact hsnd_new.trans hsnd_old.symm

def cachedNK (j : ℕ) : Pair :=
  if j < 1024 then (if j = 0 ∨ j = 752 then real ((cached j).1 - 1) else cached j) else dualAtNK j

theorem cachedNK_eq (j : ℕ) : cachedNK j = dualAtNK j := by
  unfold cachedNK
  by_cases hj : j < 1024
  · rw [if_pos hj, cached_eq, dualAtNK_eq_sub j hj]
  · rw [if_neg hj]

def shortDualNK (A : Pair) (i : ℕ) : Pair :=
  quarter (sum (fun h => times (cachedNK (4 * i + h)) (power A ((4 - h) % 4))) 4)

def shortFoldNK (A B : Pair) (r j : ℕ) : Pair :=
  let i := j / 4
  let t := j % 4
  let s := i % 4
  if r < 64 then if j / 16 = r then times (power A t) (power B s) else 0
  else if r < 148 then
    if s = (r - 64) % 4 then times (power A t)
      (real (basisAt (101 + ((((r - 64) / 4) % 21 : ℕ) : M)) (4 * (j / 16)) 8))
    else 0
  else
    let d := (r - 148) / 2
    if r % 2 = 0 then
      if t ≤ d ∧ d < t + 4 then quarter (cachedNK (4 * i + (t + 8 - d) % 4)) else 0
    else if s ≤ d ∧ d < s + 4 then quarter (times (power A t) (shortDualNK A (4 * (i / 4) + (s + 8 - d) % 4))) else 0

theorem shortFoldNK_eq : shortFoldNK = foldNK := by
  funext A B r j
  simp only [shortFoldNK, shortDualNK, cachedNK_eq, foldNK, dualPairNK]

private theorem timesRealNK {v w : Pair} (hv : v.2 = 0) (hw : w.2 = 0) : (times v w).2 = 0 := by
  simp [times, hv, hw]

private theorem powRealNK {v : Pair} (hv : v.2 = 0) (k : ℕ) : (power v k).2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact timesRealNK ih hv

private theorem dualRealNK (j : ℕ) : (dualAtNK j).2 = 0 := sum_snd_zero _ (fun _ => rfl) 8

private theorem contractionRealNK (i : ℕ) : (dualPairNK (23, 0) i).2 = 0 :=
  timesRealNK (sum_snd_zero _ (fun _ => timesRealNK (dualRealNK _) (powRealNK rfl _)) _) rfl

theorem foldRealNK (r j : ℕ) : (foldNK (23, 0) (31, 0) r j).2 = 0 := by
  unfold foldNK
  dsimp only
  split
  · split
    · exact timesRealNK (powRealNK rfl _) (powRealNK rfl _)
    · exact rfl
  split
  · split
    · exact timesRealNK (powRealNK rfl _) rfl
    · exact rfl
  split
  · split
    · exact timesRealNK (dualRealNK _) rfl
    · exact rfl
  split
  · exact timesRealNK (timesRealNK (powRealNK rfl _) (contractionRealNK _)) rfl
  · exact rfl

/-! ## 2. Pre-resolved column tables (avoiding repeated `List.filter` in `decide +kernel`) -/

def maskColsNK : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127, 142, 143, 158, 159, 174, 175, 190, 191, 270, 320, 321, 324, 325, 328, 329, 332, 333, 336, 337]
def helperColsNK : List ℕ := [15, 16, 22, 30, 31, 39, 46, 47, 48, 54, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 176, 180, 184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228, 232, 236, 240, 244, 248, 252, 256, 257, 260, 264, 268, 272, 276, 280, 284, 288, 292, 296, 300, 304, 308, 312, 316, 320, 324, 328, 332, 336, 340, 344, 348, 352, 356, 360, 364, 368, 372, 376, 380, 384, 388, 392, 396, 400, 404, 416, 432, 448, 464, 480, 496, 512, 528, 544, 560, 576, 592, 608, 624, 640, 656, 672, 688, 718, 733, 750, 766, 776, 791, 814, 816, 832, 848, 864, 880, 896, 912, 928, 944, 960, 976, 992, 1008]
def directColsNK : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127, 142, 143, 158, 159, 174, 175, 190, 191, 206, 207, 222, 223, 238, 239, 254, 255, 270, 271, 286, 287, 302, 303, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 364, 365, 368, 369, 372, 373, 376, 377, 380, 381, 384, 385, 388, 389, 392, 393, 396, 397, 400, 401, 404, 405, 408, 409, 412, 413, 416, 417, 420, 421, 424, 425, 428, 429, 432, 433, 436, 437, 440, 441, 444, 445, 448, 449, 452, 453, 456, 457, 460, 461, 464, 465, 468, 469, 472, 473, 476, 477, 480, 481, 484, 485, 488, 489, 492, 493, 496, 497, 500, 501, 504, 505, 508, 509, 512, 513, 516, 517, 520, 521, 524, 525, 528, 529, 532, 533, 536, 537, 540, 541, 544, 545, 548, 549, 552, 553, 556, 557, 560, 561, 564, 565, 568, 569, 572, 573, 576, 577, 580, 581, 584, 585, 588, 589, 592, 593, 596, 597, 600, 601, 604, 605, 608, 609, 612, 613, 616, 617, 620, 621, 624, 625, 640, 641, 656, 657, 672, 673, 688, 689, 704, 705, 720, 721, 736, 737, 752, 753, 768, 769, 784, 785, 800, 801, 816, 817, 832, 833, 848, 849, 864, 865, 880, 881, 896, 897, 912, 913, 928, 929, 944, 945, 974, 975, 990, 991, 1006, 1007, 1022, 1023]

theorem maskColsNK_eq : ∀ j : Fin 91,
    maskColsNK.getD j.val 0 = (spareIndex (Fin.ofNat 744 (V2Model.NK.Certs.Mask.columns.getD j.val 0))).val := by
  decide +kernel

theorem helperColsNK_eq : ∀ j : Fin 209,
    helperColsNK.getD j.val 0 = column inactiveBoolNK (V2Model.NK.Certs.Helper.columns.getD j.val 0 % 809) := by
  decide +kernel

theorem directColsNK_eq : ∀ j : Fin 319,
    directColsNK.getD j.val 0 = column (fun k => !selected k) (V2Model.NK.Certs.D.columns.getD j.val 0 % 744) := by
  decide +kernel

/-! ## 3. Mask minor (`91 × 91`) -/

def maskCellNK (i j : ℕ) : M :=
  frontNK (V2Model.NK.Certs.Mask.rows.getD i 0 % 92) (maskColsNK.getD j 0)

theorem checkedMaskNK : check 91 V2Model.NK.Certs.Mask.lhs maskCellNK 0 91 = true := by
  decide +kernel

def maskRowNK (i : Fin 91) : Fin 92 := Fin.ofNat 92 (V2Model.NK.Certs.Mask.rows.getD i.val 0)
def maskColIdxNK (j : Fin 91) : Fin 744 := Fin.ofNat 744 (V2Model.NK.Certs.Mask.columns.getD j.val 0)

attribute [local irreducible] maskW_NK maskCellNK maskRowNK maskColIdxNK in
theorem maskEntriesNK (i j : Fin 91) :
    maskW_NK (artificial test) (maskRowNK i) (maskColIdxNK j) =
      ι (matrix 91 V2Model.NK.Certs.Mask.lhs i j) := by
  rw [← cells checkedMaskNK i j]
  unfold maskW_NK maskCellNK maskRowNK maskColIdxNK
  rw [maskColsNK_eq j]
  exact frontNK_eq testFixed _ _ (fun _ => zeroWeightNK _ _)

theorem maskMinorNK : Minor (maskW_NK (artificial test)) 91 := by
  refine ⟨maskRowNK, maskColIdxNK, ?_⟩
  have eq : (maskW_NK (artificial test)).submatrix maskRowNK maskColIdxNK =
      (algebraMap M F).mapMatrix (matrix 91 V2Model.NK.Certs.Mask.lhs) := Matrix.ext maskEntriesNK
  rw [eq, ← RingHom.map_det]
  exact (map_ne_zero _).mpr V2Model.NK.Certs.Mask.nonzero

/-! ## 4. Helper minor (`209 × 209`) -/

def fastH_NK (i j : ℕ) : Pair :=
  let r := V2Model.NK.Certs.Helper.rows.getD i 0 % 254
  let t := helperColsNK.getD j 0
  if r < 92 then real (fullNK r t) else shortFoldNK (23, 0) (31, 0) (r - 92) t

def hPairNK (i j : ℕ) : Pair :=
  let r := V2Model.NK.Certs.Helper.rows.getD i 0 % 254
  let t := helperColsNK.getD j 0
  if r < 92 then real (fullNK r t) else foldNK (23, 0) (31, 0) (r - 92) t

theorem fastH_NK_eq : fastH_NK = hPairNK := by
  unfold fastH_NK hPairNK; rw [shortFoldNK_eq]

theorem highZeroNK (i j : ℕ) : (fastH_NK i j).2 = 0 := by
  rw [fastH_NK_eq]; unfold hPairNK; dsimp only
  split
  · rfl
  · exact foldRealNK _ _

private theorem hNKAt0 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 32 = true := by decide +kernel
private theorem hNKTo32 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 32 = true := hNKAt0
private theorem hNKAt32 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 32 32 = true := by decide +kernel
private theorem hNKTo64 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 64 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 32 32 hNKTo32 hNKAt32
private theorem hNKAt64 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 64 32 = true := by decide +kernel
private theorem hNKTo96 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 96 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 64 32 hNKTo64 hNKAt64
private theorem hNKAt96 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 96 9 = true := by decide +kernel
private theorem hNKTo105 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 105 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 96 9 hNKTo96 hNKAt96
private theorem hNKAt105 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 105 2 = true := by decide +kernel
private theorem hNKTo107 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 107 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 105 2 hNKTo105 hNKAt105
private theorem hNKAt107 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 107 2 = true := by decide +kernel
private theorem hNKTo109 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 109 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 107 2 hNKTo107 hNKAt107
private theorem hNKAt109 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 109 2 = true := by decide +kernel
private theorem hNKTo111 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 111 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 109 2 hNKTo109 hNKAt109
private theorem hNKAt111 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 111 2 = true := by decide +kernel
private theorem hNKTo113 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 113 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 111 2 hNKTo111 hNKAt111
private theorem hNKAt113 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 113 32 = true := by decide +kernel
private theorem hNKTo145 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 145 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 113 32 hNKTo113 hNKAt113
private theorem hNKAt145 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 145 15 = true := by decide +kernel
private theorem hNKTo160 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 160 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 145 15 hNKTo145 hNKAt145
private theorem hNKAt160 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 160 2 = true := by decide +kernel
private theorem hNKTo162 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 162 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 160 2 hNKTo160 hNKAt160
private theorem hNKAt162 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 162 2 = true := by decide +kernel
private theorem hNKTo164 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 164 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 162 2 hNKTo162 hNKAt162
private theorem hNKAt164 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 164 2 = true := by decide +kernel
private theorem hNKTo166 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 166 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 164 2 hNKTo164 hNKAt164
private theorem hNKAt166 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 166 2 = true := by decide +kernel
private theorem hNKTo168 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 168 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 166 2 hNKTo166 hNKAt166
private theorem hNKAt168 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 168 2 = true := by decide +kernel
private theorem hNKTo170 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 170 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 168 2 hNKTo168 hNKAt168
private theorem hNKAt170 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 170 2 = true := by decide +kernel
private theorem hNKTo172 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 172 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 170 2 hNKTo170 hNKAt170
private theorem hNKAt172 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 172 32 = true := by decide +kernel
private theorem hNKTo204 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 204 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 172 32 hNKTo172 hNKAt172
private theorem hNKAt204 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 204 5 = true := by decide +kernel
private theorem hNKTo209 : check 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 0 209 = true :=
  append 209 V2Model.NK.Certs.Helper.lhs (fun i j => (fastH_NK i j).1) 204 5 hNKTo204 hNKAt204

attribute [local irreducible] foldNK fullNK column in
theorem hEntryNK (i j : Fin 209) :
    helperMatrixNK (artificial test) (select V2Model.NK.Certs.Helper.rows i)
      (select V2Model.NK.Certs.Helper.columns j) = embed (hPairNK i j) := by
  let r := select (m := 254) V2Model.NK.Certs.Helper.rows i
  let t := column inactiveBoolNK (select (m := 809) V2Model.NK.Certs.Helper.columns j).val
  have ht : helperColsNK.getD j.val 0 = t := helperColsNK_eq j
  change (if r.val < 92 then algebraMap F G (W_NK _ _ t) else L_NK _ _ t) =
    embed (if r.val < 92 then real (fullNK r.val (helperColsNK.getD j.val 0))
      else foldNK (23, 0) (31, 0) (r.val - 92) (helperColsNK.getD j.val 0))
  rw [ht]
  split
  · rw [fullNK_eq testFixed, embReal, ← IsScalarTower.algebraMap_apply M F G]
  · rw [hFoldNK]

theorem helperEntriesNK (i j : Fin 209) :
    helperMatrixNK (artificial test) (select V2Model.NK.Certs.Helper.rows i)
      (select V2Model.NK.Certs.Helper.columns j) =
      algebraMap M G (matrix 209 V2Model.NK.Certs.Helper.lhs i j) := by
  rw [hEntryNK, ← fastH_NK_eq, ← cells hNKTo209 i j]
  simp only [embed, highZeroNK, map_zero, mul_zero, add_zero]

theorem helperMinorNK : Minor (helperMatrixNK (artificial test)) 209 := by
  refine ⟨select V2Model.NK.Certs.Helper.rows, select V2Model.NK.Certs.Helper.columns, ?_⟩
  have eq : (helperMatrixNK (artificial test)).submatrix
      (select V2Model.NK.Certs.Helper.rows) (select V2Model.NK.Certs.Helper.columns) =
      (algebraMap M G).mapMatrix (matrix 209 V2Model.NK.Certs.Helper.lhs) :=
    Matrix.ext helperEntriesNK
  rw [eq, ← RingHom.map_det]
  exact (map_ne_zero _).mpr V2Model.NK.Certs.Helper.nonzero

/-! ## 5. Direct D minor (`319 × 319`) -/

def fastD_NK (i j : ℕ) : M :=
  let r := V2Model.NK.Certs.D.rows.getD i 0 % 416
  let t := directColsNK.getD j 0
  if r < 92 then frontNK r t else part (shortFoldNK (23, 11) (31, 13) ((r - 92) / 2) t) (r % 2)

def dCellNK (i j : ℕ) : M :=
  let r := V2Model.NK.Certs.D.rows.getD i 0 % 416
  let t := directColsNK.getD j 0
  if r < 92 then frontNK r t else part (foldNK (23, 11) (31, 13) ((r - 92) / 2) t) (r % 2)

theorem fastD_NK_eq : fastD_NK = dCellNK := by
  unfold fastD_NK dCellNK; rw [shortFoldNK_eq]

private theorem dNKAt0 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 32 = true := by decide +kernel
private theorem dNKTo32 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 32 = true := dNKAt0
private theorem dNKAt32 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 32 32 = true := by decide +kernel
private theorem dNKTo64 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 64 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 32 32 dNKTo32 dNKAt32
private theorem dNKAt64 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 64 32 = true := by decide +kernel
private theorem dNKTo96 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 96 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 64 32 dNKTo64 dNKAt64
private theorem dNKAt96 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 96 32 = true := by decide +kernel
private theorem dNKTo128 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 128 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 96 32 dNKTo96 dNKAt96
private theorem dNKAt128 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 128 3 = true := by decide +kernel
private theorem dNKTo131 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 131 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 128 3 dNKTo128 dNKAt128
private theorem dNKAt131 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 131 2 = true := by decide +kernel
private theorem dNKTo133 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 133 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 131 2 dNKTo131 dNKAt131
private theorem dNKAt133 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 133 2 = true := by decide +kernel
private theorem dNKTo135 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 135 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 133 2 dNKTo133 dNKAt133
private theorem dNKAt135 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 135 2 = true := by decide +kernel
private theorem dNKTo137 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 137 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 135 2 dNKTo135 dNKAt135
private theorem dNKAt137 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 137 2 = true := by decide +kernel
private theorem dNKTo139 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 139 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 137 2 dNKTo137 dNKAt137
private theorem dNKAt139 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 139 32 = true := by decide +kernel
private theorem dNKTo171 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 171 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 139 32 dNKTo139 dNKAt139
private theorem dNKAt171 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 171 32 = true := by decide +kernel
private theorem dNKTo203 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 203 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 171 32 dNKTo171 dNKAt171
private theorem dNKAt203 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 203 32 = true := by decide +kernel
private theorem dNKTo235 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 235 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 203 32 dNKTo203 dNKAt203
private theorem dNKAt235 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 235 20 = true := by decide +kernel
private theorem dNKTo255 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 255 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 235 20 dNKTo235 dNKAt235
private theorem dNKAt255 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 255 2 = true := by decide +kernel
private theorem dNKTo257 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 257 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 255 2 dNKTo255 dNKAt255
private theorem dNKAt257 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 257 2 = true := by decide +kernel
private theorem dNKTo259 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 259 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 257 2 dNKTo257 dNKAt257
private theorem dNKAt259 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 259 2 = true := by decide +kernel
private theorem dNKTo261 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 261 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 259 2 dNKTo259 dNKAt259
private theorem dNKAt261 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 261 2 = true := by decide +kernel
private theorem dNKTo263 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 263 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 261 2 dNKTo261 dNKAt261
private theorem dNKAt263 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 263 2 = true := by decide +kernel
private theorem dNKTo265 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 265 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 263 2 dNKTo263 dNKAt263
private theorem dNKAt265 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 265 2 = true := by decide +kernel
private theorem dNKTo267 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 267 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 265 2 dNKTo265 dNKAt265
private theorem dNKAt267 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 267 2 = true := by decide +kernel
private theorem dNKTo269 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 269 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 267 2 dNKTo267 dNKAt267
private theorem dNKAt269 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 269 32 = true := by decide +kernel
private theorem dNKTo301 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 301 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 269 32 dNKTo269 dNKAt269
private theorem dNKAt301 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 301 18 = true := by decide +kernel
private theorem dNKTo319 : check 319 V2Model.NK.Certs.D.lhs fastD_NK 0 319 = true :=
  append 319 V2Model.NK.Certs.D.lhs fastD_NK 301 18 dNKTo301 dNKAt301

attribute [local irreducible] foldNK frontNK column in
theorem dEntryNK (i j : Fin 319) :
    directMatrixNK (artificial dTest) (select V2Model.NK.Certs.D.rows i)
      (select V2Model.NK.Certs.D.columns j) = ι (dCellNK i j) := by
  let r := select (m := 416) V2Model.NK.Certs.D.rows i
  let t := column (fun k => !selected k) (select (m := 744) V2Model.NK.Certs.D.columns j).val
  have ht : directColsNK.getD j.val 0 = t := directColsNK_eq j
  change (if r.val < 92 then W_NK _ _ t else coord _ (L_NK _ _ t) _) =
    ι (if r.val < 92 then frontNK r.val (directColsNK.getD j.val 0)
      else part (foldNK (23, 11) (31, 13) ((r.val - 92) / 2) (directColsNK.getD j.val 0)) (r.val % 2))
  rw [ht]
  split
  · exact frontNK_eq fixedD _ _ (fun _ => zeroWeightNK _ _)
  · rw [dFoldNK, coordinate _ _ (by omega)]

theorem directEntriesNK (i j : Fin 319) :
    directMatrixNK (artificial dTest) (select V2Model.NK.Certs.D.rows i)
      (select V2Model.NK.Certs.D.columns j) =
      ι (matrix 319 V2Model.NK.Certs.D.lhs i j) := by
  rw [dEntryNK, ← fastD_NK_eq, ← cells dNKTo319 i j]

theorem directMinorNK : Minor (directMatrixNK (artificial dTest)) 319 := by
  refine ⟨select V2Model.NK.Certs.D.rows, select V2Model.NK.Certs.D.columns, ?_⟩
  have eq : (directMatrixNK (artificial dTest)).submatrix
      (select V2Model.NK.Certs.D.rows) (select V2Model.NK.Certs.D.columns) =
      (algebraMap M F).mapMatrix (matrix 319 V2Model.NK.Certs.D.lhs) := Matrix.ext directEntriesNK
  rw [eq, ← RingHom.map_det]
  exact (map_ne_zero _).mpr V2Model.NK.Certs.D.nonzero

/-! ## 6. Exact NK sample-node rank summary -/

theorem helperAtNodesNK :
    (helperMatrixNK (artificial test)).rank = 209 ∧ (maskW_NK (artificial test)).rank = 91 :=
  ⟨le_antisymm (helperUpperNK _) (lower _ helperMinorNK),
   le_antisymm (maskUpperNK _) (lower _ maskMinorNK)⟩

theorem dAtNodesNK :
    (directMatrixNK (artificial dTest)).rank = 319 ∧ (allMaskNK (artificial dTest)).rank = 320 := by
  have same : maskW_NK (artificial dTest) = maskW_NK (artificial test) := by
    ext i j
    change W_NK (artificial dTest) i (spareIndex j) = W_NK (artificial test) i (spareIndex j)
    rw [frontNK_eq fixedD _ _ (fun _ => zeroWeightNK _ _),
        frontNK_eq testFixed _ _ (fun _ => zeroWeightNK _ _)]
  have hi := upperFromFrontNK (artificial dTest) (by rw [same, helperAtNodesNK.2])
  have lo := lower _ directMinorNK
  have rise := mask_strict_nk (artificial dTest)
  omega

#print axioms cachedNK_eq
#print axioms maskMinorNK
#print axioms helperMinorNK
#print axioms directMinorNK
#print axioms helperAtNodesNK
#print axioms dAtNodesNK

end V2.NKWallet.Mask.CertLink
