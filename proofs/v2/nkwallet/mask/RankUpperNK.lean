import nkmodel.PrivacyNK
import Rank5.Pin3.Upper

/-!
# Structural Upper Rank Bounds and `fourNK` Characterization for `V2-PIN-8` / `NKSPLIT`

Proves the complete structural linear-algebra chain for the 809-inactive-row (`215` active,
`2,362` spare, `430` active-helper) NKSPLIT matrices (`W_NK`, `L_NK`, `maskW_NK`,
`helperMatrixNK`, `directMatrixNK`, `jointMatrixNK`, `blocksNK`):

1. `unrestrictedUpperNK`: `(unrestrictedNK p).rank ≤ 209`.
2. `helperUpperNK`: `(helperMatrixNK p).rank ≤ 209`.
3. `maskUpperNK`: `(maskW_NK p).rank ≤ 91`.
4. `exactRanksNK`: minors `(119, 209, 91)` force exact ranks `(119, 209, 91)`.
5. `spareLowerNK`, `jointUpperNK`, `intervalNK`: under surjective `basisPair p` and
   minors `209`, `91`, we obtain `509 ≤ finrank F (range (blocksNK p).spare)`,
   `(jointMatrixNK p).rank ≤ 510`, and `(blocksNK p).Pass`.
6. `upperNK` & `upperFromFrontNK`: `(allMaskNK p).rank ≤ 320`.
7. `dimensionsNK` & `enoughNK`: minors `(209, 91, 319)` plus surjective `basisPair p`
   imply `fourNK (blocksNK p)`.
-/

noncomputable section
namespace V2.NKWallet.Mask.RankUpper

open LinearMap Module Finset
open V2.Sound V2.Sound.RO
open V2.ZK5 V2.ZK5.Concrete V2.ZK5.Concrete.Dependence V2.ZK5.Concrete.DOnly V2.ZK5.Honest
open V2Model.NK.Rank V2Model.NK.Privacy
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Compression, `unrestrictedNK`, and `spareLowerNK` / `jointUpperNK` -/

section Compression
variable (p : Points)

def unrestrictedNK : Matrix (Fin 254) (Fin 1024) G := fun i j =>
  if i.val < 92 then algebraMap F G (W_NK p i j) else L_NK p (i.val - 92) j

def U_NK := range (unrestrictedNK p).mulVecLin
def J_NK := range (jointMatrixNK p).mulVecLin

attribute [local irreducible] W_NK L_NK column

theorem collapsedNK (k : Fin 3072) :
    collapse p ((jointMatrixNK p).col k) =
      p.g (groupOf k) • (unrestrictedNK p).col (withinCol k) := by
  funext i
  by_cases h : i.val < 92
  · have g : k.val / 1024 < 3 := by omega
    simp only [collapse, pi_apply, dif_pos h, LinearMap.add_apply, smulRight_apply, entry, proj_apply,
      Matrix.col_apply, jointMatrixNK, if_pos (show i.val < 276 by omega),
      if_pos (show 92 + i.val < 276 by omega), if_pos (show 184 + i.val < 276 by omega),
      Nat.div_eq_of_lt h, show (92 + i.val) / 92 = 1 by omega, show (184 + i.val) / 92 = 2 by omega,
      Nat.mod_eq_of_lt h, show (92 + i.val) % 92 = i.val by omega, show (184 + i.val) % 92 = i.val by omega,
      Pi.smul_apply, unrestrictedNK, if_pos h, withinCol, Algebra.smul_def]
    generalize hg : groupOf k = a
    have eq : k.val / 1024 = a.val := congrArg Fin.val hg
    fin_cases a <;> simp [eq, mul_comm]
  · let n := i.val - 92
    simp only [collapse, pi_apply, dif_neg h, comp_apply, LinearMap.prod_apply, Function.prod,
      entry, proj_apply, Matrix.col_apply, jointMatrixNK,
      if_neg (show ¬ 276 + 2 * n < 276 by omega), if_neg (show ¬ 277 + 2 * n < 276 by omega),
      show (276 + 2 * n - 276) / 2 = n by omega, show (277 + 2 * n - 276) / 2 = n by omega,
      show (276 + 2 * n) % 2 = 0 by omega, show (277 + 2 * n) % 2 = 1 by omega,
      Pi.smul_apply, unrestrictedNK, if_neg h, withinCol, smul_eq_mul, ← show n = i.val - 92 from rfl]
    rw [recover]; rfl

theorem thirdColNK (k : Fin 3072) (i : Fin 92) :
    third ((jointMatrixNK p).col k) i =
      if 2048 ≤ k.val then W_NK p i (k.val % 1024) else 0 := by
  change jointMatrixNK p ⟨184 + i.val, by omega⟩ k = _
  simp only [jointMatrixNK, if_pos (show 184 + i.val < 276 by omega),
    show (184 + i.val) / 92 = 2 by omega, show (184 + i.val) % 92 = i.val by omega,
    show 2 = k.val / 1024 ↔ 2048 ≤ k.val by omega]

def S_NK := range (blocksNK p).spare
def projectD_NK := third.domRestrict (S_NK p)
def projectH_NK := (collapse p).comp ((S_NK p).subtype.comp (ker (projectD_NK p)).subtype)

theorem spareEntryNK (j : Fin 2362) : (jointMatrixNK p).col (spareColNK j) ∈ S_NK p := by
  refine ⟨Pi.single j 1, ?_⟩
  change (restrictColsNK p spareColNK).mulVecLin _ = _
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

theorem dImageNK : range (maskW_NK p).mulVecLin ≤ range (projectD_NK p) := by
  rw [Matrix.range_mulVecLin, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  let k : Fin 2362 := ⟨1618 + i.val, by omega⟩
  have ek : (spareColNK k).val = 2048 + (spareIndex i).val := by
    simp only [k, spareColNK, dif_neg (show ¬ 1618 + i.val < 1618 by omega), Nat.add_sub_cancel_left]
  refine ⟨⟨_, spareEntryNK p k⟩, ?_⟩
  funext r
  change third ((jointMatrixNK p).col (spareColNK k)) r = W_NK p r (spareIndex i)
  rw [thirdColNK, ek, if_pos (by omega),
    show (2048 + (spareIndex i).val) % 1024 = (spareIndex i).val by omega]

theorem hColNK (j : Fin 809) (b : Fin 3) (h : b.val < 2) :
    p.g b • (helperMatrixNK p).col j ∈ range (projectH_NK p) := by
  let k : Fin 2362 := ⟨809 * b.val + j.val, by omega⟩
  have ek : (spareColNK k).val = 1024 * b.val + column inactiveBoolNK j := by
    simp only [k, spareColNK, dif_pos (show 809 * b.val + j.val < 1618 by omega),
      show (809 * b.val + j.val) % 809 = j.val by omega,
      show (809 * b.val + j.val) / 809 = b.val by omega]
  have bound := (column_spec inactiveBoolNK j).1
  let y : S_NK p := ⟨_, spareEntryNK p k⟩
  have hy : projectD_NK p y = 0 := by
    funext r
    change third ((jointMatrixNK p).col (spareColNK k)) r = 0
    rw [thirdColNK, if_neg (by omega)]
  refine ⟨⟨y, hy⟩, ?_⟩
  change collapse p ((jointMatrixNK p).col (spareColNK k)) = _
  rw [collapsedNK, show groupOf (spareColNK k) = b from Fin.ext (by simp only [groupOf, ek]; omega)]
  apply congrArg (p.g b • ·)
  funext i
  simp only [Matrix.col_apply, unrestrictedNK, withinCol, ek,
    show (1024 * b.val + column inactiveBoolNK j) % 1024 = column inactiveBoolNK j by omega,
    helperMatrixNK]

theorem hImageNK (onto : Function.Surjective (basisPair p)) :
    (range (helperMatrixNK p).mulVecLin).restrictScalars F ≤ range (projectH_NK p) := by
  intro y hy
  change y ∈ range (helperMatrixNK p).mulVecLin at hy
  rw [Matrix.range_mulVecLin] at hy
  let R := range (projectH_NK p)
  suffices ∀ a : G, a • y ∈ R by simpa only [one_smul] using this 1
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    intro a
    obtain ⟨⟨x, y⟩, rfl⟩ := onto a
    change (x • p.g 0 + y • p.g 1) • _ ∈ R
    rw [add_smul, smul_assoc, smul_assoc]
    exact R.add_mem (R.smul_mem x (hColNK p j 0 (by decide))) (R.smul_mem y (hColNK p j 1 (by decide)))
  | zero => simp
  | add u v _ _ a b => intro z; rw [smul_add]; exact R.add_mem (a z) (b z)
  | smul r u _ h => intro z; rw [← mul_smul]; exact h _

theorem spareLowerNK (onto : Function.Surjective (basisPair p)) :
    2 * (helperMatrixNK p).rank + (maskW_NK p).rank ≤ finrank F (S_NK p) := by
  have h := (Submodule.finrank_mono (hImageNK p onto)).trans (finrank_range_le (projectH_NK p))
  change finrank F (range (helperMatrixNK p).mulVecLin) ≤ _ at h
  rw [← finrank_mul_finrank F G, extension] at h
  rw [← finrank_range_add_finrank_ker (projectD_NK p), add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono (dImageNK p)) h

theorem inFullNK (y : J_NK p) : collapse p y.val ∈ U_NK p := by
  have sub : (J_NK p).map (collapse p) ≤ (U_NK p).restrictScalars F := by
    rw [J_NK, Matrix.range_mulVecLin, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [collapsedNK]
    change p.g (groupOf k) • (unrestrictedNK p).col (withinCol k) ∈ U_NK p
    apply Submodule.smul_mem
    rw [U_NK, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact sub ⟨y.val, y.property, rfl⟩

def compressedNK : J_NK p →ₗ[F] U_NK p × V F 92 :=
  (((collapse p).domRestrict (J_NK p)).codRestrict ((U_NK p).restrictScalars F)
    (inFullNK p)).prod (third.domRestrict (J_NK p))

theorem jointUpperNK (onto : Function.Surjective (basisPair p)) :
    (jointMatrixNK p).rank ≤ 2 * (unrestrictedNK p).rank + 92 := by
  have inj : Function.Injective (compressedNK p) := by
    intro x y h
    exact Subtype.ext (faithful p onto (congrArg
      (fun t : U_NK p × V F 92 => (t.1.val, t.2)) h))
  have dim := Submodule.finrank_le (range (compressedNK p))
  rw [finrank_range_of_inj inj, Module.finrank_prod, ← finrank_mul_finrank F G (U_NK p), extension,
    show finrank F (V F 92) = 92 by simp [V]] at dim
  exact dim

end Compression

/-! ## 2. Channel/fold dependence and `unrestrictedUpperNK ≤ 209` -/

section DependenceNK
variable (p : Points)

theorem liftNK (f g : Y →ₗ[G] G)
    (h : ∀ j, f ((unrestrictedNK p).col j) = g ((unrestrictedNK p).col j))
    (y : U_NK p) : f y.val = g y.val := by
  have sub : U_NK p ≤ LinearMap.ker (f - g) := by
    rw [U_NK, Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact sub_eq_zero.mpr (h j)
  exact sub_eq_zero.mp (show f y.val - g y.val = 0 from sub y.property)

local notation "vNK" => Matrix.col (unrestrictedNK p)

theorem lowNK (j : Fin 1024) (n : ℕ) (hn : n < 92) :
    Dependence.read n (vNK j) = algebraMap F G (W_NK p n j.val) := by
  simp only [Dependence.read, LinearMap.proj_apply, Matrix.col_apply, unrestrictedNK,
    Nat.mod_eq_of_lt (show n < 254 by omega), if_pos hn]

theorem highNK (j : Fin 1024) (n : ℕ) (hn : 92 ≤ n) (lt : n < 254) :
    Dependence.read n (vNK j) = L_NK p (n - 92) j.val := by
  simp only [Dependence.read, LinearMap.proj_apply, Matrix.col_apply, unrestrictedNK,
    Nat.mod_eq_of_lt lt, if_neg (not_lt.mpr hn)]

theorem originalNK (j : Fin 1024) (q : Fin 21) (t : ℕ) (ht : t < 4) :
    Dependence.read (8 + 4 * q.val + t) (vNK j) =
      if j.val % 4 = t then Dependence.basis p q (j.val / 4) else 0 := by
  rw [lowNK p j _ (by omega), W_NK, if_neg (by omega), if_neg (by omega), leaf]
  have e : (⟨((8 + 4 * q.val + t - 8) / 4) % 21, by omega⟩ : Fin 21) = q :=
    Fin.ext (by simp; omega)
  rw [e, show (8 + 4 * q.val + t - 8) % 4 = t by omega]
  split <;> simp only [Dependence.basis, map_zero]

theorem channelNK (j : Fin 1024) (q : Fin 21) (s : ℕ) (hs : s < 4) :
    Dependence.read (156 + 4 * q.val + s) (vNK j) =
      if j.val / 4 % 4 = s then p.alpha ^ (j.val % 4) * Dependence.basis p q (4 * (j.val / 16)) else 0 := by
  rw [highNK p j _ (by omega) (by omega), L_NK, if_neg (by omega), if_pos (by omega)]
  have e : (⟨((156 + 4 * q.val + s - 92 - 64) / 4) % 21, by omega⟩ : Fin 21) = q :=
    Fin.ext (by simp; omega)
  rw [e, show (156 + 4 * q.val + s - 92 - 64) % 4 = s by omega]
  rfl

theorem finalEntryNK (j : Fin 1024) (i : ℕ) (hi : i < 64) :
    Dependence.read (92 + i) (vNK j) =
      if j.val / 16 = i then p.alpha ^ (j.val % 4) * p.beta ^ (j.val / 4 % 4) else 0 := by
  rw [highNK p j _ (by omega) (by omega), Nat.add_sub_cancel_left, L_NK, if_pos hi]

theorem firstLineNK (q : Fin 21) (y : U_NK p) :
    dot 4 (p.alpha ^ ·) (orig q) y.val = dot 4 (Dependence.basis p q) (chan q) y.val := by
  apply liftNK
  intro j
  rw [isolated (by omega : j.val % 4 < 4) _ (orig q) _ _ (originalNK p j q),
      isolated (by omega : j.val / 4 % 4 < 4) _ (chan q) _ _ (channelNK p j q)]
  unfold Dependence.basis
  rw [splitLine _ (j.val / 4), Nat.div_div_eq_div_mul, map_mul, map_mul, mul_left_comm]

theorem secondLineNK (q : Fin 21) (y : U_NK p) :
    dot 4 (p.beta ^ ·) (chan q) y.val =
      dot 64 (fun i => Dependence.basis p q (4 * i)) msg y.val := by
  apply liftNK
  intro j
  rw [isolated (by omega : j.val / 4 % 4 < 4) _ (chan q) _ _ (channelNK p j q),
      isolated (by omega : j.val / 16 < 64) _ msg _ _ (finalEntryNK p j)]
  ring

def w₀NK (j h : ℕ) := dualWeight_NK p (4 * (j / 4) + h)
def w₁NK (j h : ℕ) := dual_NK p (4 * (j / 16) + h)

theorem cEntryNK (j : Fin 1024) (d : ℕ) (hd : d < 7) :
    read (C d) (vNK j) = tap (w₀NK p j) (j.val % 4) d := by
  unfold C
  rw [highNK p j _ (by omega) (by omega), L_NK, if_neg (by omega), if_neg (by omega),
    if_pos (by omega), show (240 + 2 * d - 92 - 148) / 2 = d by omega]
  rfl

theorem eEntryNK (j : Fin 1024) (d : ℕ) (hd : d < 7) :
    read (E d) (vNK j) = p.alpha ^ (j.val % 4) * tap (w₁NK p j) (j.val / 4 % 4) d := by
  unfold E
  rw [highNK p j _ (by omega) (by omega), L_NK, if_neg (by omega), if_neg (by omega),
    if_neg (by omega), show (241 + 2 * d - 92 - 148) / 2 = d by omega, Nat.div_div_eq_div_mul]
  unfold tap w₁NK
  split
  · rw [mul_div_assoc]
  · rw [mul_zero]

theorem cValueNK (j : Fin 1024) :
    dot 7 (p.alpha ^ ·) C (vNK j) = p.alpha ^ (j.val % 4) * dual_NK p (j.val / 4) := by
  rw [applyDot]
  refine Eq.trans (sum_congr rfl (fun d hd => congrArg (p.alpha ^ d * ·)
    (cEntryNK p j d (mem_range.mp hd)))) ?_
  exact specialise (w₀NK p j) p.alpha _ (by omega)

theorem eValueNK (j : Fin 1024) :
    dot 7 (p.beta ^ ·) E (vNK j) =
      p.alpha ^ (j.val % 4) * (p.beta ^ (j.val / 4 % 4) * dualAt (w₁NK p j) p.beta) := by
  rw [applyDot, ← specialise _ _ _ (by omega), mul_sum]
  refine sum_congr rfl ?_
  intro d hd
  rw [eEntryNK p j _ (mem_range.mp hd), mul_left_comm]

theorem firstBoundaryNK (y : U_NK p) :
    read (C 0) y.val + read (C 4) y.val =
      (dot 8 ((algebraMap F G p.kappa) ^ ·) id y.val) / 4 := by
  suffices h : (read (C 0) + read (C 4)) y.val =
      ((4 : G)⁻¹ • dot 8 ((algebraMap F G p.kappa) ^ ·) id) y.val by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  apply liftNK
  intro j
  rw [LinearMap.add_apply, cEntryNK _ _ _ (by decide), cEntryNK _ _ _ (by decide),
    boundary _ _ (by omega), LinearMap.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  unfold w₀NK
  rw [show 4 * (j.val / 4) + j.val % 4 = j.val by omega, dualWeight_NK, map_sum, applyDot]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [show id d = d from rfl, lowNK p j _ (by have := mem_range.mp hd; omega), map_mul, map_pow]

theorem secondBoundaryNK (y : U_NK p) :
    read (E 0) y.val + read (E 4) y.val = (dot 7 (p.alpha ^ ·) C y.val) / 4 := by
  suffices h : (read (E 0) + read (E 4)) y.val = ((4 : G)⁻¹ • dot 7 (p.alpha ^ ·) C) y.val by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  apply liftNK
  intro j
  rw [LinearMap.add_apply, eEntryNK _ _ _ (by decide), eEntryNK _ _ _ (by decide),
    ← mul_add, boundary _ _ (by omega), LinearMap.smul_apply, smul_eq_mul, cValueNK]
  unfold w₁NK
  rw [show 4 * (j.val / 16) + j.val / 4 % 4 = j.val / 4 by omega]
  ring

def lastDualNK (i : ℕ) := dualAt (fun h => dual_NK p (4 * i + h)) p.beta

theorem finalEvaluationNK (y : U_NK p) :
    dot 7 (p.beta ^ ·) E y.val = dot 64 (lastDualNK p) msg y.val := by
  apply liftNK
  intro j
  rw [eValueNK, isolated (by omega : j.val / 16 < 64) _ msg _ _ (finalEntryNK p j)]
  unfold lastDualNK w₁NK
  ring

def projectNK : U_NK p →ₗ[G] (Fin 209 → G) :=
  LinearMap.pi fun k => (read (keep p k.val)).domRestrict (U_NK p)

private theorem zeroDotNK {y : U_NK p} (n : ℕ) (f : ℕ → G) (r : ℕ → ℕ)
    (hz : ∀ i < n, read (r i) y.val = 0) : dot n f r y.val = 0 := by
  rw [applyDot]
  exact sum_eq_zero fun i hi => by rw [hz i (mem_range.mp hi), mul_zero]

section ProjectKernel
variable {p} {y : U_NK p} (h : projectNK p y = 0)
include h

private theorem keptNK (k : ℕ) (hk : k < 209) : read (keep p k) y.val = 0 :=
  congrFun h ⟨k, hk⟩

private theorem fixedNK (n : ℕ) (hn : n < 8 ∨ 92 ≤ n ∧ n < 156) : read n y.val = 0 := by
  rcases hn with h₀ | h₁
  · simpa only [keep, if_pos h₀] using keptNK h n (by omega)
  · have eq : keep p (71 + (n - 92)) = n := by unfold keep; split_ifs <;> omega
    rw [← eq]; exact keptNK h _ (by omega)

private theorem nonconstantNK (q : Fin 21) (s : ℕ) (lo : 0 < s) (hi : s < 4) :
    read (orig q s) y.val = 0 ∧ read (chan q s) y.val = 0 := by
  have eq₁ : keep p (8 + 3 * q.val + (s - 1)) = orig q s := by
    unfold keep orig; rw [if_neg (by omega), if_pos (by omega)]; omega
  have eq₂ : keep p (135 + 3 * q.val + (s - 1)) = chan q s := by
    unfold keep chan; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  rw [← eq₁, ← eq₂]
  exact ⟨keptNK h _ (by omega), keptNK h _ (by omega)⟩

private theorem channelsNK (q : Fin 21) (s : ℕ) (hs : s < 4) :
    read (orig q s) y.val = 0 ∧ read (chan q s) y.val = 0 := by
  by_cases h₀ : s = 0
  · subst s
    have b := secondLineNK p q y
    rw [zeroDotNK p 64 _ msg (fun i hi => fixedNK h _ (.inr (by unfold msg; omega))),
        concentrated 0 (by decide) (fun i hi ne => (nonconstantNK h q i (by omega) hi).2),
        pow_zero, one_mul] at b
    have a := firstLineNK p q y
    rw [concentrated 0 (by decide) (fun i hi ne => (nonconstantNK h q i (by omega) hi).1),
        pow_zero, one_mul, zeroDotNK p _ _ _ (by
          intro i hi
          by_cases he : i = 0
          · subst i; exact b
          · exact (nonconstantNK h q i (by omega) hi).2)] at a
    exact ⟨a, b⟩
  exact nonconstantNK h _ _ (by omega) hs

private theorem firstZeroNK (d : ℕ) (hd : d < 7) : read (C d) y.val = 0 := by
  have others (i : ℕ) (hi : i < 7) (ne : i ≠ 4) : read (C i) y.val = 0 := by
    let k := if i < 4 then 198 + i else 197 + i
    have eq : keep p k = C i := by
      unfold keep
      have range : 198 ≤ k ∧ k < 204 := by unfold k; split <;> omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      apply congrArg C; unfold k; split_ifs <;> omega
    rw [← eq]; apply keptNK h; unfold k; split <;> omega
  by_cases he : d = 4
  · subst d
    have eq := firstBoundaryNK p y
    rw [others 0 (by decide) (by decide), zero_add,
      zeroDotNK p 8 _ _root_.id (fun i hi => fixedNK h _ (.inl hi)), zero_div] at eq
    exact eq
  exact others _ hd he

private theorem secondZeroNK (d : ℕ) (hd : d < 7) : read (E d) y.val = 0 := by
  have b := secondBoundaryNK p y
  rw [zeroDotNK p _ _ _ (firstZeroNK h), zero_div] at b
  have f := finalEvaluationNK p y
  rw [zeroDotNK p 64 _ msg (fun i hi => fixedNK h _ (.inr (by unfold msg; omega)))] at f
  have other (k : ℕ) (hk : 204 ≤ k) (lt : k < 208) : read (keep p k) y.val = 0 :=
    keptNK h k (by omega)
  have e2 : Dependence.read (E 2) y.val = 0 := by
    have eq : keep p 204 = E 2 := by simp [keep]
    rw [← eq]; exact other 204 (by decide) (by decide)
  have e3 : Dependence.read (E 3) y.val = 0 := by
    have eq : keep p 205 = E 3 := by simp [keep]
    rw [← eq]; exact other 205 (by decide) (by decide)
  have e5 : Dependence.read (E 5) y.val = 0 := by
    have eq : keep p 206 = E 5 := by simp [keep]
    rw [← eq]; exact other 206 (by decide) (by decide)
  have e6 : Dependence.read (E 6) y.val = 0 := by
    have eq : keep p 207 = E 6 := by simp [keep]
    rw [← eq]; exact other 207 (by decide) (by decide)
  have saved : (if p.beta = 0 then read (E 1) y.val else read (E 0) y.val) = 0 := by
    have eq : keep p 208 = E (if p.beta = 0 then 1 else 0) := by
      unfold keep; simp only [show ¬(208 < 8) by decide, show ¬(208 < 71) by decide,
        show ¬(208 < 135) by decide, show ¬(208 < 198) by decide,
        show ¬(208 < 204) by decide, show ¬(208 < 208) by decide, ↓reduceIte]
    have h208 := keptNK h 208 (by decide)
    rw [eq] at h208
    split_ifs at h208 ⊢ <;> exact h208
  have ev : read (E 0) y.val + p.beta * read (E 1) y.val + p.beta ^ 4 * read (E 4) y.val = 0 := by
    rw [applyDot] at f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      pow_one, e2, e3, e5, e6, mul_zero, add_zero] at f
    exact f
  obtain ⟨e0, e1, e4⟩ := twoFree p.beta (read (E 0) y.val) (read (E 1) y.val) (read (E 4) y.val) b ev saved
  interval_cases d <;> assumption

end ProjectKernel

theorem injectiveNK : Function.Injective (projectNK p) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro y h
  apply Subtype.ext
  funext i
  change y.val i = 0
  suffices zero : Dependence.read i.val y.val = 0 by
    simpa only [Dependence.read, proj_apply, Nat.mod_eq_of_lt i.isLt, Fin.eta] using zero
  by_cases a : i.val < 8 ∨ 92 ≤ i.val ∧ i.val < 156
  · exact fixedNK h _ a
  by_cases b : i.val < 92
  · let q : Fin 21 := ⟨(i.val - 8) / 4, by omega⟩
    have eq : i.val = orig q ((i.val - 8) % 4) := by unfold orig q; simp; omega
    rw [eq]
    exact (channelsNK h q _ (by omega)).1
  by_cases c : i.val < 240
  · let q : Fin 21 := ⟨(i.val - 156) / 4, by omega⟩
    have eq : i.val = chan q ((i.val - 156) % 4) := by unfold chan q; simp; omega
    rw [eq]
    exact (channelsNK h q _ (by omega)).2
  let d := (i.val - 240) / 2
  have hd : d < 7 := by unfold d; omega
  rcases (show i.val = C d ∨ i.val = E d by unfold C E d; omega) with he | he
  · rw [he]; exact firstZeroNK h d hd
  · rw [he]; exact secondZeroNK h d hd

theorem unrestrictedUpperNK : (unrestrictedNK p).rank ≤ 209 := by
  have dim := Submodule.finrank_le (LinearMap.range (projectNK p))
  rw [finrank_range_of_inj (injectiveNK p), Module.finrank_pi, Fintype.card_fin] at dim
  exact dim

attribute [local irreducible] column W_NK L_NK

theorem helperUpperNK : (helperMatrixNK p).rank ≤ 209 :=
  ((unrestrictedNK p).rank_submatrix_le id
    (fun i : Fin 809 => ⟨column inactiveBoolNK i, (column_spec inactiveBoolNK i).1⟩)).trans
      (unrestrictedUpperNK p)

theorem zeroWeightNK (j : Fin 744) : W_NK p 4 (spareIndex j) = 0 := by
  rw [W_NK_eq_W_of_ne_zero p 4 _ (by decide)]
  exact zeroWeight p j

theorem maskUpperNK : (maskW_NK p).rank ≤ 91 := by
  let S := range (maskW_NK p).mulVecLin
  have zero : S ≤ ker (proj (4 : Fin 92) : (Fin 92 → F) →ₗ[F] F) := by
    unfold S
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact zeroWeightNK p j
  let t : S →ₗ[F] (Fin 91 → F) :=
    LinearMap.pi fun i => (proj ((4 : Fin 92).succAbove i)).domRestrict S
  have inj : Function.Injective t := by
    intro x y e
    apply Subtype.ext
    funext i
    by_cases h : i = 4
    · subst i
      exact (show x.val 4 = 0 from zero x.property).trans
        (show y.val 4 = 0 from zero y.property).symm
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    exact congrFun e j
  have dim := Submodule.finrank_le (range t)
  rw [finrank_range_of_inj inj, finrank_pi, Fintype.card_fin] at dim
  exact dim

theorem exactRanksNK (t : Minor (traceMatrixNK p) 119) (h : Minor (helperMatrixNK p) 209)
    (d : Minor (maskW_NK p) 91) :
    (traceMatrixNK p).rank = 119 ∧ (helperMatrixNK p).rank = 209 ∧ (maskW_NK p).rank = 91 :=
  ⟨le_antisymm (traceMatrixNK p).rank_le_height (lower _ t),
    le_antisymm (helperUpperNK p) (lower _ h), le_antisymm (maskUpperNK p) (lower _ d)⟩

theorem rankIntervalNK (onto : Function.Surjective (basisPair p))
    (h : 209 ≤ (helperMatrixNK p).rank) (d : 91 ≤ (maskW_NK p).rank) :
    509 ≤ finrank F (range (blocksNK p).spare) ∧ (jointMatrixNK p).rank ≤ 510 ∧
    (blocksNK p).Pass := by
  have lo : 509 ≤ finrank F (S_NK p) := le_trans (by omega) (spareLowerNK p onto)
  have hi := (jointUpperNK p onto).trans
    (show 2 * (unrestrictedNK p).rank + 92 ≤ 510 by have := unrestrictedUpperNK p; omega)
  exact ⟨lo, hi, joint_pass_nk p lo hi⟩

end DependenceNK

/-! ## 3. D-only `allMaskNK ≤ 320`, `dimensionsNK`, and `enoughNK : fourNK (blocksNK p)` -/

section DOnlyNK
variable (p : Points)

def allMaskNK : Matrix (Fin 416) (Fin 1024) F := fun i j =>
  if i.val < 92 then W_NK p i j
  else coord field_tower.1.ne_zero (L_NK p ((i.val - 92) / 2) j) (i.val % 2)

def spaceNK := range (allMaskNK p).mulVecLin
def ambientNK := (U_NK p).restrictScalars F
def observeNK := (front.prod (tail p)).domRestrict (ambientNK p)

theorem ontoNK (h : 209 ≤ (helperMatrixNK p).rank) : Function.Surjective (projectNK p) := by
  have lo := (unrestrictedNK p).rank_submatrix_le id
    (fun i : Fin 809 => ⟨column inactiveBoolNK i, (column_spec inactiveBoolNK i).1⟩)
  have dim : finrank G (U_NK p) = 209 := le_antisymm (unrestrictedUpperNK p) (h.trans lo)
  exact (injective_iff_surjective_of_finrank_eq_finrank (by simp [dim])).mp (injectiveNK p)

section EarlyZeroNK
variable {p} {y : U_NK p} (h : ∀ k : Fin 209, k.val < 198 → projectNK p y k = 0)
include h

private theorem firstEarlyNK (k : ℕ) (hk : k < 198) : read (keep p k) y.val = 0 :=
  h ⟨k, by omega⟩ hk

private theorem earlyFixedNK (n : ℕ) (hn : n < 8 ∨ 92 ≤ n ∧ n < 156) : read n y.val = 0 := by
  rcases hn with h₀ | h₁
  · simpa only [keep, if_pos h₀] using firstEarlyNK h n (by omega)
  · have eq : keep p (71 + (n - 92)) = n := by unfold keep; split_ifs <;> omega
    rw [← eq]; exact firstEarlyNK h _ (by omega)

private theorem earlyNonconstantNK (q : Fin 21) (s : ℕ) (lo : 0 < s) (hi : s < 4) :
    read (orig q s) y.val = 0 ∧ read (chan q s) y.val = 0 := by
  have eq₁ : keep p (8 + 3 * q.val + (s - 1)) = orig q s := by
    unfold keep orig; rw [if_neg (by omega), if_pos (by omega)]; omega
  have eq₂ : keep p (135 + 3 * q.val + (s - 1)) = chan q s := by
    unfold keep chan; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  rw [← eq₁, ← eq₂]
  exact ⟨firstEarlyNK h _ (by omega), firstEarlyNK h _ (by omega)⟩

private theorem earlyChannelsNK (q : Fin 21) (s : ℕ) (hs : s < 4) :
    read (orig q s) y.val = 0 ∧ read (chan q s) y.val = 0 := by
  by_cases h₀ : s = 0
  · subst s
    have b := secondLineNK p q y
    rw [zeroDotNK p 64 _ msg (fun i hi => earlyFixedNK h _ (.inr (by unfold msg; omega))),
        concentrated 0 (by decide) (fun i hi ne => (earlyNonconstantNK h q i (by omega) hi).2),
        pow_zero, one_mul] at b
    have a := firstLineNK p q y
    rw [concentrated 0 (by decide) (fun i hi ne => (earlyNonconstantNK h q i (by omega) hi).1),
        pow_zero, one_mul, zeroDotNK p _ _ _ (by
          intro i hi
          by_cases he : i = 0
          · subst i; exact b
          · exact (earlyNonconstantNK h q i (by omega) hi).2)] at a
    exact ⟨a, b⟩
  exact earlyNonconstantNK h _ _ (by omega) hs

theorem lowZeroNK (k : Fin 92) : read k.val y.val = 0 := by
  by_cases a : k.val < 8
  · exact earlyFixedNK h _ (.inl a)
  let q : Fin 21 := ⟨(k.val - 8) / 4, by omega⟩
  have eq : k.val = orig q ((k.val - 8) % 4) := by unfold orig q; simp; omega
  rw [eq]
  exact (earlyChannelsNK h q _ (by omega)).1

end EarlyZeroNK

theorem extraNK (full : 209 ≤ (helperMatrixNK p).rank) (v : V G 6) :
    ∃ z : U_NK p, (∀ k : Fin 92, read k.val z.val = 0) ∧ ∀ i, projectNK p z (ix i) = v i := by
  obtain ⟨z, hz⟩ := ontoNK p full (fun i => if 198 ≤ i.val then v (Fin.ofNat 6 (i.val - 198)) else 0)
  exact ⟨z, lowZeroNK (y := z) (by intro k hk; simp only [hz, if_neg (not_le.mpr hk)]),
    fun i => by simp [hz, ix, Fin.ofNat, Nat.mod_eq_of_lt i.isLt]⟩

theorem recoverFrontNK (j : Fin 1024) :
    front (unpack (0, 1) • (unrestrictedNK p).col j) = fun i => W_NK p i.val j.val := by
  funext i
  change im (read i.val (unpack (0, 1) • (unrestrictedNK p).col j)) = _
  rw [map_smul, lowNK _ _ _ i.isLt, smul_eq_mul, mul_comm, ← Algebra.smul_def, ← map_smul]
  simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_zero, mul_one] using imPair 0 (W_NK p i.val j.val)

def wAllNK : Matrix (Fin 92) (Fin 1024) F := fun i j => W_NK p i j

attribute [local irreducible] W_NK L_NK column

theorem frontOntoNK (h : 91 ≤ (maskW_NK p).rank) : (ambientNK p).map front = ⊤ := by
  have m : range (wAllNK p).mulVecLin ≤ (ambientNK p).map front := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨_, ?_, recoverFrontNK p j⟩
    apply (U_NK p).smul_mem
    rw [U_NK, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have rise : range (maskW_NK p).mulVecLin < range (wAllNK p).mulVecLin := by
    have zero : range (maskW_NK p).mulVecLin ≤ ker (proj (4 : Fin 92) : V F 92 →ₗ[F] F) := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact zeroWeightNK p k
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply lt_of_le_not_ge
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨spareIndex j, rfl⟩
    · intro le
      rw [Matrix.range_mulVecLin] at zero
      have bad : W_NK p 4 (maskIndex 0 0) = 0 :=
        zero (le (Submodule.subset_span ⟨(64 : Fin 1024), rfl⟩))
      rw [W_NK_eq_W_of_ne_zero p 4 _ (by decide)] at bad
      have bad' := (onMask p 0 0).symm.trans bad
      rw [Fin.val_zero, pow_zero] at bad'
      exact one_ne_zero bad'
  apply top_unique
  apply le_trans _ m
  refine (Submodule.eq_of_le_of_finrank_le le_top ?_).symm.le
  have := Submodule.finrank_lt_finrank_of_lt rise
  change 91 ≤ finrank F (range (maskW_NK p).mulVecLin) at h
  simpa [V] using Nat.succ_le_of_lt (lt_of_le_of_lt h this)

theorem surjNK (h : 209 ≤ (helperMatrixNK p).rank) (d : 91 ≤ (maskW_NK p).rank) :
    Function.Surjective (observeNK p) := by
  rintro ⟨a, b⟩
  obtain ⟨x, hx, rfl⟩ := (show a ∈ (ambientNK p).map front by rw [frontOntoNK p d]; trivial)
  obtain ⟨z, hz, hv⟩ := extraNK p h (fun i => unpack (0, (b - tail p x) i))
  refine ⟨⟨x + z.val, (ambientNK p).add_mem hx z.property⟩, Prod.ext ?_ ?_⟩
  · change front (x + z.val) = front x
    rw [map_add]
    have eq : front z.val = 0 := by
      funext i
      change im (read i.val z.val) = 0
      rw [hz, map_zero]
    rw [eq, add_zero]
  · change tail p (x + z.val) = b
    rw [map_add]
    have eq : tail p z.val = b - tail p x := by
      funext i
      change im (projectNK p z (ix i)) = _
      rw [hv, imPair]
    rw [eq, add_sub_cancel]

theorem assembledNK (j : Fin 1024) :
    assemble ((allMaskNK p).col j) = (unrestrictedNK p).col j := by
  funext i
  by_cases h : i.val < 92
  · simp only [assemble, pi_apply, dif_pos h, smulRight_apply, proj_apply, Matrix.col_apply,
      allMaskNK, unrestrictedNK, if_pos h, Algebra.smul_def, mul_one]
  · simp only [assemble, pi_apply, dif_neg h, comp_apply, LinearMap.prod_apply, Function.prod,
      proj_apply, Matrix.col_apply, allMaskNK, unrestrictedNK, if_neg h,
      if_neg (show ¬ 92 + 2 * (i.val - 92) < 92 by omega),
      if_neg (show ¬ 93 + 2 * (i.val - 92) < 92 by omega),
      show (92 + 2 * (i.val - 92) - 92) / 2 = (i.val - 92) by omega,
      show (93 + 2 * (i.val - 92) - 92) / 2 = (i.val - 92) by omega,
      show (92 + 2 * (i.val - 92)) % 2 = 0 by omega,
      show (93 + 2 * (i.val - 92)) % 2 = 1 by omega]
    exact recover _

theorem insideNK : (spaceNK p).map assemble ≤ ambientNK p := by
  rw [spaceNK, Matrix.range_mulVecLin, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  rw [assembledNK]
  change _ ∈ U_NK p
  rw [U_NK, Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨j, rfl⟩

theorem coeffNK (j : Fin 1024) (i : Fin 6) :
    im (read (keep p (ix i).val) ((unrestrictedNK p).col j)) = 0 := by
  let k := (ix i).val
  have rng : 198 ≤ k ∧ k < 204 := by simp only [k, ix]; omega
  let d := if k < 202 then k - 198 else k - 197
  have eq : keep p k = C d := by
    unfold keep
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rng.2]
  rw [eq, cEntryNK _ _ _ (by unfold d; split <;> omega)]
  unfold tap
  split
  · unfold w₀NK dualWeight_NK
    rw [← map_ofNat (algebraMap F G) 4, ← map_div₀, imZero]
  · exact map_zero _

theorem realNK : (spaceNK p).map assemble ≤ ker (front.prod (tail p)) := by
  rw [spaceNK, Matrix.range_mulVecLin, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  rw [assembledNK]
  apply mem_ker.mpr
  refine Prod.ext (funext fun i => ?_) (funext (coeffNK p j))
  change im (read i.val ((unrestrictedNK p).col j)) = 0
  rw [lowNK _ _ _ i.isLt, imZero]

theorem upperNK (h : 209 ≤ (helperMatrixNK p).rank) (d : 91 ≤ (maskW_NK p).rank) :
    (allMaskNK p).rank ≤ 320 := by
  let f : spaceNK p →ₗ[F] ambientNK p :=
    (assemble.domRestrict (spaceNK p)).codRestrict _ fun x => insideNK p ⟨_, x.property, rfl⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (inject (congrArg Subtype.val eq))
  have sub : range f ≤ ker (observeNK p) := by
    rintro _ ⟨x, rfl⟩
    exact realNK p ⟨_, x.property, rfl⟩
  have a := Submodule.finrank_mono sub
  rw [finrank_range_of_inj inj] at a
  have size := finrank_range_add_finrank_ker (observeNK p)
  rw [range_eq_top.mpr (surjNK p h d), finrank_top, Module.finrank_prod] at size
  have dim : finrank F (ambientNK p) ≤ 418 := by
    change finrank F (U_NK p) ≤ _
    rw [← finrank_mul_finrank F G, extension]
    exact Nat.mul_le_mul_left 2 (unrestrictedUpperNK p)
  simp only [V, finrank_pi, Fintype.card_fin] at size
  change finrank F (spaceNK p) ≤ _
  have bound : 92 + 6 + finrank F (spaceNK p) ≤ 418 :=
    (Nat.add_le_add_left a _).trans (size.le.trans dim)
  omega

theorem upperFromFrontNK (d : 91 ≤ (maskW_NK p).rank) :
    (allMaskNK p).rank ≤ 320 := by
  let a := front.domRestrict (ambientNK p)
  have ontoA : Function.Surjective a := by
    intro b
    obtain ⟨x, hx, h⟩ := (show b ∈ (ambientNK p).map front by rw [frontOntoNK p d]; trivial)
    exact ⟨⟨x, hx⟩, h⟩
  obtain ⟨s, hs⟩ := a.exists_rightInverse_of_surjective (range_eq_top.mpr ontoA)
  let f : spaceNK p →ₗ[F] ambientNK p :=
    (assemble.domRestrict (spaceNK p)).codRestrict _ fun x => insideNK p ⟨_, x.property, rfl⟩
  let mix := f.coprod s
  let pr := (projectNK p).restrictScalars F
  let re := (LinearMap.fst F F F).comp pairEquiv.symm.toLinearMap
  let early : Fin 203 → Fin 209 := fun i =>
    ⟨if i.val < 198 then i.val else i.val + 6, by split <;> omega⟩
  let keepEarly : ambientNK p →ₗ[F] V G 203 :=
    LinearMap.pi fun i => (LinearMap.proj (early i)).comp pr
  let keepReal : ambientNK p →ₗ[F] V F 6 :=
    LinearMap.pi fun i => re.comp ((LinearMap.proj (ix i)).comp pr)
  let packed := (keepEarly.prod keepReal).comp mix
  have inj : Function.Injective packed := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, b⟩ hz
    let y := mix (x, b)
    have low : keepEarly y = 0 := congrArg Prod.fst hz
    have high : keepReal y = 0 := congrArg Prod.snd hz
    have zero (k : Fin 209) (hk : k.val < 198) : projectNK p y k = 0 := by
      have e : early ⟨k.val, by omega⟩ = k := Fin.ext (ite_eq_left hk)
      rw [← e]
      exact congrFun low _
    have fy : a y = 0 := by
      funext i
      change im (read i.val y.val) = 0
      rw [lowZeroNK zero, map_zero]
    have obs : (front.prod (tail p)) (assemble x.val) = 0 :=
      realNK p ⟨_, x.property, rfl⟩
    have fx : a (f x) = 0 := congrArg Prod.fst obs
    have sb : a (s b) = b := LinearMap.congr_fun hs b
    change a (f x + s b) = 0 at fy
    rw [map_add, fx, sb, zero_add] at fy
    have ye : y = f x := by
      change f x + s b = _
      rw [fy, map_zero, add_zero]
    have ty : tail p y.val = 0 := by
      rw [ye]
      exact congrArg Prod.snd obs
    have yz : y = 0 := by
      apply injectiveNK p
      refine Eq.trans ?_ (map_zero (projectNK p)).symm
      funext k
      by_cases h : k.val < 198
      · exact zero k h
      by_cases h' : k.val < 204
      · let i : Fin 6 := ⟨k.val - 198, by omega⟩
        have e : ix i = k := Fin.ext (by simp only [ix, i]; omega)
        rw [← e]
        apply pairEquiv.symm.injective
        refine Eq.trans ?_ (map_zero pairEquiv.symm).symm
        exact Prod.ext (congrFun high i) (congrFun ty i)
      · let i : Fin 203 := ⟨k.val - 6, by omega⟩
        have e : early i = k := Fin.ext (by simp only [early, i]; split <;> omega)
        rw [← e]
        exact congrFun low i
    have eq : assemble x.val = 0 := congrArg Subtype.val (ye.symm.trans yz)
    exact Prod.ext (Subtype.ext (inject (eq.trans (map_zero assemble).symm))) fy
  have dim := Submodule.finrank_le (range packed)
  rw [finrank_range_of_inj inj, Module.finrank_prod, Module.finrank_prod] at dim
  have dg : finrank F (V G 203) = 406 := by
    rw [← finrank_mul_finrank F G, extension, finrank_pi, Fintype.card_fin]
  rw [dg, finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_fin] at dim
  change finrank F (spaceNK p) ≤ 320
  omega

theorem mask_sub_nk : range (directMatrixNK p).mulVecLin ≤ range (allMaskNK p).mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨spareIndex j, rfl⟩

theorem mask_zero_nk : range (directMatrixNK p).mulVecLin ≤ ker T := by
  rw [Matrix.range_mulVecLin, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  change W_NK p 4 (spareIndex j) = 0
  exact zeroWeightNK p j

theorem mask_unit_nk : ∃ y ∈ range (allMaskNK p).mulVecLin, T y ≠ 0 := by
  refine ⟨(allMaskNK p).col 64, ?_, ?_⟩
  · rw [Matrix.range_mulVecLin]; exact Submodule.subset_span ⟨64, rfl⟩
  · change W_NK p 4 64 ≠ 0
    rw [W_NK_eq_W_of_ne_zero p 4 _ (by decide)]
    have h64 : (64 : ℕ) = maskIndex (0 : Fin 10) (0 : Fin 28) := rfl
    rw [h64, onMask p 0 0, Fin.val_zero, pow_zero]
    exact one_ne_zero

theorem mask_strict_nk :
    (directMatrixNK p).rank < (allMaskNK p).rank := by
  obtain ⟨y, hy, ht⟩ := mask_unit_nk p
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (mask_sub_nk p) fun le => ht (mask_zero_nk p (le hy))

theorem dimensionsNK (h : 209 ≤ (helperMatrixNK p).rank) (d : 91 ≤ (maskW_NK p).rank)
    (m : Minor (directMatrixNK p) 319) :
    (directMatrixNK p).rank = 319 ∧ (allMaskNK p).rank = 320 ∧
      spaceNK p ⊓ ker T = range (directMatrixNK p).mulVecLin := by
  have lo := lower _ m
  have hi := upperNK p h d
  have rise := mask_strict_nk p
  refine ⟨by omega, by omega, ?_⟩
  have hle : range (directMatrixNK p).mulVecLin ≤ spaceNK p ⊓ ker T :=
    le_inf (mask_sub_nk p) (mask_zero_nk p)
  have hlt : spaceNK p ⊓ ker T < spaceNK p := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    obtain ⟨y, hy, ht⟩ := mask_unit_nk p
    change y ∈ spaceNK p at hy
    rw [← heq] at hy
    exact ht hy.2
  have hfinlt : finrank F (spaceNK p ⊓ ker T : Submodule F (Fin 416 → F)) < (allMaskNK p).rank :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfinle : (directMatrixNK p).rank ≤ finrank F (spaceNK p ⊓ ker T : Submodule F (Fin 416 → F)) :=
    Submodule.finrank_mono hle
  exact (Submodule.eq_of_le_of_finrank_eq hle (by change (directMatrixNK p).rank = _; omega)).symm

theorem agreeNK (k : Fin 3072) (hk : 2048 ≤ k.val) :
    record p ((jointMatrixNK p).col k) = convertMask p ((allMaskNK p).col (withinCol k)) := by
  have group : groupOf k = 2 := Fin.ext (show k.val / 1024 = 2 by omega)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change collapse p _ = p.g 2 • assemble _
    rw [collapsedNK, group, assembledNK]
  · funext i
    change third ((jointMatrixNK p).col k) i = allMaskNK p ⟨i.val, by omega⟩ (withinCol k)
    rw [thirdColNK, if_pos hk, allMaskNK, if_pos i.isLt]
    rfl
  · change terminal ((jointMatrixNK p).col k) = allMaskNK p 4 (withinCol k)
    rw [terminal_entry_nk, if_pos hk]
    rfl

theorem selectImageNK :
    (range (blocksNK p).selected).map (record p) ≤ (spaceNK p).map (convertMask p) := by
  change (range (restrictColsNK p maskCol).mulVecLin).map _ ≤ _
  rw [Matrix.range_mulVecLin, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨_, ?_, (agreeNK p (maskCol j) (by simp [maskCol])).symm⟩
  rw [spaceNK, Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨_, rfl⟩

theorem spareImageNK :
    (range (directMatrixNK p).mulVecLin).map (convertMask p) ≤ (spareDNK (blocksNK p)).map (record p) := by
  rw [Matrix.range_mulVecLin, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  let k : Fin 2362 := ⟨1618 + j.val, by omega⟩
  have ek : (spareColNK k).val = 2048 + (spareIndex j).val := by
    simp only [k, spareColNK, dif_neg (show ¬ 1618 + j.val < 1618 by omega), Nat.add_sub_cancel_left]
  have z : Pi.single k (1 : F) ∈ ker helpersNK := by
    funext i
    change (Pi.single k (1 : F) : V F 2362) ⟨i.val, by omega⟩ = 0
    apply Pi.single_eq_of_ne
    intro e
    have t : i.val = 1618 + j.val := congrArg Fin.val e
    omega
  refine ⟨(jointMatrixNK p).col (spareColNK k), ⟨⟨_, z⟩, ?_⟩, ?_⟩
  · simp only [domRestrict_apply, blocksNK, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  · rw [agreeNK _ _ (by omega), show withinCol (spareColNK k) = spareIndex j by
      apply Fin.ext; simp only [withinCol, ek]; omega]
    rfl

/-- **Main structural characterization of `fourNK`**: under surjective `basisPair p`,
having minors of ranks `209`, `91`, and `319` in `helperMatrixNK`, `maskW_NK`, and
`directMatrixNK` implies `fourNK (blocksNK p)` (and hence `(blocksNK p).Pass` and `sectionDNK`). -/
theorem enoughNK (onto : Function.Surjective (basisPair p))
    (h : 209 ≤ (helperMatrixNK p).rank) (d : 91 ≤ (maskW_NK p).rank)
    (m : Minor (directMatrixNK p) 319) :
    fourNK (blocksNK p) := by
  have hint := rankIntervalNK p onto h d
  have hrand : finrank F (range (blocksNK p).whole) = finrank F (range (blocksNK p).random) := by
    have sub : range (blocksNK p).random ≤ range (blocksNK p).whole := by
      rw [BlocksNK.whole, range_coprod]; exact le_sup_left
    have hle := Submodule.finrank_mono sub
    have hcap := (Submodule.finrank_mono (whole_sub_nk p)).trans hint.2.1
    have hrise := joint_strict_nk p
    have hlo := hint.1
    omega
  refine ⟨?_, hrand⟩
  have zero : spareDNK (blocksNK p) ≤ ker terminal := (spareDNK_sub _).trans (spare_zero_nk p)
  have eq : allDNK (blocksNK p) ⊓ ker terminal = spareDNK (blocksNK p) := by
    apply le_antisymm _ (le_inf le_sup_left zero)
    rintro x ⟨hx, tx⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    have tv : terminal v = 0 := by
      change terminal (u + v) = 0 at tx
      rwa [map_add, show terminal u = 0 from zero hu, zero_add] at tx
    obtain ⟨b, hb, eb⟩ := selectImageNK p (show record p v ∈ (range (blocksNK p).selected).map (record p)
      from ⟨v, hv, rfl⟩)
    have tb : T b = 0 := (show T b = terminal v from congrArg Prod.snd eb).trans tv
    have mem : b ∈ range (directMatrixNK p).mulVecLin := by
      rw [← (dimensionsNK p h d m).2.2]
      exact ⟨hb, tb⟩
    obtain ⟨w, hw, ew⟩ := spareImageNK p
      (show record p v ∈ (range (directMatrixNK p).mulVecLin).map (convertMask p) from ⟨b, mem, eb⟩)
    have vw : w = v := faithful p onto (congrArg Prod.fst ew)
    exact (spareDNK (blocksNK p)).add_mem hu (vw ▸ hw)
  let t := terminal.domRestrict (allDNK (blocksNK p))
  obtain ⟨z, _, one⟩ := constant_unit_nk p
  have sur : Function.Surjective t := by
    intro a
    let x : allDNK (blocksNK p) := ⟨_, Submodule.mem_sup_right (mem_range_self (blocksNK p).selected z)⟩
    exact ⟨a • x, by rw [map_smul, show t x = 1 from one, smul_eq_mul, mul_one]⟩
  have dim := finrank_range_add_finrank_ker t
  rw [range_eq_top.mpr sur, finrank_top, finrank_self] at dim
  have idim := finrank_range_of_inj (f := (allDNK (blocksNK p)).subtype.domRestrict (ker t))
    (fun _ _ e => Subtype.ext (Subtype.ext e))
  have image : range ((allDNK (blocksNK p)).subtype.domRestrict (ker t)) = spareDNK (blocksNK p) := by
    rw [← eq]
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact ⟨y.val.property, y.property⟩,
      fun hx => ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩⟩
  rw [image] at idim
  exact dim.symm.trans (by rw [idim, add_comm])

end DOnlyNK

#print axioms unrestrictedUpperNK
#print axioms helperUpperNK
#print axioms maskUpperNK
#print axioms exactRanksNK
#print axioms rankIntervalNK
#print axioms upperNK
#print axioms upperFromFrontNK
#print axioms dimensionsNK
#print axioms enoughNK

end V2.NKWallet.Mask.RankUpper
