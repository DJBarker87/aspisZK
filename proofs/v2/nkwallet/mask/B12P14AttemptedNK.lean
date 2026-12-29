import nkwallet.mask.B12P14RealArithNK
import B12P14Attempted

/-!
# NK Attempt-Indexed Balanced Masking and Simulator Bridge (`B12P14AttemptedNK`)

Ports `B12P14Attempted.lean` and `Priv3/Priv/P8/{Offset,Batch}.lean` to the `V2-PIN-8` /
`NKSPLIT` layout (`809` inactive rows, `215` active rows, `139` copy links, `fourNK`, `blocksNK`,
`sectionDNK`, `check12NK`).

Provides:
1. `ColumnsNK.membershipNK` and `ColumnsNK.offset12NK`: every NK-balanced base trace (`normalNK`)
   lies in `range ((full p).comp freeMapNK)` whenever `ColumnsNK.passesNK p` holds.
2. `displacementNK`, `activeBalancedNK`, `offsetLawNK`, and `absorbNK`: every batch and `430`-entry
   active helper displacement lies in `range (openingsNK p)` whenever `basisPair p` is surjective
   and `fourNK (blocksNK p)` holds.
3. `passing_view_nk` and `tape_bound_nk`: exact witness-independent simulation on any point `p`
   passing `check12NK`, proved directly from `fourNK (blocksNK p)`, `absorbNK`, `fullResponseNK`
   (via `sectionDNK`), and `V2.ZK5.simulate` (with explicit `ChangesNK` shift witness).
4. `coeffRelationNK s D := reindex (baseNK s D)`, `toCoeffTraceNK`, `CoeffFamilyNK`.
5. Attempt-indexed `observe8NK`, `raw8NK`, `hashed8NK`, `observation8NK`, `schedule8NK`,
   `stopped8NK`, `projected8NK`, `report8NK`, `conditional8NK`, `masked8NK`, and `realFamilyNK`
   (tape-independence of `realFixedNK` on non-challenge transcript slots).
-/

noncomputable section
namespace V2.NKWallet.Mask.AttemptedNK

open PMF LinearMap Module Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete V2.ZK5.Honest
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.RankUpper V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-! ## 1. NK column-span membership (`ColumnsNK.membershipNK`, `ColumnsNK.offset12NK`) -/

section ColumnsMembershipNK
attribute [local irreducible] baseEntry freeMapNK column W_NK L_NK
variable (p : Points)

theorem everyNK (j : Fin 1024) : ColumnsNK.adjust p j ∈ ColumnsNK.span p := by
  by_cases last : j = Fin.last 1023
  · rw [last, ColumnsNK.adjust, Fin.val_last,
      ite_eq_left (show inactiveBoolNK 1023 = true from inactiveNK_1023), sub_self]
    exact Submodule.zero_mem _
  have ne : swapDigits j ≠ Fin.last 1023 := fun eq =>
    last (involution.injective (eq.trans (show Fin.last 1023 = swapDigits (Fin.last 1023) from rfl)))
  have h : (swapDigits j).val < 1023 := by
    have := mt Fin.ext ne
    simp only [Fin.val_last] at this
    omega
  exact Submodule.subset_span ⟨_, h, congrArg (ColumnsNK.adjust p) (congrArg Fin.val (involution j)).symm⟩

theorem balancedImageNK (a : IOP.Witness M) (ha : normalNK a) (c : Fin 27) :
    V2.ZK5.Concrete.full p a c ∈ ColumnsNK.span p := by
  let s (j : Fin 1024) := a c (number.symm j)
  have h : (∑ j : Fin 1024, if inactiveBoolNK j then s j else 0) = 0 := by
    have z := congrFun ha c
    simpa only [s, V2.ZK5.Concrete.observe, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
      Pi.zero_apply, ite_mul, one_mul, zero_mul] using z
  have eq : V2.ZK5.Concrete.full p a c = ∑ j : Fin 1024, s j • ColumnsNK.adjust p j := by
    have adj (j : Fin 1024) : s j • ColumnsNK.adjust p j =
        s j • ColumnsNK.raw p j - (if inactiveBoolNK j then s j else 0) • ColumnsNK.raw p 1023 := by
      simp only [ColumnsNK.adjust, smul_sub, smul_ite, smul_zero, ite_smul, zero_smul]
    simp only [adj, Finset.sum_sub_distrib, ← Finset.sum_smul, h, zero_smul, sub_zero]
    funext i
    simp only [V2.ZK5.Concrete.full, V2.ZK5.Concrete.observe, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ColumnsNK.raw, s, mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (everyNK p j)

theorem freeCellNK (c : Fin 27) (r : ℕ) (hr : r < 1023)
    (h : 27 - width (r / 16) (r % 16) ≤ c.val) :
    ∃ x : Free, col x = c ∧ (coeff x).val = V2.ZK5.Concrete.row r := by
  let b : Fin 64 := ⟨r / 16, by omega⟩
  let i : Fin 16 := ⟨r % 16, by omega⟩
  have lt : c.val - (27 - width b i) < width b i := by
    have := widthCap b i
    change 27 - width b i ≤ c.val at h
    omega
  refine ⟨⟨(b, i), ⟨_, lt⟩⟩, Fin.ext ?_, ?_⟩
  · exact Nat.add_sub_of_le h
  · have eq : finProdFinEquiv (b, i) = (⟨r, by omega⟩ : Fin 1024) := by
      apply Fin.ext
      change r % 16 + 16 * (r / 16) = r
      omega
    rw [coeff, eq]; rfl

theorem basisFreeNK (x : Free) : freeMapNK (Pi.single (source x) 1) = dirNK x := by
  unfold freeMapNK
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single x]
  · simp [Pi.single_eq_same]
  · intro y _ hne
    have hns : source y ≠ source x := fun h => hne (source.injective h)
    simp [Pi.single_eq_of_ne hns]
  · intro h; exact absurd (Finset.mem_univ x) h

def observationsNK : Submodule M (V2.ZK5.Base M) :=
  LinearMap.range ((V2.ZK5.Concrete.full p).comp freeMapNK)

theorem generatorNK (c : Fin 27) (r : ℕ) (hr : r < 1023)
    (h : 27 - width (r / 16) (r % 16) ≤ c.val) :
    Pi.single c (ColumnsNK.adjust p (V2.ZK5.Concrete.row r)) ∈ observationsNK p := by
  obtain ⟨x, hc, hk⟩ := freeCellNK c r hr h
  refine ⟨Pi.single (source x) 1, ?_⟩
  rw [LinearMap.comp_apply, basisFreeNK, dirNK, hc]
  funext d i
  simp only [V2.ZK5.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sub, V2.ZK5.Concrete.observed, hk]
  by_cases he : d = c
  · subst d
    rw [Pi.single_eq_same, ite_eq_left rfl]
    unfold ColumnsNK.adjust
    split <;> simp [V2.ZK5.Concrete.observed, ColumnsNK.raw]
  · rw [Pi.single_eq_of_ne he, ite_eq_right he]
    split <;> simp [V2.ZK5.Concrete.observed, he]

/-- Every NK-balanced base witness (`normalNK a`) lies in the range of `(full p).comp freeMapNK`
whenever `ColumnsNK.passes p` holds. -/
theorem membershipNK (ok : ColumnsNK.passes p) (a : IOP.Witness M) (ha : normalNK a) :
    V2.ZK5.Concrete.full p a ∈ observationsNK p := by
  have each (c : Fin 27) : Pi.single c (V2.ZK5.Concrete.full p a c) ∈ observationsNK p := by
    have le : ColumnsNK.allowed p c ≤ ColumnsNK.span p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, h, _, rfl⟩
      exact Submodule.subset_span ⟨_, h, rfl⟩
    have eq := Submodule.eq_of_le_of_finrank_eq le (ok c)
    have inc : ColumnsNK.allowed p c ≤ (observationsNK p).comap (LinearMap.single M _ c) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, h, hr, rfl⟩
      exact generatorNK p c r h hr
    rw [eq] at inc
    exact inc (balancedImageNK p a ha c)
  have total := (observationsNK p).sum_mem (t := Finset.univ) fun c _ => each c
  simpa only [Finset.univ_sum_single] using total

/-- On any `PoolNK` point `p`, if either the `freeMapNK` base image has full rank or
`ColumnsNK.passes p` holds, then `full p a` lies in `range ((full p).comp freeMapNK)`. -/
theorem offset12NK (p : Points)
    (h : finrank M (observationsNK p) = finrank M (LinearMap.range (V2.ZK5.Concrete.full p)) ∨
      ColumnsNK.passes p)
    (a : IOP.Witness M) (ha : normalNK a) :
    V2.ZK5.Concrete.full p a ∈ observationsNK p := by
  rcases h with hfull | hcols
  · have sub : observationsNK p ≤ LinearMap.range (V2.ZK5.Concrete.full p) :=
      fun _ ⟨x, hx⟩ => ⟨freeMapNK x, hx⟩
    rw [Submodule.eq_of_le_of_finrank_eq sub hfull]
    exact ⟨a, rfl⟩
  · exact membershipNK p hcols a ha

end ColumnsMembershipNK

/-! ## 2. NK batch & active-helper displacement (`displacementNK`, `offsetLawNK`, `absorbNK`) -/

section OffsetNK
attribute [local irreducible] column W_NK L_NK
variable (p : Points)

def bothNK : JointSpace →ₗ[F] (V G 254 × V F 92) := (collapse p).prod third

private theorem memberNK {f : ℕ → Bool} {n j : ℕ}
    (hsize : ((List.range 1024).filter f).length = n) (hj : j < 1024) (hf : f j = true) :
    ∃ k : Fin n, column f k.val = j := by
  have hmem : j ∈ (List.range 1024).filter f :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, hf⟩
  obtain ⟨k, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨k, hsize ▸ hlt⟩, ?_⟩
  unfold column
  rw [List.getElem?_eq_getElem hlt]
  exact hget

theorem wholeColNK (j : Fin 1024) (b : Fin 3) (h : b.val < 2) :
    (p.g b • (unrestrictedNK p).col j, (0 : V F 92)) ∈
      (LinearMap.range (blocksNK p).whole).map (bothNK p) := by
  let k : Fin 3072 := ⟨1024 * b.val + j.val, by omega⟩
  refine ⟨(jointMatrixNK p).col k, ?_, ?_⟩
  · rw [BlocksNK.whole, BlocksNK.random, range_coprod, range_coprod]
    by_cases ok : inactiveBoolNK j.val = true
    · obtain ⟨i, eq⟩ := memberNK inactiveCountNK j.isLt ok
      let q : Fin 2362 := ⟨809 * b.val + i.val, by omega⟩
      have e : spareColNK q = k := by
        apply Fin.ext
        simp only [k, q, spareColNK, dite_eq_left (show 809 * b.val + i.val < 1618 by omega),
          show (809 * b.val + i.val) % 809 = i.val by omega,
          show (809 * b.val + i.val) / 809 = b.val by omega, eq]
      rw [← e]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (spareEntryNK p q))
    · obtain ⟨i, eq⟩ := memberNK activeCountNK j.isLt (by simp [ok])
      let q : Fin 430 := ⟨215 * b.val + i.val, by omega⟩
      have e : activeColNK q = k := by
        apply Fin.ext
        simp only [k, q, activeColNK, show (215 * b.val + i.val) % 215 = i.val by omega,
          show (215 * b.val + i.val) / 215 = b.val by omega, eq]
      apply Submodule.mem_sup_right
      refine ⟨Pi.single q 1, ?_⟩
      change (restrictColsNK p activeColNK).mulVecLin _ = _
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, ← e]
      rfl
  · apply Prod.ext
    · change collapse p ((jointMatrixNK p).col k) = _
      rw [collapsedNK, show groupOf k = b from Fin.ext (by simp only [groupOf, k]; omega),
        show withinCol k = j from Fin.ext (by simp only [withinCol, k]; omega)]
    · funext i
      change third ((jointMatrixNK p).col k) i = 0
      rw [thirdColNK, ite_eq_right (by unfold k; simp only; omega)]

theorem liftFullNK (onto : Function.Surjective (basisPair p)) (q : V G 1024) :
    ((unrestrictedNK p).mulVecLin q, (0 : V F 92)) ∈
      (LinearMap.range (blocksNK p).whole).map (bothNK p) := by
  let R := (LinearMap.range (blocksNK p).whole).map (bothNK p)
  have mem (j : Fin 1024) : (q j • (unrestrictedNK p).col j, (0 : V F 92)) ∈ R := by
    obtain ⟨⟨a, b⟩, e⟩ := onto (q j)
    have m := R.add_mem (R.smul_mem a (wholeColNK p j 0 (by decide)))
      (R.smul_mem b (wholeColNK p j 1 (by decide)))
    rw [← e]
    change ((a • p.g 0 + b • p.g 1) • _, _) ∈ R
    rw [add_smul, smul_assoc, smul_assoc]
    simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using m
  have h := R.sum_mem (t := Finset.univ) (fun i _ => mem i)
  convert h using 1
  apply Prod.ext
  · funext i
    simp only [Prod.fst_sum, Finset.sum_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm]
  · simp [Prod.snd_sum]

def outputWNK (q : V G 1024) : V G 92 :=
  fun i => (unrestrictedNK p).mulVecLin q ⟨i.val, by omega⟩

def sectionWNK (w : V G 92) : V G 1024 := Function.invFun (outputWNK p) w
def residualNK (q : V G 1024) : V G 1024 := q - sectionWNK p (outputWNK p q)

theorem residualZeroNK (q : V G 1024) (i : Fin 92) : outputWNK p (residualNK p q) i = 0 := by
  have e : outputWNK p (sectionWNK p (outputWNK p q)) = outputWNK p q :=
    Function.invFun_eq ⟨q, rfl⟩
  have d := congrFun e i
  simp only [outputWNK, residualNK, map_sub, Pi.sub_apply] at d ⊢
  rw [d, sub_self]

def baseDeltaNK (q : V G 1024) : JointSpace := fun i =>
  if h : i.val < 276 then 0
  else coord field_tower.1.ne_zero ((unrestrictedNK p).mulVecLin (residualNK p q)
    ⟨92 + (i.val - 276) / 2, by omega⟩) (i.val % 2)

theorem deltaValueNK (q : V G 1024) :
    bothNK p (baseDeltaNK p q) = ((unrestrictedNK p).mulVecLin (residualNK p q), 0) := by
  apply Prod.ext
  · funext i
    change collapse p (baseDeltaNK p q) i = _
    by_cases h : i.val < 92
    · have z := residualZeroNK p q ⟨i.val, h⟩
      change (unrestrictedNK p).mulVecLin (residualNK p q) i = 0 at z
      simp only [collapse, pi_apply, dite_eq_left h, LinearMap.add_apply, smulRight_apply,
        V2.ZK5.Concrete.entry, proj_apply, baseDeltaNK, dite_eq_left (show i.val < 276 by omega),
        dite_eq_left (show 92 + i.val < 276 by omega),
        dite_eq_left (show 184 + i.val < 276 by omega), zero_smul, add_zero, z]
    · let n := i.val - 92
      have same : (⟨92 + n, by omega⟩ : Fin 254) = i := Fin.ext (by simp only; omega)
      simp only [collapse, pi_apply, dite_eq_right h, comp_apply, LinearMap.prod_apply,
        Function.prod, V2.ZK5.Concrete.entry, proj_apply, baseDeltaNK, ← show n = i.val - 92 from rfl,
        dite_eq_right (show ¬ 276 + 2 * n < 276 by omega),
        dite_eq_right (show ¬ 277 + 2 * n < 276 by omega),
        show (276 + 2 * n - 276) / 2 = n by omega, show (277 + 2 * n - 276) / 2 = n by omega,
        show (276 + 2 * n) % 2 = 0 by omega, show (277 + 2 * n) % 2 = 1 by omega, same,
        V2.ZK5.Concrete.recover]
  · funext i
    change baseDeltaNK p q ⟨184 + i.val, by omega⟩ = 0
    exact dite_eq_left (by simp only; omega)

theorem activeOnlyNK (j : Fin 215) :
    inactiveBoolNK (column (fun k => !inactiveBoolNK k) j.val) = false := by
  let u := (List.range 1024).filter (fun k => !inactiveBoolNK k)
  have lt : j.val < u.length := j.isLt.trans_eq activeCountNK.symm
  have e : column (fun k => !inactiveBoolNK k) j.val = u[j.val] := by
    unfold column
    rw [List.getElem?_eq_getElem lt]; rfl
  rw [e]
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp (List.getElem_mem lt : u[j.val] ∈ u)).2

theorem activeBalancedNK (a : V F 430) : balance ((blocksNK p).active a) = 0 := by
  suffices h : LinearMap.range (restrictColsNK p activeColNK).mulVecLin ≤ LinearMap.ker balance from
    h (mem_range_self _ a)
  rw [Matrix.range_mulVecLin, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  change balance ((jointMatrixNK p).col (activeColNK k)) = 0
  funext i
  change jointMatrixNK p ⟨92 * i.val, by omega⟩ (activeColNK k) = 0
  let j : Fin 215 := ⟨k.val % 215, by omega⟩
  have b := (column_spec (fun t => !inactiveBoolNK t) j.val).1
  have r : (activeColNK k).val % 1024 = column (fun t => !inactiveBoolNK t) j.val := by
    simp only [activeColNK, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt b
  simp only [jointMatrixNK, ite_eq_left (show 92 * i.val < 276 by omega), r,
    show 92 * i.val % 92 = 0 by omega, W_NK, ite_true, activeOnlyNK, Bool.false_eq_true,
    ite_false, ite_self]

/-- NK displacement combining the `baseDeltaNK` batch residual and the `430`-entry active helper block. -/
def displacementNK (q : V G 1024) (a : V F 430) : JointSpace :=
  baseDeltaNK p q + (blocksNK p).active a

/-- Every NK batch + active-helper displacement lies in `range (blocksNK p).whole` and is balanced. -/
theorem offsetLawNK (onto : Function.Surjective (basisPair p)) (q : V G 1024) (a : V F 430) :
    displacementNK p q a ∈ LinearMap.range (blocksNK p).whole ∧ balance (displacementNK p q a) = 0 := by
  obtain ⟨x, hx, eq⟩ := liftFullNK p onto (residualNK p q)
  have ident : x = baseDeltaNK p q := V2.ZK5.Concrete.faithful p onto (eq.trans (deltaValueNK p q).symm)
  rw [ident] at hx
  constructor
  · apply Submodule.add_mem _ hx
    rw [BlocksNK.whole, range_coprod]
    exact Submodule.mem_sup_right (mem_range_self _ a)
  · rw [displacementNK, map_add, activeBalancedNK, add_zero]
    funext i
    change baseDeltaNK p q ⟨92 * i.val, by omega⟩ = 0
    exact dite_eq_left (by simp only; omega)

/-- Under `fourNK (blocksNK p)`, any balanced vector in `range (blocksNK p).whole` is absorbed
into `range (openingsNK p)`. -/
theorem absorbNK (ok : fourNK (blocksNK p)) (b : JointSpace)
    (hb : b ∈ LinearMap.range (blocksNK p).whole) (hz : balance b = 0) :
    b ∈ LinearMap.range (openingsNK p) := by
  have sub : LinearMap.range (blocksNK p).random ≤ LinearMap.range (blocksNK p).whole := by
    rw [BlocksNK.whole, range_coprod]; exact le_sup_left
  have heq : LinearMap.range (blocksNK p).random = LinearMap.range (blocksNK p).whole :=
    Submodule.eq_of_le_of_finrank_eq sub ok.2.symm
  rw [← heq] at hb
  obtain ⟨u, hu⟩ := hb
  refine ⟨⟨u, ?_⟩, hu⟩
  change balance ((blocksNK p).random u) = 0
  rw [hu, hz]

end OffsetNK

/-! ## 3. Pure NK balanced-masking simulation (`passing_view_nk`, `tape_bound_nk`) -/

section TapeBoundNK
attribute [local irreducible] freeMapNK V2.ZK5.Concrete.full blocksNK

/-- **Certified NK passing-view simulation**: for any point `p` satisfying `fourNK (blocksNK p)`,
any balanced displacement `b ∈ range (blocksNK p).whole`, any fixed 139-link witness `fix`,
challenge `η`, and offset `c`, the real joint distribution `(openingsNK p u + b, maskBalNK p u +
η • slopeNK p s fix u + c)` under uniform `u : BalancedNK p` equals the witness-independent
distribution `(openingsNK p u, m)` under uniform `(u, m) : BalancedNK p × V F 270`. -/
theorem passing_view_nk {View : Type} (p : Points) (ok : fourNK (blocksNK p))
    (s : Statement) (fix : FixedNK) (η : F)
    (b : JointSpace) (hb : b ∈ LinearMap.range (blocksNK p).whole) (hz : balance b = 0)
    (c : V F 270) (finish : JointSpace × V F 270 → PMF View) :
    ((V2.ZK5.uniformOfFintype (BalancedNK p)).map fun u =>
        (openingsNK p u + b, (maskBalNK p + η • slopeNK p s fix) u + c)).bind finish =
    ((V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        (V2.ZK5.uniformOfFintype (V F 270)).map fun m =>
          (openingsNK p u, m)).bind finish := by
  obtain ⟨D, hOpen, _, _, hId⟩ := fullResponseNK p s fix η ok
  apply congrArg (fun q : PMF (JointSpace × V F 270) => q.bind finish)
  refine V2.ZK5.simulate (openingsNK p) (maskBalNK p + η • slopeNK p s fix) b c
    (absorbNK p ok b hb hz) ?_
  intro z
  exact ⟨D z, hOpen z, LinearMap.congr_fun hId z⟩

/-- **Certified NK single-attempt tape simulation (`tape_bound_nk`)**: combines base-trace
offset absorption (`observationsNK p`), active-helper / batch absorption (`offsetLawNK` +
`absorbNK`), and 139-link terminal masking (`fullResponseNK` / `sectionDNK`) into an exact
distributional equality between real and witness-independent simulated openings. -/
theorem tape_bound_nk {View : Type} (p : Points)
    (hBase : finrank M (observationsNK p) = finrank M (LinearMap.range (V2.ZK5.Concrete.full p)) ∨
      ColumnsNK.passes p)
    (onto : Function.Surjective (basisPair p))
    (ok : fourNK (blocksNK p))
    (s : Statement) (a : IOP.Witness M) (ha : normalNK a)
    (fixOf : V M 8246 → FixedNK) (η : F) (constOf : V M 8246 → V F 270)
    (finish : V2.ZK5.Base M → JointSpace × V F 270 → PMF View) :
    ((V2.ZK5.uniformOfFintype (V M 8246)).bind fun x =>
      (V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        let fix := fixOf x
        finish (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p a)
          (openingsNK p u + displacementNK p fix.batch fix.active,
           (maskBalNK p + η • slopeNK p s fix) u + constOf x)) =
    ((V2.ZK5.uniformOfFintype (V M 8246)).bind fun x =>
      (V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        (V2.ZK5.uniformOfFintype (V F 270)).bind fun m =>
          finish (V2.ZK5.Concrete.full p (freeMapNK x)) (openingsNK p u, m)) := by
  have hInner (x : V M 8246) :
      ((V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        let fix := fixOf x
        finish (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p a)
          (openingsNK p u + displacementNK p fix.batch fix.active,
           (maskBalNK p + η • slopeNK p s fix) u + constOf x)) =
      ((V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        (V2.ZK5.uniformOfFintype (V F 270)).bind fun m =>
          finish (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p a)
            (openingsNK p u, m)) := by
    let fix := fixOf x
    obtain ⟨hb, hz⟩ := offsetLawNK p onto fix.batch fix.active
    have pv := passing_view_nk p ok s fix η (displacementNK p fix.batch fix.active) hb hz
      (constOf x) (finish (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p a))
    simp only [PMF.bind_map, PMF.bind_bind] at pv
    exact pv
  have hStep1 :
      ((V2.ZK5.uniformOfFintype (V M 8246)).bind fun x =>
        (V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
          let fix := fixOf x
          finish (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p a)
            (openingsNK p u + displacementNK p fix.batch fix.active,
             (maskBalNK p + η • slopeNK p s fix) u + constOf x)) =
      ((V2.ZK5.uniformOfFintype (V M 8246)).bind fun x =>
        (V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
          (V2.ZK5.uniformOfFintype (V F 270)).bind fun m =>
            finish (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p a)
              (openingsNK p u, m)) :=
    congrArg (PMF.bind _) (funext hInner)
  rw [hStep1]
  have hmem : V2.ZK5.Concrete.full p a ∈ LinearMap.range ((V2.ZK5.Concrete.full p).comp freeMapNK) := by
    have h := offset12NK p hBase a ha
    unfold observationsNK at h
    exact h
  have hShift :
      (V2.ZK5.uniformOfFintype (V M 8246)).map
          (fun x => ((V2.ZK5.Concrete.full p).comp freeMapNK) x + V2.ZK5.Concrete.full p a) =
      (V2.ZK5.uniformOfFintype (V M 8246)).map ((V2.ZK5.Concrete.full p).comp freeMapNK) := by
    simpa only [add_zero, sub_zero] using
      V2.ZK5.shift ((V2.ZK5.Concrete.full p).comp freeMapNK) (V2.ZK5.Concrete.full p a) 0
        (by simpa only [sub_zero] using hmem)
  let cont : V2.ZK5.Base M → PMF View := fun base =>
    (V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
      (V2.ZK5.uniformOfFintype (V F 270)).bind fun m =>
        finish base (openingsNK p u, m)
  have hBind := congrArg (fun q => q.bind cont) hShift
  simp only [PMF.bind_map, LinearMap.comp_apply, cont] at hBind
  exact hBind

end TapeBoundNK

/-! ## 4. Coefficient-order NK relation (`coeffRelationNK`) and attempt-indexed `observe8NK` / `report8NK` -/

/-- Convert `V2.ZK5.Honest.Reason` to `V2.ZK3.Honest.Reason` so `check12NK` plugs directly into
the `V2.ZK3` campaign retry / renderer / transcript types. -/
def reason3of5 : V2.ZK5.Honest.Reason → V2.ZK3.Honest.Reason
  | .circle => .circle
  | .trace => .trace
  | .joint => .joint

/-- NK rank-guard `check12NK` with `V2.ZK3.Honest.Reason` failure tags (`809` inactive / `215`
active rows, `fourNK`, `ColumnsNK.passes`). -/
def check12NK3 (e : Fin orderF ≃ F) (node : Line₁ → M) (a : PoolNK) :
    V2.ZK3.Honest.Reason ⊕ Option PoolNK :=
  match check12NK e node a with
  | .inl r => .inl (reason3of5 r)
  | .inr opt => .inr opt

theorem check12NK3_some_iff (e : Fin orderF ≃ F) (node : Line₁ → M) (a i : PoolNK) :
    check12NK3 e node a = .inr (some i) ↔ check12NK e node a = .inr (some i) := by
  unfold check12NK3
  cases check12NK e node a with
  | inl r => simp
  | inr opt =>
    cases opt <;> simp

/-- Coefficient-order 139-link split-key payment relation: `a : IOP.Witness M` is indexed in
coefficient order, so `IOP.unpermute Payment.perm a` is in logical row order and satisfies
`baseNK s D`. -/
def coeffRelationNK (s : Statement) (D : Geometry M F G) : IOP.Relation M F :=
  V2.ZK3.Campaign.Seeded.Online.Wire.Attempted.reindex (baseNK s D)

attribute [local irreducible] baseNK in
def toCoeffTraceNK {s : Statement} {D : Geometry M F G}
    (v : ValidTrace (baseNK s D)) : ValidTrace (coeffRelationNK s D) :=
  ⟨V2.ZK3.Campaign.Seeded.Online.Wire.Attempted.coeffWitness v.1, by
    change IOP.Valid (baseNK s D)
      (IOP.unpermute Payment.perm (V2.ZK3.Campaign.Seeded.Online.Wire.Attempted.coeffWitness v.1))
    rw [V2.ZK3.Campaign.Seeded.Online.Wire.Attempted.coeffWitness,
      V2.ZK3.Campaign.Seeded.Online.Wire.Attempted.unpermute_perm_invol]
    exact v.2⟩

/-- Fixed per-attempt NK witness family indexed by valid coefficient-order trace, free draw, and rest. -/
abbrev CoeffFamilyNK (s : Statement) (D : Geometry M F G) :=
  ValidTrace (coeffRelationNK s D) → V M 8246 → V2.ZK5.Honest.Trial.Rest → FixedNK

/-- Per-attempt schedule-indexed NK family across all 8 retry attempts. -/
abbrev Family8NK (a : V2.ZK3.Campaign.Seeded.Online.Input) (D : Geometry M F G) :=
  V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Rest →
    Fin 8 → CoeffFamilyNK a.statement D

/-- Fixed non-mask constant part of the 139-link terminal polynomial coefficients. -/
def fixedPartNK (p : Points) (s : Statement) (fix : FixedNK) (η : F) : V F 270 :=
  V2.Sound.IOP.Payment.coefficients p.x
    (fun x => terminalAtNK s fix.z fix.theta fix.y fix.mu η x (openedAt fix.t x))

/-- Full 139-link message vector for balanced NK randomness `u : BalancedNK p`. -/
def messageNK (p : Points) (s : Statement) (fix : FixedNK) (η : F) (u : BalancedNK p) : V F 270 :=
  (maskBalNK p + η • slopeNK p s fix) u + fixedPartNK p s fix η

section Observe8NK
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded

variable {Z : Type} (e : Fin orderF ≃ F)
local notation "node5" => V2.ZK5.Honest.Trial.Domain.node
local notation "μPool" => V2.ZK3.uniformOfFintype PoolNK
local notation "gNK" => check12NK3 e node5

/-- Attempt-indexed deterministic NK observation over `n` sample bundles using `check12NK3`,
`freeMapNK`, `correctedNK`, `displacementNK`, `messageNK`. -/
def observe8NK (s : Statement) (D : Geometry M F G)
    (f : Fin 8 → CoeffFamilyNK s D) (v : ValidTrace (coeffRelationNK s D))
    (encode : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → Z)
    (error : List V2.ZK3.Honest.Reason → Bool → Z)
    (failure : List V2.ZK3.Honest.Reason → Z) :
    (n : ℕ) → (Fin n → Observer.Sample) → List V2.ZK3.Honest.Reason → Z
  | 0, _, rs => error rs false
  | n + 1, t, rs =>
    let fail := failure rs
    let a := t 0
    if a.1 1 = 0 then fail else if a.1 2 = 0 then fail else if a.1 3 = 0 then fail else
    let b := V2.ZK3.Hybrid.Lazy.Forest.tapes a.2.1
    Observer.readVec PrivateDraws.baseWord b.1 fail fun _ =>
    Observer.readVec PrivateDraws.baseWord b.2.1 fail fun x =>
    Observer.readVec (PrivateDraws.pairRead e) b.2.2 fail fun y =>
    match gNK a.2.2 with
    | .inl r => observe8NK s D f v encode error failure n (Fin.tail t) (rs ++ [r])
    | .inr none => error rs true
    | .inr (some i) =>
      let p := V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining i)
      let fix := f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining i)
      let u := correctedNK p (takeNK y)
      let η := V2.ZK5.Honest.value e 21 i.2
      encode rs i
        (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p v.1)
        (openingsNK p u + displacementNK p fix.batch fix.active,
         messageNK p s fix η u)

/-- NK raw-draw version after replacing hashed private words by uniform `V M 8246 × V F 3072`. -/
def raw8NK (s : Statement) (D : Geometry M F G)
    (f : Fin 8 → CoeffFamilyNK s D) (v : ValidTrace (coeffRelationNK s D))
    (encode : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → PMF Z)
    (error : List V2.ZK3.Honest.Reason → Bool → PMF Z)
    (failure : List V2.ZK3.Honest.Reason → PMF Z) :
    ℕ → List V2.ZK3.Honest.Reason → PMF Z
  | 0, rs => error rs false
  | n + 1, rs =>
    PrivateDraws.stage e radix (failure rs) fun x y =>
      PMF.bind μPool fun a => match gNK a with
      | .inl r => raw8NK s D f v encode error failure n (rs ++ [r])
      | .inr none => error rs true
      | .inr (some i) =>
        let p := V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining i)
        let fix := f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining i)
        let u := correctedNK p (takeNK y)
        let η := V2.ZK5.Honest.value e 21 i.2
        encode rs i
          (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p v.1)
          (openingsNK p u + displacementNK p fix.batch fix.active,
           messageNK p s fix η u)

/-- NK hashed-draw version before applying `PrivateDraws.fromLaw`. -/
def hashed8NK (s : Statement) (D : Geometry M F G)
    (f : Fin 8 → CoeffFamilyNK s D) (v : ValidTrace (coeffRelationNK s D))
    (encode : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → PMF Z)
    (error : List V2.ZK3.Honest.Reason → Bool → PMF Z)
    (failure : List V2.ZK3.Honest.Reason → PMF Z) :
    ℕ → List V2.ZK3.Honest.Reason → PMF Z
  | 0, rs => error rs false
  | n + 1, rs =>
    let fail := failure rs
    PrivateDraws.fixture radix fail
      (PrivateDraws.fixture radix fail
        (PrivateDraws.fixture radix fail
          (PrivateDraws.expanded e fail fun x y =>
            PMF.bind μPool fun a => match gNK a with
            | .inl r => hashed8NK s D f v encode error failure n (rs ++ [r])
            | .inr none => error rs true
            | .inr (some i) =>
              let p := V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining i)
              let fix := f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining i)
              let u := correctedNK p (takeNK y)
              let η := V2.ZK5.Honest.value e 21 i.2
              encode rs i
                (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p v.1)
                (openingsNK p u + displacementNK p fix.batch fix.active,
                 messageNK p s fix η u))))

/-- Witness-independent NK ideal terminal distribution for `check12NK3`. -/
def simulatedNK
    (encode : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → PMF Z)
    (error : List V2.ZK3.Honest.Reason → Bool → PMF Z)
    (rs : List V2.ZK3.Honest.Reason) : Option (Option PoolNK) → PMF Z
  | none => error rs false
  | some none => error rs true
  | some (some i) =>
    let p := V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining i)
    (V2.ZK5.uniformOfFintype (V M 8246)).bind fun x =>
      (V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        (V2.ZK5.uniformOfFintype (V F 270)).bind fun m =>
          encode rs i (V2.ZK5.Concrete.full p (freeMapNK x)) (openingsNK p u, m)

attribute [local irreducible] check12NK check12NK3 V2.ZK3.Hybrid.Lazy.Forest.tapes
  PrivateDraws.vector PrivateDraws.fromBlocks freeMapNK V2.ZK5.Concrete.full blocksNK
  V2.ZK5.Honest.Trial.pointsOf displacementNK openingsNK

theorem observation8NK (s : Statement) (D : Geometry M F G)
    (f : Fin 8 → CoeffFamilyNK s D) (v : ValidTrace (coeffRelationNK s D))
    (encode : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → Z)
    (error : List V2.ZK3.Honest.Reason → Bool → Z)
    (failure : List V2.ZK3.Honest.Reason → Z)
    (n : ℕ) (rs : List V2.ZK3.Honest.Reason) :
    ((V2.ZK3.uniformOfFintype (Fin n → Observer.Sample)).bind fun t =>
      PMF.pure (observe8NK e s D f v encode error failure n t rs)) =
    hashed8NK e s D f v
      (fun rs i b z => PMF.pure (encode rs i b z))
      (fun rs a => PMF.pure (error rs a)) (fun rs => PMF.pure (failure rs)) n rs := by
  induction n generalizing rs with
  | zero => simp only [observe8NK, hashed8NK, PMF.bind_const]
  | succ n ih =>
    rw [V2.ZK3.Hybrid.Lazy.split (Fin.consEquiv (fun _ : Fin (n + 1) => Observer.Sample)).symm,
      V2.ZK3.Hybrid.Lazy.split (Equiv.refl Observer.Sample)]
    simp only [Equiv.symm_symm, Fin.consEquiv, Equiv.coe_fn_mk, Equiv.refl_symm, Equiv.refl_apply,
      observe8NK, Fin.cons_zero, Fin.tail_cons]
    rw [hashed8NK, ← PrivateDraws.gateLaw]
    apply congrArg (PMF.bind _)
    funext r
    rw [V2.ZK3.Hybrid.Lazy.split (Equiv.refl (Observer.Expansion × PoolNK))]
    simp only [Equiv.refl_symm, Equiv.refl_apply, PrivateDraws.gate]
    split_ifs <;> try simp only [PMF.bind_const]
    unfold PrivateDraws.expanded
    apply congrArg (PMF.bind _)
    funext h
    simp only [PrivateDraws.decodeBlocks, Observer.readVec]
    split_ifs <;> try simp only [PMF.bind_const]
    apply congrArg (PMF.bind _)
    funext a
    cases gNK a with
    | inl r => exact ih _
    | inr t => cases t <;> simp only [PMF.bind_const]

theorem schedule8NK (s : Statement) (D : Geometry M F G)
    (f : Fin 8 → CoeffFamilyNK s D) (v : ValidTrace (coeffRelationNK s D))
    (encode : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → PMF Z)
    (error : List V2.ZK3.Honest.Reason → Bool → PMF Z)
    (failure : List V2.ZK3.Honest.Reason → PMF Z)
    (n : ℕ) (rs : List V2.ZK3.Honest.Reason) :
    hashed8NK e s D f v encode error failure n rs =
      raw8NK e s D f v encode error failure n rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    simp only [hashed8NK, raw8NK, PrivateDraws.stage, PrivateDraws.expansion,
      PrivateDraws.fromLaw _ _ PrivateDraws.wordLaw,
      PrivateDraws.fromLaw _ _ (PrivateDraws.pairReadLaw e), ih]

/-- **Per-payment NK balanced-masking simulation bound (`stopped8NK`)**:
under `normalNK v.val`, `raw8NK` is within `n * PrivateDraws.charge radix orderF` of the
witness-independent NK simulator `retry μPool (check12NK3 e node5) (simulatedNK ...) n rs`. -/
theorem stopped8NK (s : Statement) (D : Geometry M F G)
    (f : Fin 8 → CoeffFamilyNK s D) (v : ValidTrace (coeffRelationNK s D))
    (norm : normalNK v.val)
    (encode : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → PMF Z)
    (error : List V2.ZK3.Honest.Reason → Bool → PMF Z)
    (failure : List V2.ZK3.Honest.Reason → PMF Z)
    (n : ℕ) (rs : List V2.ZK3.Honest.Reason) :
    V2.ZK3.Close (raw8NK e s D f v encode error failure n rs)
      (V2.ZK3.retry μPool gNK (simulatedNK e encode error) n rs)
      (n * PrivateDraws.charge radix orderF) := by
  have pos : 0 ≤ PrivateDraws.charge radix orderF := by
    unfold PrivateDraws.charge; positivity
  induction n generalizing rs with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact V2.ZK3.Close.same _
  | succ n ih =>
    rw [raw8NK, V2.ZK3.retry, Nat.cast_succ, add_mul, one_mul, add_comm]
    apply (PrivateDraws.stageLaw _ _ _ _).trans
    simp only [PMF.bind_comm (V2.ZK3.uniformOfFintype (V F 3072)) μPool,
      PMF.bind_comm (V2.ZK3.uniformOfFintype (V M 8246)) μPool]
    apply PrivateDraws.constant
    intro a
    cases h : gNK a with
    | inl r =>
      simp only [PMF.bind_const]
      exact ih _
    | inr t =>
      cases t with
      | none =>
        simp only [PMF.bind_const]
        exact (V2.ZK3.Close.same _).mono (by positivity)
      | some i =>
        have h12 : check12NK e node5 a = .inr (some i) :=
          (check12NK3_some_iff e node5 a i).mp h
        obtain ⟨⟨_, _, hCols, _⟩, hBasis, hFour, rfl⟩ := (publishes12NK e node5 a i).mp h12
        let p := V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining a)
        have hOnto : Function.Surjective (basisPair p) :=
          V2.ZK5.Concrete.helperPairOnto e node5 a hBasis
        have hBase :
            finrank M (observationsNK p) = finrank M (LinearMap.range (V2.ZK5.Concrete.full p)) ∨
              ColumnsNK.passes p := Or.inr hCols
        have hBalPush (x : V M 8246) :
            ((V2.ZK3.uniformOfFintype (V F 3072)).bind fun y =>
              let fix := f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining a)
              let u := correctedNK p (takeNK y)
              let η := V2.ZK5.Honest.value e 21 a.2
              encode rs a
                (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p v.1)
                (openingsNK p u + displacementNK p fix.batch fix.active,
                 messageNK p s fix η u)) =
            ((V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
              let fix := f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining a)
              let η := V2.ZK5.Honest.value e 21 a.2
              encode rs a
                (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p v.1)
                (openingsNK p u + displacementNK p fix.batch fix.active,
                 messageNK p s fix η u)) := by
          rw [← balancedLawNK p, PMF.bind_map]
          rfl
        have hEq :
            ((V2.ZK3.uniformOfFintype (V M 8246)).bind fun x =>
              (V2.ZK3.uniformOfFintype (V F 3072)).bind fun y =>
                let fix := f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining a)
                let u := correctedNK p (takeNK y)
                let η := V2.ZK5.Honest.value e 21 a.2
                encode rs a
                  (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p v.1)
                  (openingsNK p u + displacementNK p fix.batch fix.active,
                   messageNK p s fix η u)) =
            simulatedNK e encode error rs (some (some a)) := by
          trans ((V2.ZK5.uniformOfFintype (V M 8246)).bind fun x =>
            (V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
              let fix := f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining a)
              let η := V2.ZK5.Honest.value e 21 a.2
              encode rs a
                (V2.ZK5.Concrete.full p (freeMapNK x) + V2.ZK5.Concrete.full p v.1)
                (openingsNK p u + displacementNK p fix.batch fix.active,
                 messageNK p s fix η u))
          · exact congrArg (PMF.bind _) (funext hBalPush)
          · exact tape_bound_nk p hBase hOnto hFour s v.1 norm
              (fun x => f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining a))
              (V2.ZK5.Honest.value e 21 a.2)
              (fun x => fixedPartNK p s (f (Fin.ofNat 8 rs.length) v x (V2.ZK5.Honest.Trial.remaining a))
                (V2.ZK5.Honest.value e 21 a.2))
              (encode rs a)
        rw [hEq]
        exact (V2.ZK3.Close.same _).mono (mul_nonneg (Nat.cast_nonneg n) pos)

end Observe8NK

/-! ## 5. Schedule-indexed `projected8NK` / `report8NK` / `masked8NK` and `realFamilyNK` -/

section Report8NK
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire

variable (e : Fin orderF ≃ F)
local notation "node5" => V2.ZK5.Honest.Trial.Domain.node
local notation "μPool" => V2.ZK3.uniformOfFintype PoolNK
local notation "gNK" => check12NK3 e node5

/-- Deterministic NK payment outcome from schedule `u` and 8-attempt bundle `t`. -/
def projected8NK (render : Online.Renderer) {a : Online.Input} (D : Geometry M F G)
    (vt : ValidTrace (coeffRelationNK a.statement D)) (f : Family8NK a D)
    (u : Schedule.Rest) (t : Observer.Bundle) : Outcome :=
  observe8NK e a.statement D (f u) vt (render u) Online.failed (fun _ => .failedSeed) 8 t []

/-- Deterministic NK payment outcome directly from raw `AllWords` tape `x`. -/
def report8NK (render : Online.Renderer) {a : Online.Input} (D : Geometry M F G)
    (vt : ValidTrace (coeffRelationNK a.statement D)) (f : Family8NK a D)
    (x : AllWords) : Outcome :=
  let t := byQuery x
  projected8NK e render D vt f t.2 t.1

/-- Witness-independent NK simulator outcome for schedule `u`. -/
def simulate12NK (render : Online.Renderer) (u : Schedule.Rest) : PMF Outcome :=
  V2.ZK3.retry μPool gNK
    (simulatedNK e (fun rs i b z => PMF.pure (render u rs i b z))
      (fun rs b => PMF.pure (Online.failed rs b))) 8 []

/-- Witness-independent NK payment simulator averaged over uniform `Schedule.Rest`. -/
def simulatorNK (render : Online.Renderer) : PMF Outcome :=
  (V2.ZK3.uniformOfFintype Schedule.Rest).bind (simulate12NK e render)

/-- Per-schedule NK masking bound: `projected8NK` is within `Strict.loss = samplingNK 1`
of the witness-independent NK simulator `simulate12NK`. -/
theorem conditional8NK (render : Online.Renderer) {a : Online.Input} (D : Geometry M F G)
    (vt : ValidTrace (coeffRelationNK a.statement D)) (f : Family8NK a D)
    (norm : normalNK vt.val) (u : Schedule.Rest) :
    V2.ZK3.Close
      ((V2.ZK3.uniformOfFintype Observer.Bundle).bind fun t =>
        PMF.pure (projected8NK e render D vt f u t))
      (simulate12NK e render u)
      V2.ZK3.Campaign.Seeded.Strict.loss := by
  unfold projected8NK simulate12NK
  rw [observation8NK, schedule8NK]
  have h := stopped8NK e a.statement D (f u) vt norm
    (fun rs i b z => PMF.pure (render u rs i b z))
    (fun rs b => PMF.pure (Online.failed rs b))
    (fun _ => PMF.pure .failedSeed) 8 []
  have hcost : ((8 : ℕ) : ℝ) * PrivateDraws.charge radix orderF =
      V2.ZK3.Campaign.Seeded.Strict.loss := by
    unfold V2.ZK3.Campaign.Seeded.Strict.loss V2.ZK3.Hybrid.Lazy.samplingCost
      PrivateDraws.charge V2.ZK3.tail
    push_cast
    ring
  rwa [hcost] at h

attribute [local irreducible] projected8NK simulate12NK

/-- Full per-payment NK masking bound: `report8NK` under uniform `AllWords` is within
`Strict.loss` (`= samplingNK 1`) of the witness-independent `simulatorNK`. -/
theorem masked8NK (render : Online.Renderer) {a : Online.Input} (D : Geometry M F G)
    (vt : ValidTrace (coeffRelationNK a.statement D)) (f : Family8NK a D)
    (norm : normalNK vt.val) :
    V2.ZK3.Close
      ((V2.ZK3.uniformOfFintype AllWords).map (report8NK e render D vt f))
      (simulatorNK e render)
      V2.ZK3.Campaign.Seeded.Strict.loss := by
  have heq :
      (V2.ZK3.uniformOfFintype AllWords).map (report8NK e render D vt f) =
        (V2.ZK3.uniformOfFintype Schedule.Rest).bind fun u =>
          (V2.ZK3.uniformOfFintype Observer.Bundle).bind fun t =>
            PMF.pure (projected8NK e render D vt f u t) := by
    rw [← PMF.bind_pure_comp]
    change ((V2.ZK3.uniformOfFintype AllWords).bind fun x =>
      PMF.pure (projected8NK e render D vt f (byQuery x).2 (byQuery x).1)) = _
    rw [V2.ZK3.Hybrid.Lazy.split byQuery, PMF.bind_comm]
    simp only [Equiv.apply_symm_apply]
  rw [heq, simulatorNK]
  apply PrivateDraws.constant
  intro u
  exact conditional8NK e render D vt f norm u

/-- `realFixedNK` on `replies (nodes (tape u z)) i` is independent of the challenge pool `z`. -/
theorem realFixedNK_tape_indep (t : IOP.Witness M) (x : V M 8246)
    (actOf : ActiveFnNK) (u : Schedule.Rest) (i : Fin 8) (z₁ z₂ : PoolNK) :
    let raw₁ := replies (nodes (tape u z₁)) i
    let raw₂ := replies (nodes (tape u z₂)) i
    realFixedNK e t x raw₁ (actOf x (Joint.copyCh e raw₁)) =
      realFixedNK e t x raw₂ (actOf x (Joint.copyCh e raw₂)) := by
  have hr : ∀ k ≤ 15, Wire.scalar e (replies (nodes (tape u z₁)) i) (2 + 3 * k) =
      Wire.scalar e (replies (nodes (tape u z₂)) i) (2 + 3 * k) := by
    intro k hk
    change reduce e (tape u z₁ (hashAt (i, Fin.ofNat 245 (2 + 3 * k)))) =
      reduce e (tape u z₂ (hashAt (i, Fin.ofNat 245 (2 + 3 * k))))
    rw [Attempted.tape_nonChallenge_indep u z₁ z₂ i _ (Attempted.slot_r_not_challenge k hk)]
  have hcopy : Joint.copyCh e (replies (nodes (tape u z₁)) i) =
      Joint.copyCh e (replies (nodes (tape u z₂)) i) := by
    unfold Joint.copyCh
    rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega)]
  have hmix : mixers e (replies (nodes (tape u z₁)) i) =
      mixers e (replies (nodes (tape u z₂)) i) := by
    funext j
    unfold mixers
    split_ifs with h0
    · rfl
    · have hj1 : 134 ≤ 132 + 2 * j.val := by omega
      have hj2 : 132 + 2 * j.val ≤ 185 := by omega
      have hj3 : 134 ≤ 133 + 2 * j.val := by omega
      have hj4 : 133 + 2 * j.val ≤ 185 := by omega
      have e1 : Wire.scalar e (replies (nodes (tape u z₁)) i) (132 + 2 * j.val) =
          Wire.scalar e (replies (nodes (tape u z₂)) i) (132 + 2 * j.val) := by
        change reduce e (tape u z₁ (hashAt (i, Fin.ofNat 245 (132 + 2 * j.val)))) =
          reduce e (tape u z₂ (hashAt (i, Fin.ofNat 245 (132 + 2 * j.val))))
        rw [Attempted.tape_nonChallenge_indep u z₁ z₂ i _ (Attempted.slot_mixer_not_challenge _ hj1 hj2)]
      have e2 : Wire.scalar e (replies (nodes (tape u z₁)) i) (133 + 2 * j.val) =
          Wire.scalar e (replies (nodes (tape u z₂)) i) (133 + 2 * j.val) := by
        change reduce e (tape u z₁ (hashAt (i, Fin.ofNat 245 (133 + 2 * j.val)))) =
          reduce e (tape u z₂ (hashAt (i, Fin.ofNat 245 (133 + 2 * j.val))))
        rw [Attempted.tape_nonChallenge_indep u z₁ z₂ i _ (Attempted.slot_mixer_not_challenge _ hj3 hj4)]
      rw [e1, e2]
  dsimp only
  rw [hcopy]
  unfold realFixedNK
  rw [hmix, hcopy, hr 4 (by omega), hr 15 (by omega)]
  have hy : (fun j : Fin 10 => Wire.scalar e (replies (nodes (tape u z₁)) i) (17 + 3 * j.val)) =
      (fun j : Fin 10 => Wire.scalar e (replies (nodes (tape u z₂)) i) (17 + 3 * j.val)) := by
    funext j
    simpa only [show 17 + 3 * j.val = 2 + 3 * (5 + j.val) by omega] using hr (5 + j.val) (by omega)
  rw [hy]

/-- Canonical NK real family indexed by `(u : Schedule.Rest, i : Fin 8)`. -/
def realFamilyNK (a : Online.Input) (D : Geometry M F G)
    (actOf : ActiveFnNK) : Family8NK a D := fun u i vt x _ =>
  let raw := replies (nodes (tape u Attempted.zeroPool)) i
  realFixedNK e vt.1 x raw (actOf x (Joint.copyCh e raw))

theorem realFamilyNK_eq (a : Online.Input) (D : Geometry M F G)
    (actOf : ActiveFnNK) (u : Schedule.Rest) (i : Fin 8)
    (vt : ValidTrace (coeffRelationNK a.statement D)) (x : V M 8246) (z : PoolNK) :
    let raw := replies (nodes (tape u z)) i
    realFamilyNK e a D actOf u i vt x (V2.ZK5.Honest.Trial.remaining z) =
      realFixedNK e vt.1 x raw (actOf x (Joint.copyCh e raw)) :=
  realFixedNK_tape_indep e vt.1 x actOf u i Attempted.zeroPool z

end Report8NK

#print axioms membershipNK
#print axioms offset12NK
#print axioms offsetLawNK
#print axioms absorbNK
#print axioms passing_view_nk
#print axioms tape_bound_nk
#print axioms observation8NK
#print axioms schedule8NK
#print axioms stopped8NK
#print axioms conditional8NK
#print axioms masked8NK
#print axioms realFamilyNK_eq

end V2.NKWallet.Mask.AttemptedNK
