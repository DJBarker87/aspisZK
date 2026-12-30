import nkwallet.arith.PointWeightsProverNK
import nkwallet.arith.Pin9ProverHelpers
import HidingRankRefine

/-!
# V2-PIN-8 Joint Hiding-Rank Guard Refinement (`HidingRankProverNK`)

Refines `AspisV2ProverPin8.f5w24_rank.ranks_joint_g` (`massert (na = 215#i32)`,
`massert (ns = 280#i32)`, `809` inactive rows via `PointWeightsF5W24.raw`) and
`AspisV2ProverPin8.f5w24_rank.hiding_rank_f5` onto `V2Model.NK.Rank.{W_NK,
dualWeight_NK, dual_NK, L_NK, jointMatrixNK, blocksNK}` (`2362`-spare, `280`-selected,
`430`-active partition).

All unchanged inner loops (`ranks_joint_g_loop1`, `loop3..7`, `push_batch_f`,
`push_batch_g`, `push_indiv`, `fold_f_to_g_dual`, `eliminate_groups_flat_f5`,
`hiding_rank_f5`) are transported from `AspisV2ProverPin8` to `AspisV2Prover` via
`V2.NKWallet.Arith.ProverLeaf`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.NKWallet.Arith.ProverLeaf
open V2.ZK3.Concrete V2.ZK3.StrictRank
open V2Model.NK.Rank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Convert `V2.ZK3.Concrete.Points` to `V2.ZK5.Concrete.Points` (identical fields). -/
def toPoints5 (p : V2.ZK3.Concrete.Points) : V2.ZK5.Concrete.Points :=
  { x := p.x, t := p.t, kappa := p.kappa, alpha := p.alpha, beta := p.beta, g := p.g, node := p.node }

/-- Projection onto the `1,618 = 2 × 809` inactive helper coordinates of `BlocksNK`. -/
def helpersNK : (Fin 2362 → F) →ₗ[F] (Fin 1618 → F) :=
  LinearMap.pi fun i => LinearMap.proj ⟨i.val, by omega⟩

/-- Spare `D`-only subspace of `BlocksNK` (`744` unselected columns of `D`). -/
def spareDNK (B : V2Model.NK.Rank.BlocksNK F) : Submodule F (Fin 600 → F) :=
  LinearMap.range (B.spare.domRestrict (LinearMap.ker helpersNK))

/-- Full `D` subspace (`744` spare + `280` selected columns of `D`). -/
def allDNK (B : V2Model.NK.Rank.BlocksNK F) : Submodule F (Fin 600 → F) :=
  spareDNK B ⊔ LinearMap.range B.selected

/-- Exact four-rank strictness predicate on `BlocksNK` (matching `hiding_rank_f5`). -/
def fourNK (B : V2Model.NK.Rank.BlocksNK F) : Prop :=
  Module.finrank F (allDNK B) = Module.finrank F (spareDNK B) + 1 ∧
  Module.finrank F (LinearMap.range B.whole) = Module.finrank F (LinearMap.range B.random)

private theorem bind_ok' {α β : Type} (x : α) (f : α → Result β) :
    (do let a ← Result.ok x; f a) = f x := bind_ok x f

private theorem let_triple_eq {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → δ) :
    (let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

private theorem let_pair_eq {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem array_to_slice_mut_val {α : Type} {n : Usize} (a : Array α n) :
    (Array.to_slice_mut a).1.val = a.val := by
  simp [Array.to_slice_mut]

private theorem array_to_slice_mut_back_val {α : Type} {n : Usize} (a : Array α n) (sl : Slice α)
    (h : sl.val.length = n.val) :
    ((Array.to_slice_mut a).2 sl).val = sl.val := by
  simp [Array.to_slice_mut, Array.from_slice, h]

private theorem zk5_selected_eq_zk3 (j : ℕ) :
    V2.ZK5.Concrete.selected j = V2.ZK3.Concrete.selected j := rfl

private theorem zk5_column_eq_zk3 (keep : ℕ → Bool) (k : ℕ) :
    V2.ZK5.Concrete.column keep k = V2.ZK3.Concrete.column keep k := rfl

private theorem zk5_maskCol_eq_zk3 (k : Fin 280) :
    V2.ZK5.Concrete.maskCol k = V2.ZK3.Concrete.maskCol k := rfl

private theorem zk5_line_eq_zk3 (x : M) (i k : ℕ) :
    V2.ZK5.Concrete.line x i k = V2.ZK3.Concrete.line x i k := rfl

private theorem zk5_leaf_eq_zk3 (p : V2.ZK3.Concrete.Points) (r j : ℕ) :
    V2.ZK5.Concrete.leaf (toPoints5 p) r j = V2.ZK3.Concrete.leaf p r j := rfl

private theorem zk5_coord_eq_zk3 (h : quadratic F ≠ 0) (x : G) (i : ℕ) :
    V2.ZK5.Concrete.coord h x i = V2.ZK3.Concrete.coord h x i := rfl

private theorem toPoints5_alpha (p : V2.ZK3.Concrete.Points) : (toPoints5 p).alpha = p.alpha := rfl
private theorem toPoints5_beta (p : V2.ZK3.Concrete.Points) : (toPoints5 p).beta = p.beta := rfl
private theorem toPoints5_g (p : V2.ZK3.Concrete.Points) : (toPoints5 p).g = p.g := rfl
private theorem toPoints5_node (p : V2.ZK3.Concrete.Points) : (toPoints5 p).node = p.node := rfl

private theorem W_NK_ge8 (p : V2.ZK3.Concrete.Points) (r j : ℕ) (hr : ¬ r < 8) :
    W_NK (toPoints5 p) r j = algebraMap M F (V2.ZK3.Concrete.leaf p (r - 8) j) := by
  unfold W_NK
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceIte, hr, zk5_leaf_eq_zk3]

private theorem L_NK_lt64 (p : V2.ZK3.Concrete.Points) (r j : ℕ) (hr : r < 64) :
    L_NK (toPoints5 p) r j = V2.ZK3.Concrete.L p r j := by
  unfold L_NK V2.ZK3.Concrete.L; simp [hr, toPoints5]

private theorem L_NK_mid (p : V2.ZK3.Concrete.Points) (r j : ℕ) (hr1 : ¬ r < 64) (hr2 : r < 148) :
    L_NK (toPoints5 p) r j = V2.ZK3.Concrete.L p r j := by
  unfold L_NK V2.ZK3.Concrete.L; simp [hr1, hr2, toPoints5, zk5_line_eq_zk3]

theorem concrete_joint_col_classes_nk (p : V2.ZK3.Concrete.Points) :
    let cls (c : Fin 3072) : ℕ :=
      if c.val < 2048 then (if inactiveBoolNK (c.val % 1024) = false then 3 else 2)
      else (if V2.ZK5.Concrete.selected (c.val - 2048) = true then 1 else 0)
    (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 0 ∧ v = (jointMatrixNK (toPoints5 p)).col c } =
      spareDNK (blocksNK (toPoints5 p))) ∧
    (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 1 ∧ v = (jointMatrixNK (toPoints5 p)).col c } =
      allDNK (blocksNK (toPoints5 p))) ∧
    (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 2 ∧ v = (jointMatrixNK (toPoints5 p)).col c } =
      LinearMap.range (blocksNK (toPoints5 p)).random) ∧
    (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 3 ∧ v = (jointMatrixNK (toPoints5 p)).col c } =
      LinearMap.range (blocksNK (toPoints5 p)).whole) := by
  dsimp only
  let cls (c : Fin 3072) : ℕ :=
    if c.val < 2048 then (if inactiveBoolNK (c.val % 1024) = false then 3 else 2)
    else (if V2.ZK5.Concrete.selected (c.val - 2048) = true then 1 else 0)
  -- Helper: column(keep) enumerates exact filter of range 1024
  have hcol_iff : ∀ (keep : ℕ → Bool) (n : ℕ) (hcard : ((List.range 1024).filter keep).length = n) (j : ℕ),
      (j < 1024 ∧ keep j = true) ↔ ∃ i : Fin n, V2.ZK5.Concrete.column keep i.val = j := by
    intro keep n hcard j; constructor
    · rintro ⟨hj, hk⟩
      have hmem : j ∈ (List.range 1024).filter keep := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hk⟩
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hij⟩
      refine ⟨⟨i, by omega⟩, ?_⟩
      unfold V2.ZK5.Concrete.column; rw [List.getElem?_eq_getElem hi]; exact hij
    · rintro ⟨i, rfl⟩
      have hi : i.val < ((List.range 1024).filter keep).length := by omega
      have hget : V2.ZK5.Concrete.column keep i.val = ((List.range 1024).filter keep)[i.val]'hi := by
        unfold V2.ZK5.Concrete.column; rw [List.getElem?_eq_getElem hi]; rfl
      rw [hget]
      have hmem := List.mem_filter.mp (List.getElem_mem hi)
      exact ⟨List.mem_range.mp hmem.1, hmem.2⟩
  have hcard_inact : ((List.range 1024).filter inactiveBoolNK).length = 809 := by
    have hact : ((List.range 1024).filter (fun j => !inactiveBoolNK j)).length = 215 := V2Model.NK.Rank.activeCountNK
    have htot := list_len_filter_compl inactiveBoolNK (List.range 1024)
    simp only [List.length_range] at htot; omega
  have hcard_act : ((List.range 1024).filter (fun j => !inactiveBoolNK j)).length = 215 := V2Model.NK.Rank.activeCountNK
  have hcard_sel : ((List.range 1024).filter V2.ZK5.Concrete.selected).length = 280 := by decide
  have hcard_unsel : ((List.range 1024).filter (fun j => !V2.ZK5.Concrete.selected j)).length = 744 := by
    have htot := list_len_filter_compl V2.ZK5.Concrete.selected (List.range 1024)
    simp only [List.length_range, hcard_sel] at htot; omega
  -- 1. spareD = span of cls ≤ 0 (columns ≥ 2048 with !selected(c - 2048))
  have hspareD_eq : Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 0 ∧ v = (jointMatrixNK (toPoints5 p)).col c } =
      spareDNK (blocksNK (toPoints5 p)) := by
    -- spareD = range ((blocksNK (toPoints5 p)).spare.domRestrict (ker helpers))
    -- A vector y : Fin 2362 → F is in ker helpers iff ∀ i < 1618, y i = 0, so it is supported on indices 1618..2377
    -- where spareColNK k = 2048 + spareIndex (k - 1618), ranging over {2048 + j | j < 1024 ∧ !V2.ZK5.Concrete.selected j}!
    have hsp_img : ∀ c : Fin 3072, cls c ≤ 0 ↔ ∃ i : Fin 744, spareColNK ⟨1618 + i.val, by omega⟩ = c := by
      intro c
      have hcls0 : cls c ≤ 0 ↔ 2048 ≤ c.val ∧ V2.ZK5.Concrete.selected (c.val - 2048) = false := by
        unfold cls; split_ifs with h1 h2 h3 <;> simp_all
      rw [hcls0]; constructor
      · rintro ⟨hge, hns⟩
        have hlt : c.val - 2048 < 1024 := by omega
        have hiff := (hcol_iff (fun t => !V2.ZK5.Concrete.selected t) 744 hcard_unsel (c.val - 2048)).mp ⟨hlt, by simp [hns]⟩
        rcases hiff with ⟨i, hi⟩
        refine ⟨i, Fin.ext ?_⟩
        simp only [spareColNK, show ¬ (1618 + i.val < 1618) by omega, ↓reduceDIte, show 1618 + i.val - 1618 = i.val by omega]
        change 2048 + V2.ZK5.Concrete.column (fun t => !V2.ZK5.Concrete.selected t) i.val = c.val
        rw [hi]; omega
      · rintro ⟨i, rfl⟩
        simp only [spareColNK, show ¬ (1618 + i.val < 1618) by omega, ↓reduceDIte, show 1618 + i.val - 1618 = i.val by omega]
        have hmem := (hcol_iff (fun t => !V2.ZK5.Concrete.selected t) 744 hcard_unsel (V2.ZK5.Concrete.column (fun t => !V2.ZK5.Concrete.selected t) i.val)).mpr ⟨i, rfl⟩
        change 2048 ≤ 2048 + V2.ZK5.Concrete.column (fun t => !V2.ZK5.Concrete.selected t) i.val ∧ V2.ZK5.Concrete.selected (2048 + V2.ZK5.Concrete.column (fun t => !V2.ZK5.Concrete.selected t) i.val - 2048) = false
        simp only [Nat.add_sub_cancel_left]; exact ⟨by omega, by simpa using hmem.2⟩
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨c, hc, rfl⟩
      obtain ⟨i, rfl⟩ := (hsp_img c).mp hc
      refine ⟨⟨Pi.single (⟨1618 + i.val, by omega⟩ : Fin 2362) 1, ?_⟩, ?_⟩
      · change helpersNK (Pi.single (⟨1618 + i.val, by omega⟩ : Fin 2362) (1 : F)) = 0
        funext k; simp only [helpersNK, LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply]
        rw [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · change (restrictColsNK (toPoints5 p) spareColNK).mulVecLin (Pi.single (⟨1618 + i.val, by omega⟩ : Fin 2362) 1) = _
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl
    · rintro _ ⟨⟨y, hy⟩, rfl⟩
      have hy0 : ∀ k : Fin 2362, k.val < 1618 → y k = 0 := fun k hk => by
        have := congrFun hy ⟨k.val, hk⟩
        simpa [helpersNK] using this
      have hy_sum : y = ∑ i : Fin 744, y ⟨1618 + i.val, by omega⟩ • Pi.single (⟨1618 + i.val, by omega⟩ : Fin 2362) 1 := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hk : k.val < 1618
        · rw [hy0 k hk]; symm; apply Finset.sum_eq_zero; intro i _
          rw [ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
        · rw [Finset.sum_eq_single (⟨k.val - 1618, by omega⟩ : Fin 744)]
          · have hke : k = ⟨1618 + (k.val - 1618), by omega⟩ := Fin.ext (by simp only; omega)
            rw [ite_eq_left hke, mul_one]; exact congrArg y (Fin.ext (by change k.val = 1618 + (k.val - 1618); omega))
          · intro i _ hne
            have hne' : ¬ k = ⟨1618 + i.val, by omega⟩ := fun h => hne (Fin.ext (by
              have hv : k.val = 1618 + i.val := congrArg Fin.val h
              change i.val = k.val - 1618
              omega))
            rw [ite_eq_right hne', mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
      change (blocksNK (toPoints5 p)).spare y ∈ _
      rw [hy_sum, map_sum]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨spareColNK ⟨1618 + i.val, by omega⟩, (hsp_img _).mpr ⟨i, rfl⟩, ?_⟩
      change (restrictColsNK (toPoints5 p) spareColNK).mulVecLin (Pi.single _ 1) = _
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl
  -- Helper for V2.ZK5.Concrete.maskCol image = {2048 + j | j < 1024 ∧ selected j}
  have hmask_img : ∀ c : Fin 3072, (2048 ≤ c.val ∧ V2.ZK5.Concrete.selected (c.val - 2048) = true) ↔ ∃ k : Fin 280, V2.ZK5.Concrete.maskCol k = c := by
    intro c
    have hinj : Function.Injective V2.ZK5.Concrete.maskCol := by
      intro k1 k2 heq
      have hval := congrArg Fin.val heq
      simp only [V2.ZK5.Concrete.maskCol] at hval
      let i1 : Fin 10 := ⟨if k1.val < 270 then k1.val / 27 else k1.val - 270, by split <;> omega⟩
      let j1 : Fin 28 := ⟨if k1.val < 270 then k1.val % 27 + 1 else 0, by split <;> omega⟩
      let i2 : Fin 10 := ⟨if k2.val < 270 then k2.val / 27 else k2.val - 270, by split <;> omega⟩
      let j2 : Fin 28 := ⟨if k2.val < 270 then k2.val % 27 + 1 else 0, by split <;> omega⟩
      have hm : V2.ZK5.Concrete.maskIndex i1.val j1.val = V2.ZK5.Concrete.maskIndex i2.val j2.val := by dsimp only [i1, j1, i2, j2]; omega
      have hij : i1 = i2 ∧ j1 = j2 := by
        unfold V2.ZK5.Concrete.maskIndex at hm
        have hi : i1.val = i2.val := by split_ifs at hm <;> omega
        have hj : j1.val = j2.val := by rw [hi] at hm; omega
        exact ⟨Fin.ext hi, Fin.ext hj⟩
      have hi_v := congrArg Fin.val hij.1
      have hj_v := congrArg Fin.val hij.2
      dsimp only [i1, i2, j1, j2] at hi_v hj_v
      ext; split_ifs at hi_v hj_v <;> omega
    have hsub : ∀ k : Fin 280, 2048 ≤ (V2.ZK5.Concrete.maskCol k).val ∧ V2.ZK5.Concrete.selected ((V2.ZK5.Concrete.maskCol k).val - 2048) = true := fun k => by
      simp only [V2.ZK5.Concrete.maskCol]
      have hmi : ∀ (i : Fin 10) (j : Fin 28), V2.ZK5.Concrete.selected (V2.ZK5.Concrete.maskIndex i.val j.val) = true := fun i j => by
        have hi := i.isLt; have hj := j.isLt
        unfold V2.ZK5.Concrete.selected V2.ZK5.Concrete.maskIndex
        exact decide_eq_true (by split_ifs <;> omega)
      have hsel := hmi ⟨if k.val < 270 then k.val / 27 else k.val - 270, by split <;> omega⟩
        ⟨if k.val < 270 then k.val % 27 + 1 else 0, by split <;> omega⟩
      exact ⟨by omega, by simpa only [Nat.add_sub_cancel_left] using hsel⟩
    let S_sel : Finset (Fin 3072) := Finset.univ.filter (fun x : Fin 3072 => 2048 ≤ x.val ∧ V2.ZK5.Concrete.selected (x.val - 2048) = true)
    have hcard_S : S_sel.card = 280 := by
      have hbij : S_sel.card = ((List.range 1024).filter V2.ZK5.Concrete.selected).length := by
        have hnd : ((List.range 1024).filter V2.ZK5.Concrete.selected).Nodup := List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun x _ => x.val - 2048) ?_ ?_ ?_
        · intro x hx; simp only [S_sel, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hx.2⟩)
        · intro x1 hx1 x2 hx2 heq
          simp only [S_sel, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          exact Fin.ext (by omega)
        · intro y hy; rcases List.mem_filter.mp (List.mem_toFinset.mp hy) with ⟨hy1, hy2⟩
          have hylt := List.mem_range.mp hy1
          refine ⟨⟨2048 + y, by omega⟩, ?_, by simp⟩
          simp [S_sel, hy2]
      rw [hbij, hcard_sel]
    have himg_eq : Finset.image V2.ZK5.Concrete.maskCol Finset.univ = S_sel := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        simp only [S_sel, Finset.mem_filter, Finset.mem_univ, true_and]; exact hsub k
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard_S]
    have hmem : c ∈ S_sel ↔ c ∈ Finset.image V2.ZK5.Concrete.maskCol Finset.univ := by rw [himg_eq]
    simpa [S_sel] using hmem
  -- 2. allD = span of cls ≤ 1 (columns ≥ 2048)
  have hallD_eq : Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 1 ∧ v = (jointMatrixNK (toPoints5 p)).col c } =
      allDNK (blocksNK (toPoints5 p)) := by
    rw [allDNK, ← hspareD_eq]
    have hsel_eq : LinearMap.range (blocksNK (toPoints5 p)).selected =
        Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c = 1 ∧ v = (jointMatrixNK (toPoints5 p)).col c } := by
      change LinearMap.range (restrictColsNK (toPoints5 p) V2.ZK5.Concrete.maskCol).mulVecLin = _
      rw [Matrix.range_mulVecLin]; congr 1; ext v; constructor
      · rintro ⟨k, rfl⟩
        have hmk := (hmask_img (V2.ZK5.Concrete.maskCol k)).mpr ⟨k, rfl⟩
        refine ⟨V2.ZK5.Concrete.maskCol k, ?_, rfl⟩
        unfold cls; rw [ite_eq_right (by omega), ite_eq_left hmk.2]
      · rintro ⟨c, hc, rfl⟩
        have hsel : 2048 ≤ c.val ∧ V2.ZK5.Concrete.selected (c.val - 2048) = true := by
          unfold cls at hc; split_ifs at hc with h1 h2 h3 <;> simp_all
        obtain ⟨k, rfl⟩ := (hmask_img c).mp hsel
        exact ⟨k, rfl⟩
    rw [hsel_eq, ← Submodule.span_union]; congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      by_cases h0 : cls c = 0
      · exact Or.inl ⟨c, by omega, rfl⟩
      · exact Or.inr ⟨c, by omega, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) <;> exact ⟨c, by omega, rfl⟩
  -- 3. range (blocksNK (toPoints5 p)).random = span of cls ≤ 2
  have hrand_eq : Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 2 ∧ v = (jointMatrixNK (toPoints5 p)).col c } =
      LinearMap.range (blocksNK (toPoints5 p)).random := by
    rw [V2Model.NK.Rank.BlocksNK.random, LinearMap.range_coprod]
    have hsp_full : LinearMap.range (blocksNK (toPoints5 p)).spare =
        Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, (cls c = 0 ∨ cls c = 2) ∧ v = (jointMatrixNK (toPoints5 p)).col c } := by
      change LinearMap.range (restrictColsNK (toPoints5 p) spareColNK).mulVecLin = _
      rw [Matrix.range_mulVecLin]; congr 1; ext v; constructor
      · rintro ⟨k, rfl⟩
        refine ⟨spareColNK k, ?_, rfl⟩
        unfold spareColNK
        by_cases hk : k.val < 1618
        · rw [dite_eq_left hk]; dsimp only
          have hmem := (hcol_iff inactiveBoolNK 809 hcard_inact (V2.ZK5.Concrete.column inactiveBoolNK (k.val % 809))).mpr ⟨⟨k.val % 809, Nat.mod_lt _ (by decide)⟩, rfl⟩
          right; unfold cls
          have hlt2048 : 1024 * (k.val / 809) + V2.ZK5.Concrete.column inactiveBoolNK (k.val % 809) < 2048 := by omega
          rw [ite_eq_left hlt2048]
          have hmod : (1024 * (k.val / 809) + V2.ZK5.Concrete.column inactiveBoolNK (k.val % 809)) % 1024 = V2.ZK5.Concrete.column inactiveBoolNK (k.val % 809) := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmem.1]
          rw [hmod, ite_eq_right (by simp [hmem.2])]
        · rw [dite_eq_right hk]
          left; unfold cls
          rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right 2048 _))]
          simp only [Nat.add_sub_cancel_left]
          rw [ite_eq_right (by rw [V2.ZK5.Concrete.unselected]; decide)]
      · rintro ⟨c, hc, rfl⟩
        rcases hc with h0 | h2
        · have hge : 2048 ≤ c.val ∧ V2.ZK5.Concrete.selected (c.val - 2048) = false := by
            unfold cls at h0; split_ifs at h0; all_goals simp_all
          obtain ⟨i, hi⟩ := (hcol_iff (fun t => !V2.ZK5.Concrete.selected t) 744 hcard_unsel (c.val - 2048)).mp ⟨by omega, by simp [hge.2]⟩
          refine ⟨⟨1618 + i.val, by omega⟩, ?_⟩
          have hsc : spareColNK ⟨1618 + i.val, by omega⟩ = c := by
            ext; simp only [spareColNK, show ¬ (1618 + i.val < 1618) by omega, ↓reduceDIte, show 1618 + i.val - 1618 = i.val by omega]
            change 2048 + V2.ZK5.Concrete.column (fun t => !V2.ZK5.Concrete.selected t) i.val = c.val; rw [hi]; omega
          change (jointMatrixNK (toPoints5 p)).col _ = (jointMatrixNK (toPoints5 p)).col c; rw [hsc]
        · have hlt : c.val < 2048 ∧ inactiveBoolNK (c.val % 1024) = true := by
            unfold cls at h2; split_ifs at h2 with h1 h3 <;> simp_all
          obtain ⟨i, hi⟩ := (hcol_iff inactiveBoolNK 809 hcard_inact (c.val % 1024)).mp ⟨Nat.mod_lt _ (by decide), hlt.2⟩
          refine ⟨⟨809 * (c.val / 1024) + i.val, by omega⟩, ?_⟩
          have hsc : spareColNK ⟨809 * (c.val / 1024) + i.val, by omega⟩ = c := by
            ext; simp only [spareColNK, show 809 * (c.val / 1024) + i.val < 1618 by omega, ↓reduceDIte]
            have hd : (809 * (c.val / 1024) + i.val) / 809 = c.val / 1024 := by
              rw [Nat.mul_add_div (by decide : 0 < 809), Nat.div_eq_of_lt i.isLt, add_zero]
            have hm : (809 * (c.val / 1024) + i.val) % 809 = i.val := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
            rw [hd, hm, hi]; omega
          change (jointMatrixNK (toPoints5 p)).col (spareColNK _) = (jointMatrixNK (toPoints5 p)).col c; rw [hsc]
    have hsel_eq : LinearMap.range (blocksNK (toPoints5 p)).selected =
        Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c = 1 ∧ v = (jointMatrixNK (toPoints5 p)).col c } := by
      change LinearMap.range (restrictColsNK (toPoints5 p) V2.ZK5.Concrete.maskCol).mulVecLin = _
      rw [Matrix.range_mulVecLin]; congr 1; ext v; constructor
      · rintro ⟨k, rfl⟩; have hmk := (hmask_img (V2.ZK5.Concrete.maskCol k)).mpr ⟨k, rfl⟩
        exact ⟨V2.ZK5.Concrete.maskCol k, by unfold cls; rw [ite_eq_right (by omega), ite_eq_left hmk.2], rfl⟩
      · rintro ⟨c, hc, rfl⟩
        have hsel : 2048 ≤ c.val ∧ V2.ZK5.Concrete.selected (c.val - 2048) = true := by
          unfold cls at hc; split_ifs at hc <;> simp_all
        obtain ⟨k, rfl⟩ := (hmask_img c).mp hsel; exact ⟨k, rfl⟩
    rw [hsp_full, hsel_eq, ← Submodule.span_union]; congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      by_cases h1 : cls c = 1
      · exact Or.inr ⟨c, h1, rfl⟩
      · exact Or.inl ⟨c, by omega, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) <;> exact ⟨c, by omega, rfl⟩
  -- 4. range (blocksNK (toPoints5 p)).whole = span of cls ≤ 3 (all 3072 columns)
  have hwhole_eq : Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 3 ∧ v = (jointMatrixNK (toPoints5 p)).col c } =
      LinearMap.range (blocksNK (toPoints5 p)).whole := by
    rw [V2Model.NK.Rank.BlocksNK.whole, LinearMap.range_coprod, ← hrand_eq]
    have hact_eq : LinearMap.range (blocksNK (toPoints5 p)).active =
        Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c = 3 ∧ v = (jointMatrixNK (toPoints5 p)).col c } := by
      change LinearMap.range (restrictColsNK (toPoints5 p) activeColNK).mulVecLin = _
      rw [Matrix.range_mulVecLin]; congr 1; ext v; constructor
      · rintro ⟨k, rfl⟩
        have hmem := (hcol_iff (fun j => !inactiveBoolNK j) 215 hcard_act (V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) (k.val % 215))).mpr
          ⟨⟨k.val % 215, Nat.mod_lt _ (by decide)⟩, rfl⟩
        refine ⟨activeColNK k, ?_, rfl⟩
        unfold cls activeColNK; dsimp only
        have hlt2048 : 1024 * (k.val / 215) + V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) (k.val % 215) < 2048 := by omega
        rw [ite_eq_left hlt2048]
        have hmod : (1024 * (k.val / 215) + V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) (k.val % 215)) % 1024 =
            V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) (k.val % 215) := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmem.1]
        rw [hmod, ite_eq_left (by simpa using hmem.2)]
      · rintro ⟨c, hc, rfl⟩
        have hact : c.val < 2048 ∧ inactiveBoolNK (c.val % 1024) = false := by
          unfold cls at hc; split_ifs at hc <;> simp_all
        obtain ⟨i, hi⟩ := (hcol_iff (fun j => !inactiveBoolNK j) 215 hcard_act (c.val % 1024)).mp ⟨Nat.mod_lt _ (by decide), by simp [hact.2]⟩
        refine ⟨⟨215 * (c.val / 1024) + i.val, by omega⟩, ?_⟩
        have hac : activeColNK ⟨215 * (c.val / 1024) + i.val, by omega⟩ = c := by
          ext; simp only [activeColNK]
          have hd : (215 * (c.val / 1024) + i.val) / 215 = c.val / 1024 := by
            rw [Nat.mul_add_div (by decide : 0 < 215), Nat.div_eq_of_lt i.isLt, add_zero]
          have hm : (215 * (c.val / 1024) + i.val) % 215 = i.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
          rw [hd, hm, hi]; omega
        change (jointMatrixNK (toPoints5 p)).col _ = (jointMatrixNK (toPoints5 p)).col c; rw [hac]
    rw [hact_eq, ← Submodule.span_union]; congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      by_cases h3 : cls c = 3
      · exact Or.inr ⟨c, h3, rfl⟩
      · exact Or.inl ⟨c, by omega, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) <;> exact ⟨c, by omega, rfl⟩
  exact ⟨hspareD_eq, hallD_eq, hrand_eq, hwhole_eq⟩

theorem ranks_joint_g_loop6_nk_refines (p : V2.ZK3.Concrete.Points)
    (relation_weights : Slice Quintic) (hrw_len : relation_weights.val.length = 1024)
    (hrw_c : ∀ j (hj : j < relation_weights.val.length), CanonF (relation_weights.val[j]'hj))
    (hrw_v : ∀ j : Fin 1024,
      algebraMap F G (absF (relation_weights.val[j.val]'(by omega))) = dualWeight_NK (toPoints5 p) j.val)
    (g_ext : Array Decic 3#usize)
    (hg_c : ∀ k : Fin 3, CanonG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt)))
    (hg_v : ∀ k : Fin 3, absG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt)) = p.g k)
    (alpha : Array Decic 2#usize)
    (ha0 : absG (alpha.val[0]'(by rw [alpha.property]; decide)) = p.alpha)
    (pa : Array Decic 4#usize)
    (hpa_c : ∀ k : Fin 4, CanonG (pa.val[k.val]'(by rw [pa.property]; exact k.isLt)))
    (hpa_v : ∀ k : Fin 4, absG (pa.val[k.val]'(by rw [pa.property]; exact k.isLt)) =
      (absG (alpha.val[0]'(by rw [alpha.property]; decide))) ^ k.val)
    (next_v : alloc.vec.Vec Decic) (hnext_l : next_v.val.length = 256)
    (hnext_c : ∀ i (hi : i < next_v.val.length), CanonG (next_v.val[i]'hi))
    (hnext_dual : ∀ i (hi : i < 256), absG (next_v.val[i]'(by omega)) = dual_NK (toPoints5 p) i) :
    let targetM (r : Fin 600) (c : Fin 3072) : F := jointRowScale r * jointMatrixNK (toPoints5 p) (jointRowPerm r) c
    ∀ (rem : ℕ) (d : Usize) (_ : d.val + rem = 7)
      (cur : alloc.vec.Vec Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (row_idx : Usize) (hri : row_idx.val = 572 + 4 * d.val)
      (hcur_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur.val hcur_l r c = if r.val < row_idx.val then targetM r c else 0)
      (buf_f : Array Quintic 1024#usize) (buf_g : Array Decic 1024#usize),
      ∃ m5 : alloc.vec.Vec Quintic,
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop6 { start := d, «end» := 7#usize } relation_weights g_ext cur row_idx buf_f buf_g pa next_v =
          Result.ok (m5, 600#usize) ∧
        ∃ hm5_l : m5.val.length = 600 * 3072,
        (∀ idx (hidx : idx < m5.val.length), CanonF (m5.val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 m5.val hm5_l r c = targetM r c := by
  intro targetM
  intro rem; induction rem with
  | zero =>
    intro d hd cur hcur_l hcur_c row_idx hri hcur_v buf_f buf_g
    have hde : d = 7#usize := UScalar.val_eq_imp _ _ (by change d.val = 7; omega)
    have hre : row_idx = 600#usize := UScalar.val_eq_imp _ _ (by change row_idx.val = 600; omega)
    subst hde; subst hre
    refine ⟨cur, ?_, hcur_l, hcur_c, fun r c => (hcur_v r c).trans (ite_eq_left r.isLt)⟩
    unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6; rw [loop]; dsimp only
    unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6.body; dsimp only; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro d hd cur hcur_l hcur_c row_idx hri hcur_v buf_f buf_g
    have hdlt : d.val < 7 := by omega
    let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt' d 7#usize (by change d.val < 7; exact hdlt) (by decide)
    -- Part A: fill buf_f with 4 * L_NK (toPoints5 p) (148 + 2*d)
    obtain ⟨slf_z, hslf_ok, hslf_v⟩ := slice_fill_ok' Quintic.Insts.CoreCloneClone (fun _ => rfl)
      (Array.to_slice_mut buf_f).1 Quintic.ZERO (by rw [array_to_slice_mut_val, buf_f.property]; decide)
    let bf_z := (Array.to_slice_mut buf_f).2 slf_z
    have hbf_zv : bf_z.val = List.replicate 1024 Quintic.ZERO := by
      rw [array_to_slice_mut_back_val buf_f slf_z (by rw [hslf_v, List.length_replicate, array_to_slice_mut_val, buf_f.property]), hslf_v, array_to_slice_mut_val, buf_f.property]; rfl
    have hperm_val : ∀ (t : Usize) (ht : t.val < 4),
        Array.index_usize AspisV2Prover.weights.PERM t = Result.ok (AspisV2Prover.weights.PERM.val[t.val]'(by rw [AspisV2Prover.weights.PERM.property]; exact ht)) ∧
        (AspisV2Prover.weights.PERM.val[t.val]'(by rw [AspisV2Prover.weights.PERM.property]; exact ht)).val = (4 - t.val) % 4 := fun t ht =>
      ⟨arr_idx' AspisV2Prover.weights.PERM t (by rw [AspisV2Prover.weights.PERM.property]; exact ht), by
        rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3) with h | h | h | h <;>
          simp [h, AspisV2Prover.weights.PERM]⟩
    have hfill_f : ∀ (rj : ℕ) (j : Usize) (_ : j.val + rj = 1024) (bf : Array Quintic 1024#usize)
        (hbf_c : ∀ idx : Fin 1024, CanonF (bf.val[idx.val]'(by rw [bf.property]; exact idx.isLt)))
        (hbf_v : ∀ idx : Fin 1024, algebraMap F G (absF (bf.val[idx.val]'(by rw [bf.property]; exact idx.isLt))) =
          if idx.val < j.val then algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val) idx.val else 0),
        ∃ bf_o : Array Quintic 1024#usize,
          AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0 { start := j, «end» := 1024#usize } relation_weights bf d = Result.ok bf_o ∧
          (∀ idx : Fin 1024, CanonF (bf_o.val[idx.val]'(by rw [bf_o.property]; exact idx.isLt))) ∧
          ∀ idx : Fin 1024, algebraMap F G (absF (bf_o.val[idx.val]'(by rw [bf_o.property]; exact idx.isLt))) =
            algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val) idx.val := by
      intro rj; induction rj with
      | zero =>
        intro j hj bf hbf_c hbf_v
        have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
        subst hje; refine ⟨bf, ?_, hbf_c, fun idx => (hbf_v idx).trans (ite_eq_left idx.isLt)⟩
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rj ihj =>
        intro j hj bf hbf_c hbf_v
        have hjlt : j.val < 1024 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnextj := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
        have hinner_t : ∀ (rt : ℕ) (t : Usize) (_ : t.val + rt = 4) (bf' : Array Quintic 1024#usize)
            (hbf'_c : ∀ idx : Fin 1024, CanonF (bf'.val[idx.val]'(by rw [bf'.property]; exact idx.isLt)))
            (hbf'_v : ∀ idx : Fin 1024, algebraMap F G (absF (bf'.val[idx.val]'(by rw [bf'.property]; exact idx.isLt))) =
              if idx.val < j.val then algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val) idx.val
              else if idx.val = j.val ∧ (j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4 ∧ (j.val % 4 + 8 - d.val) % 4 < t.val) then
                algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val) idx.val
              else 0),
            ∃ bf_m : Array Quintic 1024#usize,
              AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0 { start := t, «end» := 4#usize } relation_weights bf' d j = Result.ok bf_m ∧
              (∀ idx : Fin 1024, CanonF (bf_m.val[idx.val]'(by rw [bf_m.property]; exact idx.isLt))) ∧
              ∀ idx : Fin 1024, algebraMap F G (absF (bf_m.val[idx.val]'(by rw [bf_m.property]; exact idx.isLt))) =
                if idx.val < j1.val then algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val) idx.val else 0 := by
          intro rt; induction rt with
          | zero =>
            intro t ht bf' hbf'_c hbf'_v
            have hte : t = 4#usize := UScalar.val_eq_imp _ _ (by change t.val = 4; omega)
            subst hte; refine ⟨bf', ?_, hbf'_c, fun idx => ?_⟩
            · unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0; rw [loop]; dsimp only
              unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
            · rw [hbf'_v idx]
              by_cases hlt : idx.val < j.val
              · rw [ite_eq_left hlt, ite_eq_left (by change idx.val < j.val + 1; omega)]
              · rw [ite_eq_right hlt]
                by_cases heq : idx.val = j.val
                · by_cases hrng : j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4
                  · rw [ite_eq_left ⟨heq, hrng.1, hrng.2, Nat.mod_lt _ (by decide)⟩, ite_eq_left (show idx.val < j1.val by change idx.val < j.val + 1; omega)]
                  · rw [ite_eq_right (fun h => hrng ⟨h.2.1, h.2.2.1⟩), ite_eq_left (show idx.val < j1.val by change idx.val < j.val + 1; omega)]
                    unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                      show (148 + 2 * d.val - 148) / 2 = d.val by omega, heq, ite_eq_right hrng, mul_zero]
                · rw [ite_eq_right (fun h => heq h.1), ite_eq_right (by change ¬ idx.val < j.val + 1; omega)]
          | succ rt iht =>
            intro t ht bf' hbf'_c hbf'_v
            have htlt : t.val < 4 := by omega
            let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
            have hnextt := usize_range_next_lt' t 4#usize (by change t.val < 4; exact htlt) (by decide)
            obtain ⟨jm, hjm_ok, hjm_v⟩ := usize_rem_ok' j 4#usize (by decide)
            obtain ⟨hp_ok, hp_v⟩ := hperm_val t htlt
            let sum_u := Usize.wrapping_add jm (AspisV2Prover.weights.PERM.val[t.val]'(by rw [AspisV2Prover.weights.PERM.property]; exact htlt))
            have hsum_v : sum_u.val = j.val % 4 + (4 - t.val) % 4 := by
              rw [usize_add_ok' _ _ (by rw [hjm_v, hp_v]; change j.val % 4 + (4 - t.val) % 4 ≤ 2 ^ 30; omega), hjm_v, hp_v]; rfl
            have huniq := perm_sum_unique (j.val % 4) d.val (Nat.mod_lt _ (by decide)) hdlt t.val htlt
            by_cases hhit : sum_u = d
            · have hhit_v : j.val % 4 + (4 - t.val) % 4 = d.val := by rw [← hsum_v, hhit]
              obtain ⟨hlo, hhi, hteq⟩ := huniq.mp hhit_v
              obtain ⟨jd, hjd_ok, hjd_v⟩ := usize_div_ok' j 4#usize (by decide)
              let rw_idx := Usize.wrapping_add (Usize.wrapping_mul jd 4#usize) t
              have hrwi_v : rw_idx.val = 4 * (j.val / 4) + t.val := by
                have h1 : (Usize.wrapping_mul jd 4#usize).val = jd.val * 4 := usize_mul_ok' jd 4#usize (by rw [hjd_v]; change j.val / 4 * 4 ≤ 2 ^ 30; omega)
                rw [usize_add_ok' _ t (by rw [h1, hjd_v]; change j.val / 4 * 4 + t.val ≤ 2 ^ 30; omega), h1, hjd_v]; change j.val / 4 * 4 + t.val = 4 * (j.val / 4) + t.val; omega
              have hgrw := sl_idx' relation_weights rw_idx (by omega)
              let qrw := relation_weights.val[rw_idx.val]'(by omega)
              obtain ⟨bf'', hup_b, hbf''v⟩ := arr_upd' bf' j qrw (by rw [bf'.property]; exact hjlt)
              have hqrw_L : algebraMap F G (absF qrw) = algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val) j.val := by
                have h1 := hrw_v ⟨rw_idx.val, by omega⟩
                change algebraMap F G (absF qrw) = dualWeight_NK (toPoints5 p) rw_idx.val at h1
                rw [h1, hrwi_v, hteq]
                unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                  show (148 + 2 * d.val - 148) / 2 = d.val by omega, ite_eq_left ⟨hlo, hhi⟩]
                have h4g : algebraMap F G 4 = (4 : G) := map_ofNat (algebraMap F G) 4
                rw [h4g, div_eq_mul_inv, mul_left_comm, four_inv_mul_four_g, mul_one]
              obtain ⟨bf_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bf''
                (fun idx => by
                  simp only [hbf''v]
                  by_cases hi : idx.val = j.val
                  · simp only [hi, List.getElem_set_self]; exact hrw_c rw_idx.val (by omega)
                  · rw [List.getElem_set_ne (Ne.symm hi) _]; exact hbf'_c idx)
                (fun idx => by
                  simp only [hbf''v]
                  by_cases hi : idx.val = j.val
                  · simp only [hi, List.getElem_set_self, hqrw_L, Nat.lt_irrefl, ↓reduceIte, true_and]
                    rw [ite_eq_left ⟨hlo, hhi, by change (j.val % 4 + 8 - d.val) % 4 < t.val + 1; omega⟩]
                  · rw [List.getElem_set_ne (Ne.symm hi) _, hbf'_v idx]
                    by_cases hlt : idx.val < j.val
                    · rw [ite_eq_left hlt, ite_eq_left hlt]
                    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1)])
              refine ⟨bf_m, ?_, hc1, hv1⟩
              have hbodyt : AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body relation_weights d j { start := t, «end» := 4#usize } bf' =
                  Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bf'')) := by
                unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body
                rw [hnextt, prod_bind_ok]; dsimp only
                rw [hjm_ok, bind_ok, hp_ok, bind_ok, bind_lift]
                dsimp only [sum_u] at hhit; rw [ite_eq_left hhit, hjd_ok, bind_ok, bind_lift, bind_lift]
                dsimp only [rw_idx] at hgrw; rw [hgrw, bind_ok]; dsimp only [qrw] at hup_b; rw [hup_b, bind_ok]
              unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0; rw [loop]; dsimp only
              rw [hbodyt, bind_ok]; exact hrest
            · have hne_v : j.val % 4 + (4 - t.val) % 4 ≠ d.val := fun h => hhit (UScalar.val_eq_imp _ _ (by omega))
              obtain ⟨bf_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bf' hbf'_c (fun idx => by
                rw [hbf'_v idx]
                by_cases hlt : idx.val < j.val; · rw [ite_eq_left hlt, ite_eq_left hlt]
                · rw [ite_eq_right hlt, ite_eq_right hlt]
                  have hiff : (idx.val = j.val ∧ j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4 ∧ (j.val % 4 + 8 - d.val) % 4 < t.val) ↔
                      (idx.val = j.val ∧ j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4 ∧ (j.val % 4 + 8 - d.val) % 4 < t1.val) := by
                    change _ ↔ (_ ∧ _ ∧ _ ∧ _ < t.val + 1)
                    constructor
                    · rintro ⟨a1, a2, a3, a4⟩; exact ⟨a1, a2, a3, by omega⟩
                    · rintro ⟨a1, a2, a3, a4⟩
                      refine ⟨a1, a2, a3, ?_⟩
                      by_cases hteq : (j.val % 4 + 8 - d.val) % 4 = t.val
                      · exact absurd (huniq.mpr ⟨a2, a3, hteq.symm⟩) hne_v
                      · omega
                  by_cases h : idx.val = j.val ∧ j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4 ∧ (j.val % 4 + 8 - d.val) % 4 < t.val
                  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))])
              refine ⟨bf_m, ?_, hc1, hv1⟩
              have hbodyt : AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body relation_weights d j { start := t, «end» := 4#usize } bf' =
                  Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bf')) := by
                unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body
                rw [hnextt, prod_bind_ok]; dsimp only
                rw [hjm_ok, bind_ok, hp_ok, bind_ok, bind_lift]
                dsimp only [sum_u] at hhit; rw [ite_eq_right hhit]
              unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0; rw [loop]; dsimp only
              rw [hbodyt, bind_ok]; exact hrest
        obtain ⟨bf_m, hbf_m_ok, hbfm_c, hbfm_v⟩ := hinner_t 4 0#usize (by decide) bf hbf_c (fun idx => by rw [hbf_v idx]; simp)
        obtain ⟨bf_o, hrest, hc1, hv1⟩ := ihj j1 (by change j.val + 1 + rj = 1024; omega) bf_m hbfm_c hbfm_v
        refine ⟨bf_o, ?_, hc1, hv1⟩
        have hbodyj : AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0.body relation_weights d { start := j, «end» := 1024#usize } bf =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, bf_m)) := by
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0.body
          rw [hnextj, prod_bind_ok]; dsimp only; rw [hbf_m_ok, bind_ok]
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0; rw [loop]; dsimp only
        rw [hbodyj, bind_ok]; exact hrest
    obtain ⟨bf_o, hbfo_ok, hbfo_c, hbfo_v⟩ := hfill_f 1024 0#usize (by decide) bf_z
      (fun idx => by simp only [hbf_zv, List.getElem_replicate]; exact quintic_zero_canon) (fun idx => by simp only [hbf_zv, List.getElem_replicate, quintic_zero_abs, map_zero]; rw [ite_eq_right (by simp)])
    have hdm1 : (alloc.vec.Vec.deref_mut cur).1.val = cur.val := rfl
    obtain ⟨s1, ri1, hpbf_ok, hri1_v, hs1_l, hs1_c, hs1_v⟩ :=
      push_batch_f_refines (alloc.vec.Vec.deref_mut cur).1 (by rw [hdm1]; exact hcur_l)
        (fun idx hidx => by simpa only [hdm1] using hcur_c idx (by simpa only [hdm1] using hidx))
        row_idx (by omega)
        (fun r hr1 hr2 c => by
          have : flatMat 600 3072 (alloc.vec.Vec.deref_mut cur).1.val (by rw [hdm1]; exact hcur_l) r c =
              flatMat 600 3072 cur.val hcur_l r c := rfl
          rw [this, hcur_v r c, ite_eq_right (by omega)])
        bf_o hbfo_c g_ext hg_c
    let cur1 := (alloc.vec.Vec.deref_mut cur).2 s1
    have hcur1_val : cur1.val = s1.val := rfl
    have hcur1_l : cur1.val.length = 600 * 3072 := by rw [hcur1_val]; exact hs1_l
    have hcur1_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur1.val hcur1_l r c = if r.val < ri1.val then targetM r c else 0 := fun r c => by
      have hEq : flatMat 600 3072 cur1.val hcur1_l r c = flatMat 600 3072 s1.val hs1_l r c := by
        unfold flatMat; simp only [hcur1_val]
      rw [hEq, hs1_v r c]
      by_cases hlt : r.val < row_idx.val
      · rw [dite_eq_right (by omega), ite_eq_left (by omega)]
        exact (hcur_v r c).trans (ite_eq_left hlt)
      · by_cases hmid : r.val < ri1.val
        · rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_left hmid]
          dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]; try simp only [toPoints5_g, toPoints5_alpha, toPoints5_beta, zk5_coord_eq_zk3]
          rw [ite_eq_left (show 572 ≤ r.val by omega)]; simp only [Equiv.coe_fn_mk, show ¬ r.val < 276 by omega, ↓reduceDIte, ↓reduceIte]
          rw [hg_v ⟨c.val / 1024, by omega⟩, hbfo_v ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩,
              ← mul_assoc, mul_comm (p.g _) (algebraMap F G 4), mul_assoc, coord_smul_four,
              show (r.val - 276) / 2 = 148 + 2 * d.val by omega, show r.val - row_idx.val = r.val % 2 by omega]
        · rw [dite_eq_right (by omega), ite_eq_right hmid]
          exact (hcur_v r c).trans (ite_eq_right hlt)
    -- Part B: fill buf_g with 4 * L_NK (toPoints5 p) (148 + 2*d + 1)
    obtain ⟨slg_z, hslg_ok, hslg_v⟩ := slice_fill_ok' Decic.Insts.CoreCloneClone (fun _ => rfl)
      (Array.to_slice_mut buf_g).1 Decic.ZERO (by rw [array_to_slice_mut_val, buf_g.property]; decide)
    let bg_z := (Array.to_slice_mut buf_g).2 slg_z
    have hbg_zv : bg_z.val = List.replicate 1024 Decic.ZERO := by
      rw [array_to_slice_mut_back_val buf_g slg_z (by rw [hslg_v, List.length_replicate, array_to_slice_mut_val, buf_g.property]), hslg_v, array_to_slice_mut_val, buf_g.property]; rfl
    have hfill_g : ∀ (rj : ℕ) (j : Usize) (_ : j.val + rj = 1024) (bg : Array Decic 1024#usize)
        (hbg_c : ∀ idx : Fin 1024, CanonG (bg.val[idx.val]'(by rw [bg.property]; exact idx.isLt)))
        (hbg_v : ∀ idx : Fin 1024, absG (bg.val[idx.val]'(by rw [bg.property]; exact idx.isLt)) =
          if idx.val < j.val then algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val + 1) idx.val else 0),
        ∃ bg_o : Array Decic 1024#usize,
          AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1 { start := j, «end» := 1024#usize } bg pa next_v d = Result.ok bg_o ∧
          (∀ idx : Fin 1024, CanonG (bg_o.val[idx.val]'(by rw [bg_o.property]; exact idx.isLt))) ∧
          ∀ idx : Fin 1024, absG (bg_o.val[idx.val]'(by rw [bg_o.property]; exact idx.isLt)) =
            algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val + 1) idx.val := by
      intro rj; induction rj with
      | zero =>
        intro j hj bg hbg_c hbg_v
        have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
        subst hje; refine ⟨bg, ?_, hbg_c, fun idx => (hbg_v idx).trans (ite_eq_left idx.isLt)⟩
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rj ihj =>
        intro j hj bg hbg_c hbg_v
        have hjlt : j.val < 1024 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnextj := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
        have hinner_t : ∀ (rt : ℕ) (t : Usize) (_ : t.val + rt = 4) (bg' : Array Decic 1024#usize)
            (hbg'_c : ∀ idx : Fin 1024, CanonG (bg'.val[idx.val]'(by rw [bg'.property]; exact idx.isLt)))
            (hbg'_v : ∀ idx : Fin 1024, absG (bg'.val[idx.val]'(by rw [bg'.property]; exact idx.isLt)) =
              if idx.val < j.val then algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val + 1) idx.val
              else if idx.val = j.val ∧ ((j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4 ∧ ((j.val / 4) % 4 + 8 - d.val) % 4 < t.val) then
                algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val + 1) idx.val
              else 0),
            ∃ bg_m : Array Decic 1024#usize,
              AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0 { start := t, «end» := 4#usize } bg' pa next_v d j = Result.ok bg_m ∧
              (∀ idx : Fin 1024, CanonG (bg_m.val[idx.val]'(by rw [bg_m.property]; exact idx.isLt))) ∧
              ∀ idx : Fin 1024, absG (bg_m.val[idx.val]'(by rw [bg_m.property]; exact idx.isLt)) =
                if idx.val < j1.val then algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val + 1) idx.val else 0 := by
          intro rt; induction rt with
          | zero =>
            intro t ht bg' hbg'_c hbg'_v
            have hte : t = 4#usize := UScalar.val_eq_imp _ _ (by change t.val = 4; omega)
            subst hte; refine ⟨bg', ?_, hbg'_c, fun idx => ?_⟩
            · unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0; rw [loop]; dsimp only
              unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
            · rw [hbg'_v idx]
              by_cases hlt : idx.val < j.val
              · rw [ite_eq_left hlt, ite_eq_left (by change idx.val < j.val + 1; omega)]
              · rw [ite_eq_right hlt]
                by_cases heq : idx.val = j.val
                · by_cases hrng : (j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4
                  · rw [ite_eq_left ⟨heq, hrng.1, hrng.2, Nat.mod_lt _ (by decide)⟩, ite_eq_left (show idx.val < j1.val by change idx.val < j.val + 1; omega)]
                  · rw [ite_eq_right (fun h => hrng ⟨h.2.1, h.2.2.1⟩), ite_eq_left (show idx.val < j1.val by change idx.val < j.val + 1; omega)]
                    unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      show (148 + 2 * d.val + 1 - 148) / 2 = d.val by omega, heq, ite_eq_right hrng, mul_zero]
                · rw [ite_eq_right (fun h => heq h.1), ite_eq_right (by change ¬ idx.val < j.val + 1; omega)]
          | succ rt iht =>
            intro t ht bg' hbg'_c hbg'_v
            have htlt : t.val < 4 := by omega
            let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
            have hnextt := usize_range_next_lt' t 4#usize (by change t.val < 4; exact htlt) (by decide)
            obtain ⟨jd4, hjd4_ok, hjd4_v⟩ := usize_div_ok' j 4#usize (by decide)
            obtain ⟨js, hjs_ok, hjs_v⟩ := usize_rem_ok' jd4 4#usize (by decide)
            obtain ⟨hp_ok, hp_v⟩ := hperm_val t htlt
            let sum_u := Usize.wrapping_add js (AspisV2Prover.weights.PERM.val[t.val]'(by rw [AspisV2Prover.weights.PERM.property]; exact htlt))
            have hsum_v : sum_u.val = (j.val / 4) % 4 + (4 - t.val) % 4 := by
              rw [usize_add_ok' _ _ (by rw [hjs_v, hjd4_v, hp_v]; change j.val / 4 % 4 + (4 - t.val) % 4 ≤ 2 ^ 30; omega), hjs_v, hjd4_v, hp_v]; rfl
            have huniq := perm_sum_unique ((j.val / 4) % 4) d.val (Nat.mod_lt _ (by decide)) hdlt t.val htlt
            by_cases hhit : sum_u = d
            · have hhit_v : (j.val / 4) % 4 + (4 - t.val) % 4 = d.val := by rw [← hsum_v, hhit]
              obtain ⟨hlo, hhi, hteq⟩ := huniq.mp hhit_v
              obtain ⟨jm4, hjm4_ok, hjm4_v⟩ := usize_rem_ok' j 4#usize (by decide)
              have hga := arr_idx' pa jm4 (by rw [pa.property, hjm4_v]; exact Nat.mod_lt _ (by decide))
              obtain ⟨jd16, hjd16_ok, hjd16_v⟩ := usize_div_ok' j 16#usize (by decide)
              let nx_idx := Usize.wrapping_add (Usize.wrapping_mul jd16 4#usize) t
              have hnxi_v : nx_idx.val = 4 * (j.val / 16) + t.val := by
                have h1 : (Usize.wrapping_mul jd16 4#usize).val = jd16.val * 4 := usize_mul_ok' jd16 4#usize (by rw [hjd16_v]; change j.val / 16 * 4 ≤ 2 ^ 30; omega)
                rw [usize_add_ok' _ t (by rw [h1, hjd16_v]; change j.val / 16 * 4 + t.val ≤ 2 ^ 30; omega), h1, hjd16_v]; change j.val / 16 * 4 + t.val = 4 * (j.val / 16) + t.val; omega
              have hgnx := vec_idx' next_v nx_idx (by rw [hnxi_v]; omega)
              obtain ⟨d2, hd2_ok, cd2, ad2⟩ := g_mul _ _ (hpa_c ⟨jm4.val, by rw [hjm4_v]; exact Nat.mod_lt _ (by decide)⟩) (hnext_c nx_idx.val (by rw [hnxi_v]; omega))
              obtain ⟨bg'', hup_b, hbg''v⟩ := arr_upd' bg' j d2 (by rw [bg'.property]; exact hjlt)
              have hd2_L : absG d2 = algebraMap F G 4 * L_NK (toPoints5 p) (148 + 2 * d.val + 1) j.val := by
                rw [ad2, hpa_v ⟨jm4.val, by rw [hjm4_v]; exact Nat.mod_lt _ (by decide)⟩, ha0]
                simp only [hjm4_v, show (4#usize).val = 4 from rfl, hnxi_v]
                rw [hnext_dual (4 * (j.val / 16) + t.val) (by omega), hteq]
                unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  show (148 + 2 * d.val + 1 - 148) / 2 = d.val by omega, ite_eq_left ⟨hlo, hhi⟩,
                  show j.val / 4 / 4 = j.val / 16 by omega]
                rw [map_ofNat (algebraMap F G) 4, div_eq_mul_inv]
                rw [mul_comm (4 : G) _, mul_assoc, mul_comm (4 : G)⁻¹, four_inv_mul_four_g, mul_one]
              obtain ⟨bg_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bg''
                (fun idx => by
                  simp only [hbg''v]
                  by_cases hi : idx.val = j.val
                  · simp only [hi, List.getElem_set_self]; exact cd2
                  · rw [List.getElem_set_ne (Ne.symm hi) _]; exact hbg'_c idx)
                (fun idx => by
                  simp only [hbg''v]
                  by_cases hi : idx.val = j.val
                  · simp only [hi, List.getElem_set_self, hd2_L, Nat.lt_irrefl, ↓reduceIte, true_and]
                    rw [ite_eq_left ⟨hlo, hhi, by change ((j.val / 4) % 4 + 8 - d.val) % 4 < t.val + 1; omega⟩]
                  · rw [List.getElem_set_ne (Ne.symm hi) _, hbg'_v idx]
                    by_cases hlt : idx.val < j.val
                    · rw [ite_eq_left hlt, ite_eq_left hlt]
                    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1)])
              refine ⟨bg_m, ?_, hc1, hv1⟩
              have hbodyt : AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body pa next_v d j { start := t, «end» := 4#usize } bg' =
                  Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bg'')) := by
                unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body
                rw [hnextt, prod_bind_ok]; dsimp only
                rw [hjd4_ok, bind_ok, hjs_ok, bind_ok, hp_ok, bind_ok, bind_lift]
                dsimp only [sum_u] at hhit; rw [ite_eq_left hhit, hjm4_ok, bind_ok, hga, bind_ok, hjd16_ok, bind_ok, bind_lift, bind_lift]
                dsimp only [nx_idx] at hgnx; rw [hgnx, bind_ok, hd2_ok, bind_ok, hup_b, bind_ok]
              unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0; rw [loop]; dsimp only
              rw [hbodyt, bind_ok]; exact hrest
            · have hne_v : (j.val / 4) % 4 + (4 - t.val) % 4 ≠ d.val := fun h => hhit (UScalar.val_eq_imp _ _ (by omega))
              obtain ⟨bg_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bg' hbg'_c (fun idx => by
                rw [hbg'_v idx]
                by_cases hlt : idx.val < j.val; · rw [ite_eq_left hlt, ite_eq_left hlt]
                · rw [ite_eq_right hlt, ite_eq_right hlt]
                  have hiff : (idx.val = j.val ∧ (j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4 ∧ ((j.val / 4) % 4 + 8 - d.val) % 4 < t.val) ↔
                      (idx.val = j.val ∧ (j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4 ∧ ((j.val / 4) % 4 + 8 - d.val) % 4 < t1.val) := by
                    change _ ↔ (_ ∧ _ ∧ _ ∧ _ < t.val + 1)
                    constructor
                    · rintro ⟨a1, a2, a3, a4⟩; exact ⟨a1, a2, a3, by omega⟩
                    · rintro ⟨a1, a2, a3, a4⟩
                      refine ⟨a1, a2, a3, ?_⟩
                      by_cases hteq : ((j.val / 4) % 4 + 8 - d.val) % 4 = t.val
                      · exact absurd (huniq.mpr ⟨a2, a3, hteq.symm⟩) hne_v
                      · omega
                  by_cases h : idx.val = j.val ∧ (j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4 ∧ ((j.val / 4) % 4 + 8 - d.val) % 4 < t.val
                  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))])
              refine ⟨bg_m, ?_, hc1, hv1⟩
              have hbodyt : AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body pa next_v d j { start := t, «end» := 4#usize } bg' =
                  Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bg')) := by
                unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body
                rw [hnextt, prod_bind_ok]; dsimp only
                rw [hjd4_ok, bind_ok, hjs_ok, bind_ok, hp_ok, bind_ok, bind_lift]
                dsimp only [sum_u] at hhit; rw [ite_eq_right hhit]
              unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0; rw [loop]; dsimp only
              rw [hbodyt, bind_ok]; exact hrest
        obtain ⟨bg_m, hbg_m_ok, hbgm_c, hbgm_v⟩ := hinner_t 4 0#usize (by decide) bg hbg_c (fun idx => by rw [hbg_v idx]; simp)
        obtain ⟨bg_o, hrest, hc1, hv1⟩ := ihj j1 (by change j.val + 1 + rj = 1024; omega) bg_m hbgm_c hbgm_v
        refine ⟨bg_o, ?_, hc1, hv1⟩
        have hbodyj : AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1.body pa next_v d { start := j, «end» := 1024#usize } bg =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, bg_m)) := by
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1.body
          rw [hnextj, prod_bind_ok]; dsimp only; rw [hbg_m_ok, bind_ok]
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1; rw [loop]; dsimp only
        rw [hbodyj, bind_ok]; exact hrest
    obtain ⟨bg_o, hbgo_ok, hbgo_c, hbgo_v⟩ := hfill_g 1024 0#usize (by decide) bg_z
      (fun idx => by simp only [hbg_zv, List.getElem_replicate]; exact g_zero_canon) (fun idx => by simp only [hbg_zv, List.getElem_replicate]; exact g_zero_abs)
    have hdm2 : (alloc.vec.Vec.deref_mut cur1).1.val = cur1.val := rfl
    obtain ⟨s2, ri2, hpbg_ok, hri2_v, hs2_l, hs2_c, hs2_v⟩ :=
      push_batch_g_refines (alloc.vec.Vec.deref_mut cur1).1 (by rw [hdm2]; exact hcur1_l)
        (fun idx hidx => by simpa only [hdm2, hcur1_val] using hs1_c idx (by simpa only [hdm2, hcur1_val] using hidx))
        ri1 (by omega)
        (fun r hr1 hr2 c => by
          have : flatMat 600 3072 (alloc.vec.Vec.deref_mut cur1).1.val (by rw [hdm2]; exact hcur1_l) r c =
              flatMat 600 3072 cur1.val hcur1_l r c := rfl
          rw [this, hcur1_v r c, ite_eq_right (by omega)])
        bg_o hbgo_c g_ext hg_c
    let cur2 := (alloc.vec.Vec.deref_mut cur1).2 s2
    have hcur2_val : cur2.val = s2.val := rfl
    have hcur2_l : cur2.val.length = 600 * 3072 := by rw [hcur2_val]; exact hs2_l
    have hcur2_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur2.val hcur2_l r c = if r.val < ri2.val then targetM r c else 0 := fun r c => by
      have hEq : flatMat 600 3072 cur2.val hcur2_l r c = flatMat 600 3072 s2.val hs2_l r c := by
        unfold flatMat; simp only [hcur2_val]
      rw [hEq, hs2_v r c]
      by_cases hlt : r.val < ri1.val
      · rw [dite_eq_right (by omega), ite_eq_left (by omega)]
        exact (hcur1_v r c).trans (ite_eq_left hlt)
      · by_cases hmid : r.val < ri2.val
        · rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_left hmid]
          dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]; try simp only [toPoints5_g, toPoints5_alpha, toPoints5_beta, zk5_coord_eq_zk3]
          rw [ite_eq_left (show 572 ≤ r.val by omega)]; simp only [Equiv.coe_fn_mk, show ¬ r.val < 276 by omega, ↓reduceDIte, ↓reduceIte]
          rw [hg_v ⟨c.val / 1024, by omega⟩, hbgo_v ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩,
              ← mul_assoc, mul_comm (p.g _) (algebraMap F G 4), mul_assoc, coord_smul_four,
              show (r.val - 276) / 2 = 148 + 2 * d.val + 1 by omega, show r.val - ri1.val = r.val % 2 by omega]
        · rw [dite_eq_right (by omega), ite_eq_right hmid]
          exact (hcur1_v r c).trans (ite_eq_right hlt)
    obtain ⟨m5, hrest, hm5_l, hm5_c, hm5_v⟩ :=
      ih d1 (by change d.val + 1 + rem = 7; omega) cur2 hcur2_l
        (fun idx hidx => by simpa only [hcur2_val] using hs2_c idx (by simpa only [hcur2_val] using hidx))
        ri2 (by change ri2.val = 572 + 4 * (d.val + 1); omega) hcur2_v bf_o bg_o
    refine ⟨m5, ?_, hm5_l, hm5_c, hm5_v⟩
    have hbody : AspisV2Prover.f5w24_rank.ranks_joint_g_loop6.body relation_weights g_ext pa next_v
        { start := d, «end» := 7#usize } cur row_idx buf_f buf_g =
        Result.ok (ControlFlow.cont ({ start := d1, «end» := 7#usize }, cur2, ri2, bf_o, bg_o)) := by
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6.body
      rw [hnext, prod_bind_ok]; dsimp only
      rw [bind_lift]
      have hslf_ok' : core.slice.Slice.fill Quintic.Insts.CoreCloneClone buf_f.to_slice Quintic.ZERO = Result.ok slf_z := hslf_ok
      have hslg_ok' : core.slice.Slice.fill Decic.Insts.CoreCloneClone buf_g.to_slice Decic.ZERO = Result.ok slg_z := hslg_ok
      change (do let sl1 ← core.slice.Slice.fill Quintic.Insts.CoreCloneClone buf_f.to_slice Quintic.ZERO
                 let buf_f2 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0 { start := 0#usize, «end» := 1024#usize } relation_weights (buf_f.from_slice sl1) d
                 let (s2, back) ← lift cur.deref_mut
                 let (s3, row_idx1) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f s2 row_idx buf_f2 g_ext
                 let (s4, back1) ← lift (Array.to_slice_mut buf_g)
                 let s5 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone s4 Decic.ZERO
                 let buf_g2 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1 { start := 0#usize, «end» := 1024#usize } (back1 s5) pa next_v d
                 let (s6, back2) ← lift (back s3).deref_mut
                 let (s7, row_idx2) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g s6 row_idx1 buf_g2 g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), back2 s7, row_idx2, buf_f2, buf_g2))) = _
      rw [hslf_ok']; refine (bind_ok slf_z _).trans ?_
      dsimp only [bf_z] at hbfo_ok
      rw [show buf_f.from_slice slf_z = (Array.to_slice_mut buf_f).2 slf_z from rfl, hbfo_ok]
      refine (bind_ok bf_o _).trans ?_; refine (bind_lift _ _).trans ?_
      have hpbf_ok' : AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f cur.slice row_idx bf_o g_ext = Result.ok (s1, ri1) := hpbf_ok
      change (do let (s3, row_idx1) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f cur.slice row_idx bf_o g_ext
                 let (s4, back1) ← lift (Array.to_slice_mut buf_g)
                 let s5 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone s4 Decic.ZERO
                 let buf_g2 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1 { start := 0#usize, «end» := 1024#usize } (back1 s5) pa next_v d
                 let (s6, back2) ← lift (cur.deref_mut.2 s3).deref_mut
                 let (s7, row_idx2) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g s6 row_idx1 buf_g2 g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), back2 s7, row_idx2, bf_o, buf_g2))) = _
      rw [hpbf_ok']; refine (bind_ok (s1, ri1) _).trans ?_
      change (do let (s4, back1) ← lift (Array.to_slice_mut buf_g)
                 let s5 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone s4 Decic.ZERO
                 let buf_g2 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1 { start := 0#usize, «end» := 1024#usize } (back1 s5) pa next_v d
                 let (s6, back2) ← lift cur1.deref_mut
                 let (s7, row_idx2) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g s6 ri1 buf_g2 g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), back2 s7, row_idx2, bf_o, buf_g2))) = _
      refine (bind_lift _ _).trans ?_
      change (do let s5 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone buf_g.to_slice Decic.ZERO
                 let buf_g2 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1 { start := 0#usize, «end» := 1024#usize } (buf_g.from_slice s5) pa next_v d
                 let (s6, back2) ← lift cur1.deref_mut
                 let (s7, row_idx2) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g s6 ri1 buf_g2 g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), back2 s7, row_idx2, bf_o, buf_g2))) = _
      rw [hslg_ok']; refine (bind_ok slg_z _).trans ?_
      dsimp only [bg_z] at hbgo_ok
      rw [show buf_g.from_slice slg_z = (Array.to_slice_mut buf_g).2 slg_z from rfl, hbgo_ok]
      refine (bind_ok bg_o _).trans ?_; refine (bind_lift _ _).trans ?_
      have hpbg_ok' : AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g cur1.slice ri1 bg_o g_ext = Result.ok (s2, ri2) := hpbg_ok
      change (do let (s7, row_idx2) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g cur1.slice ri1 bg_o g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), cur1.deref_mut.2 s7, row_idx2, bf_o, bg_o))) = _
      rw [hpbg_ok']
      exact bind_ok (s2, ri2) _
    unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop6; rw [loop]; dsimp only
    rw [hbody, bind_ok]; exact hrest

theorem ranks_joint_g_nk_refines (hclr : VecClearSpec) (hrc : RangeContainsUsizeSpec) (hrev : U32ReverseBitsExactSpec) (p : Points)
    (w : AspisV2Prover.f5w24_weights.PointWeightsF5W24) (zs : Fin 3 → F × F)
    (hw : PointWeightsInv p.x zs w)
    (hzs : ∀ q : Fin 3,
      let t := p.t q
      zs q = ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)))
    (relation_weights : Slice Quintic) (hrw_len : relation_weights.val.length = 1024)
    (hrw_c : ∀ j (hj : j < relation_weights.val.length), CanonF (relation_weights.val[j]'hj))
    (hrw_v : ∀ j : Fin 1024,
      algebraMap F G (absF (relation_weights.val[j.val]'(by omega))) = dualWeight_NK (toPoints5 p) j.val)
    (g_ext : Array Decic 3#usize)
    (hg_c : ∀ k : Fin 3, CanonG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt)))
    (hg_v : ∀ k : Fin 3, absG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt)) = p.g k)
    (alpha : Array Decic 2#usize)
    (ha_c : ∀ k : Fin 2, CanonG (alpha.val[k.val]'(by rw [alpha.property]; exact k.isLt)))
    (ha0 : absG (alpha.val[0]'(by rw [alpha.property]; decide)) = p.alpha)
    (ha1 : absG (alpha.val[1]'(by rw [alpha.property]; decide)) = p.beta)
    (queries : Slice U32) (hqlen : queries.val.length = 21)
    (hq_lt : ∀ qi : Fin 21, (queries.val[qi.val]'(by omega)).val < 2097152)
    (hq_node : ∀ qi : Fin 21,
      2 * (V2.ZK3.Honest.Trial.Domain.factored (queries.val[qi.val]'(by omega)).val).1 ^ 2 - 1 = p.node qi) :
    ∃ r : Array Usize 4#usize,
      AspisV2ProverPin8.f5w24_rank.ranks_joint_g w relation_weights g_ext alpha queries = Result.ok r ∧
      (r.val[0]'(by rw [r.property]; decide)).val = Module.finrank F (spareDNK (blocksNK (toPoints5 p))) ∧
      (r.val[1]'(by rw [r.property]; decide)).val = Module.finrank F (allDNK (blocksNK (toPoints5 p))) ∧
      (r.val[2]'(by rw [r.property]; decide)).val = Module.finrank F (LinearMap.range (blocksNK (toPoints5 p)).random) ∧
      (r.val[3]'(by rw [r.property]; decide)).val = Module.finrank F (LinearMap.range (blocksNK (toPoints5 p)).whole) := by
  let _ := hrev
  have hw_raw : ∀ (k j : Usize) (hk : k.val < 8) (hj : j.val < 1024),
      ∃ q : Quintic, AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw w k j = Result.ok q ∧
        CanonF q ∧ absF q = W_NK (toPoints5 p) k.val j.val := fun k j hk hj => by
    obtain ⟨q, hok, cq, aq⟩ := point_weights_raw_nk_refines p.x zs w hw k j hk hj
    refine ⟨q, hok, cq, aq.trans (rawWeightFNK_eq_W_NK (toPoints5 p) zs hzs k.val j.val hk hj)⟩
  -- Loop 0: active[j] = !inactiveBoolNK j, na = 213, ns = 280
  have hloop0 : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024)
      (act : Array Bool 1024#usize) (na ns : I32)
      (hact : ∀ t (ht : t < j.val), act.val[t]'(by rw [act.property]; change t < 1024; omega) = !inactiveBoolNK t)
      (hna : na.val = ((List.range j.val).filter (fun t => !inactiveBoolNK t)).length)
      (hns : ns.val = ((List.range j.val).filter V2.ZK3.Concrete.selected).length),
      ∃ act1 : Array Bool 1024#usize,
        AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop0 { start := j, «end» := 1024#usize } w act na ns =
          Result.ok (act1, 215#i32, 280#i32) ∧
        ∀ t (ht : t < 1024), act1.val[t]'(by rw [act1.property]; exact ht) = !inactiveBoolNK t := by
    intro rem; induction rem with
    | zero =>
      intro j hj act na ns hact hna hns
      have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje
      have hnae : na = 215#i32 := IScalar.val_eq_imp _ _ (by
        rw [hna]; change ((List.range 1024).filter (fun t => !inactiveBoolNK t)).length = (215 : ℤ)
        rw [V2Model.NK.Rank.activeCountNK]; rfl)
      have hnse : ns = 280#i32 := IScalar.val_eq_imp _ _ (by
        rw [hns]; change ((List.range 1024).filter V2.ZK3.Concrete.selected).length = (280 : ℤ)
        rw [concrete_selected_count]; rfl)
      subst hnae; subst hnse
      refine ⟨act, ?_, fun t ht => hact t ht⟩
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop0; rw [loop]; dsimp only
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop0.body; simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_f5w24_rank_selected]; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj act na ns hact hna hns
      have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      obtain ⟨q, hq_ok, cq, aq⟩ := hw_raw 0#usize j (by decide) hjlt
      have heq0 := quintic_eq_refines q Quintic.ZERO cq quintic_zero_canon
      rw [quintic_zero_abs, aq] at heq0
      have hb_eq : decide (W_NK (toPoints5 p) 0 j.val = 0) = !inactiveBoolNK j.val := by
        unfold W_NK; simp only [zk5_leaf_eq_zk3]; simp only [↓reduceIte]
        cases hin : inactiveBoolNK j.val
        · simp
        · simp only [↓reduceIte, Bool.not_true]; exact decide_eq_false one_ne_zero
      have hb_eq' : decide (W_NK (toPoints5 p) (0#usize).val j.val = 0) = !inactiveBoolNK j.val := hb_eq
      rw [hb_eq'] at heq0
      obtain ⟨act_m, hup_a, hact_mv⟩ := arr_upd' act j (!inactiveBoolNK j.val) (by rw [act.property]; exact hjlt)
      have hga := arr_idx' act_m j (by rw [act_m.property]; exact hjlt)
      have hga_v : act_m.val[j.val]'(by rw [act_m.property]; exact hjlt) = !inactiveBoolNK j.val := by simp [hact_mv]
      have hsel_j := selected_refines hrc j
      let na1 : I32 := if !inactiveBoolNK j.val then I32.wrapping_add na 1#i32 else na
      let ns1 : I32 := if selected j.val then I32.wrapping_add ns 1#i32 else ns
      have hna_le : ((List.range j.val).filter (fun t => !inactiveBoolNK t)).length ≤ 1024 := by
        calc _ ≤ (List.range j.val).length := List.length_filter_le _ _
          _ = j.val := List.length_range
          _ ≤ 1024 := by omega
      have hns_le : ((List.range j.val).filter V2.ZK3.Concrete.selected).length ≤ 1024 := by
        calc _ ≤ (List.range j.val).length := List.length_filter_le _ _
          _ = j.val := List.length_range
          _ ≤ 1024 := by omega
      have hbmod_nat : ∀ z : ℤ, 0 ≤ z → z < 2 ^ 31 → z.bmod (2 ^ 32) = z := fun z h0 h1 => by
        unfold Int.bmod; rw [Int.emod_eq_of_lt h0 (by omega)]; rw [ite_eq_left (by omega)]
      have hna1_v : na1.val = ((List.range j1.val).filter (fun t => !inactiveBoolNK t)).length := by
        change na1.val = ((List.range (j.val + 1)).filter (fun t => !inactiveBoolNK t)).length
        rw [List.range_succ, List.filter_append, List.length_append]
        cases hin : inactiveBoolNK j.val
        · simp only [na1, hin, Bool.not_false, ↓reduceIte, List.filter_cons_of_pos, List.filter_nil, List.length_singleton]
          have hadd : (I32.wrapping_add na 1#i32).val = na.val + 1 := by
            rw [I32.wrapping_add_val_eq]
            change (na.val + 1).bmod (2 ^ 32) = na.val + 1
            exact hbmod_nat _ (by omega) (by omega)
          rw [hadd, hna]; omega
        · simp [na1, hin, hna]
      have hns1_v : ns1.val = ((List.range j1.val).filter V2.ZK3.Concrete.selected).length := by
        change ns1.val = ((List.range (j.val + 1)).filter V2.ZK3.Concrete.selected).length
        rw [List.range_succ, List.filter_append, List.length_append]
        cases hse : selected j.val
        · simp [ns1, hse, hns]
        · simp only [ns1, hse, ↓reduceIte, List.filter_cons_of_pos, List.filter_nil, List.length_singleton]
          have hadd : (I32.wrapping_add ns 1#i32).val = ns.val + 1 := by
            rw [I32.wrapping_add_val_eq]
            change (ns.val + 1).bmod (2 ^ 32) = ns.val + 1
            exact hbmod_nat _ (by omega) (by omega)
          rw [hadd, hns]; omega
      obtain ⟨act1, hrest, hact1⟩ := ih j1 (by change j.val + 1 + rem = 1024; omega) act_m na1 ns1
        (fun t ht => by
          simp only [hact_mv]; by_cases htj : t = j.val
          · simp only [htj, List.getElem_set_self]
          · rw [List.getElem_set_ne (Ne.symm htj) _]; exact hact t (by change t < j.val + 1 at ht; omega))
        hna1_v hns1_v
      refine ⟨act1, ?_, hact1⟩
      have hbody : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop0.body w { start := j, «end» := 1024#usize } act na ns =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, act_m, na1, ns1)) := by
        unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop0.body; simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_f5w24_rank_selected]
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hq_ok, bind_ok, heq0, bind_ok, hup_a, bind_ok, hga, bind_ok, hga_v]
        have hna_step : (if (!inactiveBoolNK j.val) = true then Result.ok (I32.wrapping_add na 1#i32) else Result.ok na) = Result.ok na1 := by
          cases hin : inactiveBoolNK j.val <;> simp [na1, hin]
        cases hin : inactiveBoolNK j.val <;> simp only [hin, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok, na1, hsel_j]
        · cases hse : V2.ZK3.Concrete.selected j.val <;> simp [ns1, hse, bind_lift] <;> rfl
        · cases hse : V2.ZK3.Concrete.selected j.val <;> simp [ns1, hse, bind_lift] <;> rfl
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨active1, hloop0_ok, hact1_v⟩ := hloop0 1024 0#usize (by decide) (Array.repeat 1024#usize false) 0#i32 0#i32
    (fun _ h => by simp at h) (by simp) (by simp)
  -- Loop 1: disjointness of selected and active1
  have hloop1 : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024),
      AspisV2Prover.f5w24_rank.ranks_joint_g_loop1 { start := j, «end» := 1024#usize } active1 = Result.ok () := by
    intro rem; induction rem with
    | zero =>
      intro j hj; have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje; unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop1; rw [loop]
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop1.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj; have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      have hsel_j := selected_refines hrc j
      have hbody : AspisV2Prover.f5w24_rank.ranks_joint_g_loop1.body active1 { start := j, «end» := 1024#usize } =
          Result.ok (ControlFlow.cont { start := j1, «end» := 1024#usize }) := by
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop1.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hsel_j, bind_ok]
        cases hse : V2.ZK3.Concrete.selected j.val
        · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [↓reduceIte, arr_idx' active1 j (by rw [active1.property]; exact hjlt), bind_ok, hact1_v j.val hjlt]
          have hin : inactiveBoolNK j.val = true :=
            V2Model.NK.Rank.selected_inactiveNK ⟨j.val, hjlt⟩ hse
          simp only [hin, Bool.not_true, massert]; rw [show (if ¬false = true then Result.ok () else Result.fail Error.assertionFailure) = Result.ok () from rfl, bind_ok]
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop1; rw [loop]
      rw [hbody, bind_ok]; exact ih j1 (by change j.val + 1 + rem = 1024; omega)
  have hloop1_ok := hloop1 1024 0#usize (by decide)
  -- Allocate m (600 * 3072 = 1843200 Quintic.ZERO)
  let total_u : Usize := Usize.wrapping_mul 600#usize AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
  have htotal_v : total_u.val = 600 * 3072 := by
    dsimp only [total_u]; unfold AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
    exact usize_mul_ok' 600#usize 3072#usize (by decide)
  obtain ⟨m0, hm0_ok, hm0_v⟩ := vec_from_elem_ok' Quintic.Insts.CoreCloneClone (fun _ => rfl) Quintic.ZERO total_u (by omega)
  have hm0_l : m0.val.length = 600 * 3072 := by rw [hm0_v, List.length_replicate, htotal_v]
  have hm0_c : ∀ idx (hidx : idx < m0.val.length), CanonF (m0.val[idx]'hidx) := fun idx hidx => by
    simp only [hm0_v, List.getElem_replicate]; exact quintic_zero_canon
  have hm0_z : ∀ (r : Fin 600) (c : Fin 3072), flatMat 600 3072 m0.val hm0_l r c = 0 := fun r c => by
    simp only [flatMat, hm0_v, List.getElem_replicate]; exact quintic_zero_abs
  -- powers_g 4 alpha[0] and alpha[1]
  have hga0 := arr_idx' alpha 0#usize (by rw [alpha.property]; decide)
  have hga1 := arr_idx' alpha 1#usize (by rw [alpha.property]; decide)
  obtain ⟨pa, hpa_ok, hpa_c, hpa_v⟩ := powers_g_4_refines _ (ha_c 0)
  obtain ⟨pb, hpb_ok, hpb_c, hpb_v⟩ := powers_g_4_refines _ (ha_c 1)
  -- Helper: target entry of the 600 × 3072 matrix M
  let targetM (r : Fin 600) (c : Fin 3072) : F := jointRowScale r * jointMatrixNK (toPoints5 p) (jointRowPerm r) c
  -- Loop 2: rows 0..23 (k = 0..7, push_indiv)
  have hloop2 : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 8)
      (cur : alloc.vec.Vec Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (row_idx : Usize) (hri : row_idx.val = 3 * k.val)
      (hcur_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur.val hcur_l r c = if r.val < row_idx.val then targetM r c else 0)
      (buf_f : Array Quintic 1024#usize),
      ∃ (m1 : alloc.vec.Vec Quintic) (buf_f1 : Array Quintic 1024#usize),
        AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2 { start := k, «end» := 8#usize } w cur row_idx buf_f =
          Result.ok (m1, 24#usize, buf_f1) ∧
        ∃ hm1_l : m1.val.length = 600 * 3072,
        (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 m1.val hm1_l r c = if r.val < 24 then targetM r c else 0 := by
    intro rem; induction rem with
    | zero =>
      intro k hk cur hcur_l hcur_c row_idx hri hcur_v buf_f
      have hke : k = 8#usize := UScalar.val_eq_imp _ _ (by change k.val = 8; omega)
      have hre : row_idx = 24#usize := UScalar.val_eq_imp _ _ (by change row_idx.val = 24; omega)
      subst hke; subst hre
      refine ⟨cur, buf_f, ?_, hcur_l, hcur_c, hcur_v⟩
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2; rw [loop]
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2.body; simp only [eq_f5w24_rank_ranks_joint_g_push_indiv]; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro k hk cur hcur_l hcur_c row_idx hri hcur_v buf_f
      have hklt : k.val < 8 := by omega
      let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' k 8#usize (by change k.val < 8; exact hklt) (by decide)
      -- Inner loop fills buf_f[j] = w.raw(k, j)
      have hfill : ∀ (rj : ℕ) (j : Usize) (_ : j.val + rj = 1024) (bf : Array Quintic 1024#usize)
          (hbf_c : ∀ t (ht : t < j.val), CanonF (bf.val[t]'(by rw [bf.property]; change t < 1024; omega)))
          (hbf_v : ∀ t (ht : t < j.val), absF (bf.val[t]'(by rw [bf.property]; change t < 1024; omega)) = W_NK (toPoints5 p) k.val t),
          ∃ bf1 : Array Quintic 1024#usize,
            AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2_loop0 { start := j, «end» := 1024#usize } w bf k = Result.ok bf1 ∧
            (∀ t : Fin 1024, CanonF (bf1.val[t.val]'(by rw [bf1.property]; exact t.isLt))) ∧
            ∀ t : Fin 1024, absF (bf1.val[t.val]'(by rw [bf1.property]; exact t.isLt)) = W_NK (toPoints5 p) k.val t.val := by
        intro rj; induction rj with
        | zero =>
          intro j hj bf hbf_c hbf_v
          have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
          subst hje; refine ⟨bf, ?_, fun t => hbf_c t.val t.isLt, fun t => hbf_v t.val t.isLt⟩
          unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2_loop0; rw [loop]; dsimp only
          unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
        | succ rj ihj =>
          intro j hj bf hbf_c hbf_v
          have hjlt : j.val < 1024 := by omega
          let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
          have hnextj := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
          obtain ⟨q, hq_ok, cq, aq⟩ := hw_raw k j hklt hjlt
          obtain ⟨bf_m, hup_b, hbf_mv⟩ := arr_upd' bf j q (by rw [bf.property]; exact hjlt)
          obtain ⟨bf1, hrest, hc1, hv1⟩ := ihj j1 (by change j.val + 1 + rj = 1024; omega) bf_m
            (fun t ht => by
              simp only [hbf_mv]
              by_cases htj : t = j.val
              · simp only [htj, List.getElem_set_self]; exact cq
              · rw [List.getElem_set_ne (Ne.symm htj) _]; exact hbf_c t (by change t < j.val + 1 at ht; omega))
            (fun t ht => by
              simp only [hbf_mv]
              by_cases htj : t = j.val
              · simp only [htj, List.getElem_set_self]; exact aq
              · rw [List.getElem_set_ne (Ne.symm htj) _]; exact hbf_v t (by change t < j.val + 1 at ht; omega))
          refine ⟨bf1, ?_, hc1, hv1⟩
          have hbodyj : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2_loop0.body w k { start := j, «end» := 1024#usize } bf =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, bf_m)) := by
            unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2_loop0.body
            rw [hnextj, prod_bind_ok]; dsimp only; rw [hq_ok, bind_ok, hup_b, bind_ok]
          unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2_loop0; rw [loop]; dsimp only
          rw [hbodyj, bind_ok]; exact hrest
      obtain ⟨bf1, hbf1_ok, hbf1_c, hbf1_v⟩ := hfill 1024 0#usize (by decide) buf_f (fun _ h => by simp at h) (fun _ h => by simp at h)
      have hdm : (alloc.vec.Vec.deref_mut cur).1.val = cur.val := rfl
      obtain ⟨s1, ri1, hpi_ok, hri1_v, hs1_l, hs1_c, hs1_v⟩ :=
        push_indiv_refines (alloc.vec.Vec.deref_mut cur).1 (by rw [hdm]; exact hcur_l)
          (fun idx hidx => by simpa only [hdm] using hcur_c idx (by simpa only [hdm] using hidx))
          row_idx (by omega)
          (fun r hr1 hr2 c => by
            have : flatMat 600 3072 (alloc.vec.Vec.deref_mut cur).1.val (by rw [hdm]; exact hcur_l) r c =
                flatMat 600 3072 cur.val hcur_l r c := rfl
            rw [this, hcur_v r c, ite_eq_right (by omega)])
          bf1 hbf1_c
      let cur1 := (alloc.vec.Vec.deref_mut cur).2 s1
      have hcur1_val : cur1.val = s1.val := rfl
      have hcur1_l : cur1.val.length = 600 * 3072 := by rw [hcur1_val]; exact hs1_l
      have hcur1_v : ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 cur1.val hcur1_l r c = if r.val < ri1.val then targetM r c else 0 := fun r c => by
        have hEq : flatMat 600 3072 cur1.val hcur1_l r c = flatMat 600 3072 s1.val hs1_l r c := by
          unfold flatMat; simp only [hcur1_val]
        rw [hEq, hs1_v r c]
        by_cases hlt : r.val < row_idx.val
        · rw [dite_eq_right (by omega), ite_eq_left (by omega)]
          exact (hcur_v r c).trans (ite_eq_left hlt)
        · by_cases hmid : r.val < ri1.val
          · rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_left hmid]
            dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]; try simp only [toPoints5_g, toPoints5_alpha, toPoints5_beta, zk5_coord_eq_zk3]
            rw [ite_eq_right (show ¬ 572 ≤ r.val by omega), one_mul]; simp only [Equiv.coe_fn_mk, show r.val < 276 by omega, ↓reduceDIte, show 92 * (r.val % 3) + r.val / 3 < 276 by omega, ↓reduceIte]
            have hd : (92 * (r.val % 3) + r.val / 3) / 92 = r.val % 3 := by
              rw [Nat.mul_add_div (by decide : 0 < 92), Nat.div_eq_of_lt (by omega : r.val / 3 < 92), add_zero]
            have hm : (92 * (r.val % 3) + r.val / 3) % 92 = r.val / 3 := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r.val / 3 < 92)]
            have hrdiv : r.val / 3 = k.val := by omega
            have hrmod : r.val % 3 = r.val - row_idx.val := by omega
            rw [hd, hm, hrdiv, hrmod]
            by_cases hcol : c.val / 1024 = r.val - row_idx.val
            · rw [ite_eq_left hcol, ite_eq_left hcol.symm]; exact hbf1_v ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
            · rw [ite_eq_right hcol, ite_eq_right (Ne.symm hcol)]
          · rw [dite_eq_right (by omega), ite_eq_right hmid]
            exact (hcur_v r c).trans (ite_eq_right hlt)
      obtain ⟨m1, bf_o, hrest, hm1_l, hm1_c, hm1_v⟩ :=
        ih k1 (by change k.val + 1 + rem = 8; omega) cur1 hcur1_l
          (fun idx hidx => by simpa only [hcur1_val] using hs1_c idx (by simpa only [hcur1_val] using hidx))
          ri1 (by change ri1.val = 3 * (k.val + 1); omega) hcur1_v bf1
      refine ⟨m1, bf_o, ?_, hm1_l, hm1_c, hm1_v⟩
      have hbody : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2.body w { start := k, «end» := 8#usize } cur row_idx buf_f =
          Result.ok (ControlFlow.cont ({ start := k1, «end» := 8#usize }, cur1, ri1, bf1)) := by
        unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2.body; simp only [eq_f5w24_rank_ranks_joint_g_push_indiv]
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hbf1_ok, bind_ok, bind_lift]
        have hpi_ok' : AspisV2Prover.f5w24_rank.ranks_joint_g.push_indiv cur.slice row_idx bf1 = Result.ok (s1, ri1) := hpi_ok
        change (do let (s1, row_idx1) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_indiv cur.slice row_idx bf1
                   Result.ok (ControlFlow.cont (({ start := k1, «end» := 8#usize } : core.ops.range.Range Usize), cur.deref_mut.2 s1, row_idx1, bf1))) = _
        rw [hpi_ok']
        exact bind_ok (s1, ri1) _
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨m1, bf1, hloop2_ok, hm1_l, hm1_c, hm1_v⟩ :=
    hloop2 8 0#usize (by decide) m0 hm0_l hm0_c 0#usize (by simp) (fun r c => by rw [hm0_z r c]; simp)
      (Array.repeat 1024#usize Quintic.ZERO)
  -- Loop 3: rows 24..275 (qi = 0..20, s = 0..3, push_indiv)
  have hloop3 : ∀ (rem : ℕ) (qi : Usize) (_ : qi.val + rem = 21)
      (cur : alloc.vec.Vec Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (row_idx : Usize) (hri : row_idx.val = 24 + 12 * qi.val)
      (hcur_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur.val hcur_l r c = if r.val < row_idx.val then targetM r c else 0)
      (buf_f : Array Quintic 1024#usize),
      ∃ (m2 : alloc.vec.Vec Quintic) (buf_f2 : Array Quintic 1024#usize),
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop3 { start := qi, «end» := Slice.len queries } queries cur row_idx buf_f =
          Result.ok (m2, 276#usize, buf_f2) ∧
        ∃ hm2_l : m2.val.length = 600 * 3072,
        (∀ idx (hidx : idx < m2.val.length), CanonF (m2.val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 m2.val hm2_l r c = if r.val < 276 then targetM r c else 0 := by
    intro rem; induction rem with
    | zero =>
      intro qi hqi cur hcur_l hcur_c row_idx hri hcur_v buf_f
      have hqe : qi = Slice.len queries := UScalar.val_eq_imp _ _ (by change qi.val = queries.val.length; omega)
      have hre : row_idx = 276#usize := UScalar.val_eq_imp _ _ (by change row_idx.val = 276; omega)
      subst hqe; subst hre
      refine ⟨cur, buf_f, ?_, hcur_l, hcur_c, hcur_v⟩
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3; rw [loop]; dsimp only
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro qi hqi cur hcur_l hcur_c row_idx hri hcur_v buf_f
      have hqlt : qi.val < 21 := by omega
      let qi1 : Usize := UScalar.ofNatCore (qi.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' qi (Slice.len queries) (by change qi.val < queries.val.length; omega)
        (by simp [Slice.len, hqlen])
      have hgu := sl_idx' queries qi (by omega)
      let u := queries.val[qi.val]'(by omega)
      let iu := UScalar.cast .Usize u
      have hiu_v : iu.val = u.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (le_of_lt (Nat.lt_trans (hq_lt ⟨qi.val, hqlt⟩) (by decide))))
      have hfi_lt : iu.val < 2097152 := by rw [hiu_v]; exact hq_lt ⟨qi.val, hqlt⟩
      let fi : AspisV2Prover.aspis_core.r0.domain.FibreIndex := iu
      have hfi_ok : AspisV2Prover.aspis_core.r0.domain.FibreIndex.new iu = Result.ok (core.result.Result.Ok fi) := V2.ProverRefine4.fibre_index_new_ok iu hfi_lt
      have hfi_v : fi.val = iu.val := rfl
      have hunw_fi : core.result.Result.unwrap AspisV2Prover.aspis_core.r0.Error.Insts.CoreFmtDebug (core.result.Result.Ok fi) = Result.ok fi := rfl
      obtain ⟨ln, hln_ok, cln, aln⟩ := fast_domain_line_node_refines fi hfi_lt
      have haln_p : absM31 ln = p.node ⟨qi.val, hqlt⟩ := by rw [aln, hfi_v, hiu_v]; exact hq_node ⟨qi.val, hqlt⟩
      obtain ⟨base_v, hbase_ok, hbase_l, hbase_c, hbase_v⟩ := basis_m31_refines ln cln
      -- Inner loop over s = 0..3
      have hinner_s : ∀ (rs : ℕ) (s : Usize) (_ : s.val + rs = 4)
          (c_s : alloc.vec.Vec Quintic) (hcs_l : c_s.val.length = 600 * 3072)
          (hcs_c : ∀ idx (hidx : idx < c_s.val.length), CanonF (c_s.val[idx]'hidx))
          (ri_s : Usize) (hris : ri_s.val = 24 + 12 * qi.val + 3 * s.val)
          (hcs_v : ∀ (r : Fin 600) (c : Fin 3072),
            flatMat 600 3072 c_s.val hcs_l r c = if r.val < ri_s.val then targetM r c else 0)
          (bf_s : Array Quintic 1024#usize),
          ∃ (c_o : alloc.vec.Vec Quintic) (ri_o : Usize) (bf_o : Array Quintic 1024#usize),
            AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0 { start := s, «end» := 4#usize } c_s ri_s bf_s base_v =
              Result.ok (c_o, ri_o, bf_o) ∧
            ri_o.val = 24 + 12 * (qi.val + 1) ∧
            ∃ hco_l : c_o.val.length = 600 * 3072,
            (∀ idx (hidx : idx < c_o.val.length), CanonF (c_o.val[idx]'hidx)) ∧
            ∀ (r : Fin 600) (c : Fin 3072),
              flatMat 600 3072 c_o.val hco_l r c = if r.val < ri_o.val then targetM r c else 0 := by
        intro rs; induction rs with
        | zero =>
          intro s hs c_s hcs_l hcs_c ri_s hris hcs_v bf_s
          have hse : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
          subst hse; refine ⟨c_s, ri_s, bf_s, ?_, by omega, hcs_l, hcs_c, hcs_v⟩
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0; rw [loop]
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0.body; dsimp only; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
        | succ rs ihs =>
          intro s hs c_s hcs_l hcs_c ri_s hris hcs_v bf_s
          have hslt : s.val < 4 := by omega
          let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega))
          have hnexts := usize_range_next_lt' s 4#usize (by change s.val < 4; exact hslt) (by decide)
          obtain ⟨sl_z, hsl_z_ok, hsl_z_v⟩ := slice_fill_ok' Quintic.Insts.CoreCloneClone (fun _ => rfl)
            (Array.to_slice_mut bf_s).1 Quintic.ZERO (by rw [array_to_slice_mut_val, bf_s.property]; norm_num)
          let bf_z := (Array.to_slice_mut bf_s).2 sl_z
          have hbf_zv : bf_z.val = List.replicate 1024 Quintic.ZERO := by
            simp [bf_z, Array.to_slice_mut, hsl_z_v, bf_s.property]
          -- Inner loop j = 0..255 sets bf[4*j + s] = from_m31 base_v[j]
          have hfill256 : ∀ (rj : ℕ) (j : Usize) (_ : j.val + rj = 256) (bf : Array Quintic 1024#usize)
              (hbf_c : ∀ t : Fin 1024, CanonF (bf.val[t.val]'(by rw [bf.property]; exact t.isLt)))
              (hbf_v : ∀ t : Fin 1024, absF (bf.val[t.val]'(by rw [bf.property]; exact t.isLt)) =
                if t.val % 4 = s.val ∧ t.val / 4 < j.val then algebraMap M F (line (p.node ⟨qi.val, hqlt⟩) (t.val / 4) 8) else 0),
              ∃ bf1 : Array Quintic 1024#usize,
                AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0 { start := j, «end» := 256#usize } bf base_v s = Result.ok bf1 ∧
                (∀ t : Fin 1024, CanonF (bf1.val[t.val]'(by rw [bf1.property]; exact t.isLt))) ∧
                ∀ t : Fin 1024, absF (bf1.val[t.val]'(by rw [bf1.property]; exact t.isLt)) =
                  algebraMap M F (leaf p (4 * qi.val + s.val) t.val) := by
            intro rj; induction rj with
            | zero =>
              intro j hj bf hbf_c hbf_v
              have hje : j = 256#usize := UScalar.val_eq_imp _ _ (by change j.val = 256; omega)
              subst hje
              refine ⟨bf, ?_, hbf_c, fun t => ?_⟩
              · unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0; rw [loop]; dsimp only
                unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
              · rw [hbf_v t]; unfold V2.ZK3.Concrete.leaf
                have hd4 : (4 * qi.val + s.val) / 4 % 21 = qi.val := by omega
                have hm4 : (4 * qi.val + s.val) % 4 = s.val := by omega
                simp only [hm4, hd4, show t.val / 4 < (256#usize).val by change t.val / 4 < 256; omega, and_true]
                split_ifs <;> simp
            | succ rj ihj =>
              intro j hj bf hbf_c hbf_v
              have hjlt : j.val < 256 := by omega
              let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
              have hnextj := usize_range_next_lt' j 256#usize (by change j.val < 256; exact hjlt) (by decide)
              have hgb := vec_idx' base_v j (by rw [hbase_l]; exact hjlt)
              obtain ⟨qm, hqf, cqm, aqm0⟩ := f_from_m31 (base_v.val[j.val]'(by rw [hbase_l]; exact hjlt))
                (hbase_c j.val (by rw [hbase_l]; exact hjlt))
              have aqm : absF qm = algebraMap M F (line (p.node ⟨qi.val, hqlt⟩) j.val 8) := by
                rw [aqm0, hbase_v j.val (by rw [hbase_l]; exact hjlt), haln_p]
              let idx_u := Usize.wrapping_add (Usize.wrapping_mul 4#usize j) s
              have hidx_v : idx_u.val = 4 * j.val + s.val := by
                have h1 : (Usize.wrapping_mul 4#usize j).val = 4 * j.val := usize_mul_ok' 4#usize j (by change 4 * j.val ≤ 2 ^ 30; omega)
                rw [usize_add_ok' _ s (by rw [h1]; omega), h1]
              obtain ⟨bf_m, hup_b, hbf_mv⟩ := arr_upd' bf idx_u qm (by rw [bf.property, hidx_v]; change 4 * j.val + s.val < 1024; omega)
              obtain ⟨bf1, hrest, hc1, hv1⟩ := ihj j1 (by change j.val + 1 + rj = 256; omega) bf_m
                (fun t => by
                  simp only [hbf_mv]
                  by_cases ht : t.val = idx_u.val
                  · simp only [ht, List.getElem_set_self]; exact cqm
                  · rw [List.getElem_set_ne (Ne.symm ht) _]; exact hbf_c t)
                (fun t => by
                  simp only [hbf_mv]
                  by_cases ht : t.val = idx_u.val
                  · simp only [ht, List.getElem_set_self, aqm, hidx_v]
                    rw [ite_eq_left ⟨by omega, by change (4 * j.val + s.val) / 4 < j.val + 1; omega⟩, show (4 * j.val + s.val) / 4 = j.val by omega]
                  · rw [List.getElem_set_ne (Ne.symm ht) _, hbf_v t]
                    have hiff : (t.val % 4 = s.val ∧ t.val / 4 < j.val) ↔ (t.val % 4 = s.val ∧ t.val / 4 < j1.val) := by
                      change _ ↔ (_ ∧ t.val / 4 < j.val + 1); omega
                    by_cases h : t.val % 4 = s.val ∧ t.val / 4 < j.val
                    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))])
              refine ⟨bf1, ?_, hc1, hv1⟩
              have hbodyj : AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0.body base_v s { start := j, «end» := 256#usize } bf =
                  Result.ok (ControlFlow.cont ({ start := j1, «end» := 256#usize }, bf_m)) := by
                unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0.body
                rw [hnextj, prod_bind_ok]; dsimp only
                rw [hgb, bind_ok, hqf, bind_ok, bind_lift, bind_lift]
                dsimp only [idx_u] at hup_b; rw [hup_b, bind_ok]
              unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0; rw [loop]; dsimp only
              rw [hbodyj, bind_ok]; exact hrest
          obtain ⟨bf1, hbf1_ok, hbf1_c, hbf1_v⟩ := hfill256 256 0#usize (by decide) bf_z
            (fun t => by simp only [hbf_zv, List.getElem_replicate]; exact quintic_zero_canon)
            (fun t => by simp only [hbf_zv, List.getElem_replicate, quintic_zero_abs]; rw [ite_eq_right (by simp)])
          have hdm : (alloc.vec.Vec.deref_mut c_s).1.val = c_s.val := rfl
          obtain ⟨s_out, ri_m, hpi_ok, hrim_v, hso_l, hso_c, hso_v⟩ :=
            push_indiv_refines (alloc.vec.Vec.deref_mut c_s).1 (by rw [hdm]; exact hcs_l)
              (fun idx hidx => by simpa only [hdm] using hcs_c idx (by simpa only [hdm] using hidx))
              ri_s (by omega)
              (fun r hr1 hr2 c => by
                have : flatMat 600 3072 (alloc.vec.Vec.deref_mut c_s).1.val (by rw [hdm]; exact hcs_l) r c =
                    flatMat 600 3072 c_s.val hcs_l r c := rfl
                rw [this, hcs_v r c, ite_eq_right (by omega)])
              bf1 hbf1_c
          let c_m := (alloc.vec.Vec.deref_mut c_s).2 s_out
          have hcm_val : c_m.val = s_out.val := rfl
          have hcm_l : c_m.val.length = 600 * 3072 := by rw [hcm_val]; exact hso_l
          have hcm_v : ∀ (r : Fin 600) (c : Fin 3072),
              flatMat 600 3072 c_m.val hcm_l r c = if r.val < ri_m.val then targetM r c else 0 := fun r c => by
            have hEq : flatMat 600 3072 c_m.val hcm_l r c = flatMat 600 3072 s_out.val hso_l r c := by
              unfold flatMat; simp only [hcm_val]
            rw [hEq, hso_v r c]
            by_cases hlt : r.val < ri_s.val
            · rw [dite_eq_right (by omega), ite_eq_left (by omega)]
              exact (hcs_v r c).trans (ite_eq_left hlt)
            · by_cases hmid : r.val < ri_m.val
              · rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_left hmid]
                dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]; try simp only [toPoints5_g, toPoints5_alpha, toPoints5_beta, zk5_coord_eq_zk3]
                rw [ite_eq_right (show ¬ 572 ≤ r.val by omega), one_mul]; simp only [Equiv.coe_fn_mk, show r.val < 276 by omega, ↓reduceDIte, show 92 * (r.val % 3) + r.val / 3 < 276 by omega, ↓reduceIte]
                have hd : (92 * (r.val % 3) + r.val / 3) / 92 = r.val % 3 := by
                  rw [Nat.mul_add_div (by decide : 0 < 92), Nat.div_eq_of_lt (by omega : r.val / 3 < 92), add_zero]
                have hm : (92 * (r.val % 3) + r.val / 3) % 92 = r.val / 3 := by
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r.val / 3 < 92)]
                have hrdiv : r.val / 3 = 8 + 4 * qi.val + s.val := by omega
                have hrmod : r.val % 3 = r.val - ri_s.val := by omega
                rw [hd, hm, hrdiv, hrmod]
                by_cases hcol : c.val / 1024 = r.val - ri_s.val
                · rw [ite_eq_left hcol, ite_eq_left hcol.symm, hbf1_v ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩]
                  unfold W_NK; simp only [zk5_leaf_eq_zk3]; rw [ite_eq_right (by omega), ite_eq_right (by omega), show 8 + 4 * qi.val + s.val - 8 = 4 * qi.val + s.val by omega]
                · rw [ite_eq_right hcol, ite_eq_right (Ne.symm hcol)]
              · rw [dite_eq_right (by omega), ite_eq_right hmid]
                exact (hcs_v r c).trans (ite_eq_right hlt)
          obtain ⟨c_o, ri_o, bf_o, hrest, hrio, hco_l, hco_c, hco_v⟩ :=
            ihs s1 (by change s.val + 1 + rs = 4; omega) c_m hcm_l
              (fun idx hidx => by simpa only [hcm_val] using hso_c idx (by simpa only [hcm_val] using hidx))
              ri_m (by change ri_m.val = 24 + 12 * qi.val + 3 * (s.val + 1); omega) hcm_v bf1
          refine ⟨c_o, ri_o, bf_o, ?_, hrio, hco_l, hco_c, hco_v⟩
          have hbodys : AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0.body base_v { start := s, «end» := 4#usize } c_s ri_s bf_s =
              Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, c_m, ri_m, bf1)) := by
            unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0.body
            rw [hnexts, prod_bind_ok]; dsimp only
            rw [bind_lift]
            have hsl_z_ok' : core.slice.Slice.fill Quintic.Insts.CoreCloneClone bf_s.to_slice Quintic.ZERO = Result.ok sl_z := hsl_z_ok
            change (do let s2 ← core.slice.Slice.fill Quintic.Insts.CoreCloneClone bf_s.to_slice Quintic.ZERO
                       let bf1 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0 { start := 0#usize, «end» := 256#usize } (bf_s.from_slice s2) base_v s
                       let (s3, deref_mut_back) ← lift c_s.deref_mut
                       let (s4, ri1) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_indiv s3 ri_s bf1
                       Result.ok (ControlFlow.cont (({ start := s1, «end» := 4#usize } : core.ops.range.Range Usize), deref_mut_back s4, ri1, bf1))) = _
            rw [hsl_z_ok']; refine (bind_ok sl_z _).trans ?_; dsimp only [bf_z] at hbf1_ok
            rw [show bf_s.from_slice sl_z = (Array.to_slice_mut bf_s).2 sl_z from rfl, hbf1_ok]
            refine (bind_ok bf1 _).trans ?_; refine (bind_lift _ _).trans ?_
            have hpi_ok' : AspisV2Prover.f5w24_rank.ranks_joint_g.push_indiv c_s.slice ri_s bf1 = Result.ok (s_out, ri_m) := hpi_ok
            change (do let (s4, ri1) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_indiv c_s.slice ri_s bf1
                       Result.ok (ControlFlow.cont (({ start := s1, «end» := 4#usize } : core.ops.range.Range Usize), c_s.deref_mut.2 s4, ri1, bf1))) = _
            rw [hpi_ok']
            exact bind_ok (s_out, ri_m) _
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0; rw [loop]; dsimp only
          rw [hbodys, bind_ok]; exact hrest
      obtain ⟨c_o, ri_o, bf_o, hin_ok, hrio, hco_l, hco_c, hco_v⟩ :=
        hinner_s 4 0#usize (by decide) cur hcur_l hcur_c row_idx (by change row_idx.val = 24 + 12 * qi.val + 0; omega) hcur_v buf_f
      obtain ⟨m2, bf2, hrest, hm2_l, hm2_c, hm2_v⟩ :=
        ih qi1 (by change qi.val + 1 + rem = 21; omega) c_o hco_l hco_c ri_o hrio hco_v bf_o
      refine ⟨m2, bf2, ?_, hm2_l, hm2_c, hm2_v⟩
      have hbody : AspisV2Prover.f5w24_rank.ranks_joint_g_loop3.body queries { start := qi, «end» := Slice.len queries } cur row_idx buf_f =
          Result.ok (ControlFlow.cont ({ start := qi1, «end» := Slice.len queries }, c_o, ri_o, bf_o)) := by
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgu, bind_ok, bind_lift]; dsimp only [iu, u] at hfi_ok
        rw [hfi_ok, bind_ok, hunw_fi, bind_ok, hln_ok, bind_ok, hbase_ok, bind_ok, hin_ok, bind_ok]; rfl
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop3; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨m2, bf2, hloop3_ok, hm2_l, hm2_c, hm2_v⟩ :=
    hloop3 21 0#usize (by decide) m1 hm1_l hm1_c 24#usize (by decide) hm1_v bf1
  -- Loop 4: rows 276..403 (block = 0..63, push_batch_g)
  have hloop4 : ∀ (rem : ℕ) (blk : Usize) (_ : blk.val + rem = 64)
      (cur : alloc.vec.Vec Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (row_idx : Usize) (hri : row_idx.val = 276 + 2 * blk.val)
      (hcur_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur.val hcur_l r c = if r.val < row_idx.val then targetM r c else 0)
      (buf_g : Array Decic 1024#usize),
      ∃ (m3 : alloc.vec.Vec Quintic) (buf_g1 : Array Decic 1024#usize),
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop4 { start := blk, «end» := 64#usize } g_ext cur row_idx buf_g pa pb =
          Result.ok (m3, 404#usize, buf_g1) ∧
        ∃ hm3_l : m3.val.length = 600 * 3072,
        (∀ idx (hidx : idx < m3.val.length), CanonF (m3.val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 m3.val hm3_l r c = if r.val < 404 then targetM r c else 0 := by
    intro rem; induction rem with
    | zero =>
      intro blk hblk cur hcur_l hcur_c row_idx hri hcur_v buf_g
      have hbe : blk = 64#usize := UScalar.val_eq_imp _ _ (by change blk.val = 64; omega)
      have hre : row_idx = 404#usize := UScalar.val_eq_imp _ _ (by change row_idx.val = 404; omega)
      subst hbe; subst hre
      refine ⟨cur, buf_g, ?_, hcur_l, hcur_c, hcur_v⟩
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop4; rw [loop]
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop4.body; dsimp only; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro blk hblk cur hcur_l hcur_c row_idx hri hcur_v buf_g
      have hblt : blk.val < 64 := by omega
      let blk1 : Usize := UScalar.ofNatCore (blk.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' blk 64#usize (by change blk.val < 64; exact hblt) (by decide)
      obtain ⟨sl_z, hsl_z_ok, hsl_z_v⟩ := slice_fill_ok' Decic.Insts.CoreCloneClone (fun _ => rfl)
        (Array.to_slice_mut buf_g).1 Decic.ZERO (by rw [array_to_slice_mut_val, buf_g.property]; decide)
      let bg_z := (Array.to_slice_mut buf_g).2 sl_z
      have hbg_zv : bg_z.val = List.replicate 1024 Decic.ZERO := by
        rw [array_to_slice_mut_back_val buf_g sl_z (by rw [hsl_z_v, List.length_replicate, array_to_slice_mut_val, buf_g.property]), hsl_z_v, array_to_slice_mut_val, buf_g.property]; rfl
      have hfill16 : ∀ (rs : ℕ) (s : Usize) (_ : s.val + rs = 16) (bg : Array Decic 1024#usize)
          (hbg_c : ∀ t : Fin 1024, CanonG (bg.val[t.val]'(by rw [bg.property]; exact t.isLt)))
          (hbg_v : ∀ t : Fin 1024, absG (bg.val[t.val]'(by rw [bg.property]; exact t.isLt)) =
            if t.val / 16 = blk.val ∧ t.val % 16 < s.val then p.alpha ^ (t.val % 4) * p.beta ^ ((t.val / 4) % 4) else 0),
          ∃ bg1 : Array Decic 1024#usize,
            AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0 { start := s, «end» := 16#usize } bg pa pb blk = Result.ok bg1 ∧
            (∀ t : Fin 1024, CanonG (bg1.val[t.val]'(by rw [bg1.property]; exact t.isLt))) ∧
            ∀ t : Fin 1024, absG (bg1.val[t.val]'(by rw [bg1.property]; exact t.isLt)) = L_NK (toPoints5 p) blk.val t.val := by
        intro rs; induction rs with
        | zero =>
          intro s hs bg hbg_c hbg_v
          have hse : s = 16#usize := UScalar.val_eq_imp _ _ (by change s.val = 16; omega)
          subst hse; refine ⟨bg, ?_, hbg_c, fun t => ?_⟩
          · unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0; rw [loop]; dsimp only
            unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
          · rw [hbg_v t]; unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta, toPoints5_node, zk5_line_eq_zk3]
            simp only [hblt, ↓reduceIte, show t.val % 16 < (16#usize).val from Nat.mod_lt _ (by decide), and_true]
        | succ rs ihs =>
          intro s hs bg hbg_c hbg_v
          have hslt : s.val < 16 := by omega
          let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega))
          have hnexts := usize_range_next_lt' s 16#usize (by change s.val < 16; exact hslt) (by decide)
          obtain ⟨sm, hsm_ok, hsm_v⟩ := usize_rem_ok' s 4#usize (by decide)
          obtain ⟨sd, hsd_ok, hsd_v⟩ := usize_div_ok' s 4#usize (by decide)
          have hga := arr_idx' pa sm (by rw [pa.property, hsm_v]; exact Nat.mod_lt _ (by decide))
          have hgb := arr_idx' pb sd (by rw [pb.property, hsd_v]; change s.val / 4 < 4; omega)
          obtain ⟨d2, hd2_ok, cd2, ad2⟩ := g_mul _ _ (hpa_c ⟨sm.val, by rw [hsm_v]; change s.val % 4 < 4; omega⟩) (hpb_c ⟨sd.val, by rw [hsd_v]; change s.val / 4 < 4; omega⟩)
          let idx_u := Usize.wrapping_add (Usize.wrapping_mul 16#usize blk) s
          have hidx_v : idx_u.val = 16 * blk.val + s.val := by
            have h1 : (Usize.wrapping_mul 16#usize blk).val = 16 * blk.val := usize_mul_ok' 16#usize blk (by change 16 * blk.val ≤ _; omega)
            rw [usize_add_ok' _ s (by omega), h1]
          obtain ⟨bg_m, hup_b, hbg_mv⟩ := arr_upd' bg idx_u d2 (by rw [bg.property, hidx_v]; change 16 * blk.val + s.val < 1024; omega)
          obtain ⟨bg1, hrest, hc1, hv1⟩ := ihs s1 (by change s.val + 1 + rs = 16; omega) bg_m
            (fun t => by
              simp only [hbg_mv]
              by_cases ht : t.val = idx_u.val
              · simp only [ht, List.getElem_set_self]; exact cd2
              · rw [List.getElem_set_ne (Ne.symm ht) _]; exact hbg_c t)
            (fun t => by
              simp only [hbg_mv]
              by_cases ht : t.val = idx_u.val
              · simp only [ht, List.getElem_set_self, ad2, hidx_v, hsm_v, hsd_v]
                rw [ite_eq_left ⟨by omega, by change (16 * blk.val + s.val) % 16 < s.val + 1; omega⟩]
                rw [show (16 * blk.val + s.val) % 4 = s.val % 4 by omega,
                    show (16 * blk.val + s.val) / 4 % 4 = s.val / 4 by omega]
                simp only [show (4#usize).val = 4 from rfl,
                    hpa_v ⟨s.val % 4, Nat.mod_lt _ (by decide)⟩, hpb_v ⟨s.val / 4, by omega⟩]
                exact congrArg₂ (· * ·) (congrArg (· ^ _) ha0) (congrArg (· ^ _) ha1)
              · rw [List.getElem_set_ne (Ne.symm ht) _, hbg_v t]
                have hiff : (t.val / 16 = blk.val ∧ t.val % 16 < s.val) ↔ (t.val / 16 = blk.val ∧ t.val % 16 < s1.val) := by
                  change _ ↔ (_ ∧ t.val % 16 < s.val + 1); omega
                by_cases h : t.val / 16 = blk.val ∧ t.val % 16 < s.val
                · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))])
          refine ⟨bg1, ?_, hc1, hv1⟩
          have hbodys : AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0.body pa pb blk { start := s, «end» := 16#usize } bg =
              Result.ok (ControlFlow.cont ({ start := s1, «end» := 16#usize }, bg_m)) := by
            unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0.body
            rw [hnexts, prod_bind_ok]; dsimp only
            rw [hsm_ok, bind_ok, hga, bind_ok, hsd_ok, bind_ok, hgb, bind_ok, hd2_ok, bind_ok, bind_lift, bind_lift]
            dsimp only [idx_u] at hup_b; rw [hup_b, bind_ok]
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0; rw [loop]; dsimp only
          rw [hbodys, bind_ok]; exact hrest
      obtain ⟨bg1, hbg1_ok, hbg1_c, hbg1_v⟩ := hfill16 16 0#usize (by decide) bg_z
        (fun t => by simp only [hbg_zv, List.getElem_replicate]; exact g_zero_canon) (fun t => by simp only [hbg_zv, List.getElem_replicate]; rw [ite_eq_right (by simp)]; exact g_zero_abs)
      have hdm : (alloc.vec.Vec.deref_mut cur).1.val = cur.val := rfl
      obtain ⟨s1, ri1, hpbg_ok, hri1_v, hs1_l, hs1_c, hs1_v⟩ :=
        push_batch_g_refines (alloc.vec.Vec.deref_mut cur).1 (by rw [hdm]; exact hcur_l)
          (fun idx hidx => by simpa only [hdm] using hcur_c idx (by simpa only [hdm] using hidx))
          row_idx (by omega)
          (fun r hr1 hr2 c => by
            have : flatMat 600 3072 (alloc.vec.Vec.deref_mut cur).1.val (by rw [hdm]; exact hcur_l) r c =
                flatMat 600 3072 cur.val hcur_l r c := rfl
            rw [this, hcur_v r c, ite_eq_right (by omega)])
          bg1 hbg1_c g_ext hg_c
      let cur1 := (alloc.vec.Vec.deref_mut cur).2 s1
      have hcur1_val : cur1.val = s1.val := rfl
      have hcur1_l : cur1.val.length = 600 * 3072 := by rw [hcur1_val]; exact hs1_l
      have hcur1_v : ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 cur1.val hcur1_l r c = if r.val < ri1.val then targetM r c else 0 := fun r c => by
        have hEq : flatMat 600 3072 cur1.val hcur1_l r c = flatMat 600 3072 s1.val hs1_l r c := by
          unfold flatMat; simp only [hcur1_val]
        rw [hEq, hs1_v r c]
        by_cases hlt : r.val < row_idx.val
        · rw [dite_eq_right (by omega), ite_eq_left (by omega)]
          exact (hcur_v r c).trans (ite_eq_left hlt)
        · by_cases hmid : r.val < ri1.val
          · rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_left hmid]
            dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]; try simp only [toPoints5_g, toPoints5_alpha, toPoints5_beta, zk5_coord_eq_zk3]
            rw [ite_eq_right (show ¬ 572 ≤ r.val by omega), one_mul]; simp only [Equiv.coe_fn_mk, show ¬ r.val < 276 by omega, ↓reduceDIte, ↓reduceIte]
            rw [hg_v ⟨c.val / 1024, by omega⟩, hbg1_v ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩,
                show (r.val - 276) / 2 = blk.val by omega, show r.val - row_idx.val = r.val % 2 by omega]
          · rw [dite_eq_right (by omega), ite_eq_right hmid]
            exact (hcur_v r c).trans (ite_eq_right hlt)
      obtain ⟨m3, bg_o, hrest, hm3_l, hm3_c, hm3_v⟩ :=
        ih blk1 (by change blk.val + 1 + rem = 64; omega) cur1 hcur1_l
          (fun idx hidx => by simpa only [hcur1_val] using hs1_c idx (by simpa only [hcur1_val] using hidx))
          ri1 (by change ri1.val = 276 + 2 * (blk.val + 1); omega) hcur1_v bg1
      refine ⟨m3, bg_o, ?_, hm3_l, hm3_c, hm3_v⟩
      have hbody : AspisV2Prover.f5w24_rank.ranks_joint_g_loop4.body g_ext pa pb { start := blk, «end» := 64#usize } cur row_idx buf_g =
          Result.ok (ControlFlow.cont ({ start := blk1, «end» := 64#usize }, cur1, ri1, bg1)) := by
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop4.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift]
        have hsl_z_ok' : core.slice.Slice.fill Decic.Insts.CoreCloneClone buf_g.to_slice Decic.ZERO = Result.ok sl_z := hsl_z_ok
        change (do let s1' ← core.slice.Slice.fill Decic.Insts.CoreCloneClone buf_g.to_slice Decic.ZERO
                   let bg1' ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0 { start := 0#usize, «end» := 16#usize } (buf_g.from_slice s1') pa pb blk
                   let (s2', back2) ← lift cur.deref_mut
                   let (s3', r1') ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g s2' row_idx bg1' g_ext
                   Result.ok (ControlFlow.cont (({ start := blk1, «end» := 64#usize } : core.ops.range.Range Usize), back2 s3', r1', bg1'))) = _
        rw [hsl_z_ok']; refine (bind_ok sl_z _).trans ?_; dsimp only [bg_z] at hbg1_ok
        rw [show buf_g.from_slice sl_z = (Array.to_slice_mut buf_g).2 sl_z from rfl, hbg1_ok]
        refine (bind_ok bg1 _).trans ?_; refine (bind_lift _ _).trans ?_
        have hpbg_ok' : AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g cur.slice row_idx bg1 g_ext = Result.ok (s1, ri1) := hpbg_ok
        change (do let (s3', r1') ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g cur.slice row_idx bg1 g_ext
                   Result.ok (ControlFlow.cont (({ start := blk1, «end» := 64#usize } : core.ops.range.Range Usize), cur.deref_mut.2 s3', r1', bg1))) = _
        rw [hpbg_ok']
        exact bind_ok (s1, ri1) _
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop4; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨m3, bg1, hloop4_ok, hm3_l, hm3_c, hm3_v⟩ :=
    hloop4 64 0#usize (by decide) m2 hm2_l hm2_c 276#usize (by decide) hm2_v (Array.repeat 1024#usize Decic.ZERO)
  -- Loop 5: rows 404..571 (qi = 0..20, s = 0..3, push_batch_g)
  have hloop5 : ∀ (rem : ℕ) (qi : Usize) (_ : qi.val + rem = 21)
      (cur : alloc.vec.Vec Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (row_idx : Usize) (hri : row_idx.val = 404 + 8 * qi.val)
      (hcur_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur.val hcur_l r c = if r.val < row_idx.val then targetM r c else 0)
      (buf_g : Array Decic 1024#usize),
      ∃ (m4 : alloc.vec.Vec Quintic) (buf_g2 : Array Decic 1024#usize),
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop5 { start := qi, «end» := Slice.len queries } g_ext queries cur row_idx buf_g pa =
          Result.ok (m4, 572#usize, buf_g2) ∧
        ∃ hm4_l : m4.val.length = 600 * 3072,
        (∀ idx (hidx : idx < m4.val.length), CanonF (m4.val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 m4.val hm4_l r c = if r.val < 572 then targetM r c else 0 := by
    intro rem; induction rem with
    | zero =>
      intro qi hqi cur hcur_l hcur_c row_idx hri hcur_v buf_g
      have hqe : qi = Slice.len queries := UScalar.val_eq_imp _ _ (by change qi.val = queries.val.length; omega)
      have hre : row_idx = 572#usize := UScalar.val_eq_imp _ _ (by change row_idx.val = 572; omega)
      subst hqe; subst hre
      refine ⟨cur, buf_g, ?_, hcur_l, hcur_c, hcur_v⟩
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5; rw [loop]; dsimp only
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro qi hqi cur hcur_l hcur_c row_idx hri hcur_v buf_g
      have hqlt : qi.val < 21 := by omega
      let qi1 : Usize := UScalar.ofNatCore (qi.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' qi (Slice.len queries) (by change qi.val < queries.val.length; omega)
        (by simp [Slice.len, hqlen])
      have hgu := sl_idx' queries qi (by omega)
      let u := queries.val[qi.val]'(by omega)
      let iu := UScalar.cast .Usize u
      have hiu_v : iu.val = u.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (le_of_lt (Nat.lt_trans (hq_lt ⟨qi.val, hqlt⟩) (by decide))))
      have hfi_lt : iu.val < 2097152 := by rw [hiu_v]; exact hq_lt ⟨qi.val, hqlt⟩
      let fi : AspisV2Prover.aspis_core.r0.domain.FibreIndex := iu
      have hfi_ok : AspisV2Prover.aspis_core.r0.domain.FibreIndex.new iu = Result.ok (core.result.Result.Ok fi) := V2.ProverRefine4.fibre_index_new_ok iu hfi_lt
      have hfi_v : fi.val = iu.val := rfl
      have hunw_fi : core.result.Result.unwrap AspisV2Prover.aspis_core.r0.Error.Insts.CoreFmtDebug (core.result.Result.Ok fi) = Result.ok fi := rfl
      obtain ⟨ln, hln_ok, cln, aln⟩ := fast_domain_line_node_refines fi hfi_lt
      have haln_p : absM31 ln = p.node ⟨qi.val, hqlt⟩ := by rw [aln, hfi_v, hiu_v]; exact hq_node ⟨qi.val, hqlt⟩
      obtain ⟨base_v, hbase_ok, hbase_l, hbase_c, hbase_v⟩ := basis_m31_refines ln cln
      have hinner_s : ∀ (rs : ℕ) (s : Usize) (_ : s.val + rs = 4)
          (c_s : alloc.vec.Vec Quintic) (hcs_l : c_s.val.length = 600 * 3072)
          (hcs_c : ∀ idx (hidx : idx < c_s.val.length), CanonF (c_s.val[idx]'hidx))
          (ri_s : Usize) (hris : ri_s.val = 404 + 8 * qi.val + 2 * s.val)
          (hcs_v : ∀ (r : Fin 600) (c : Fin 3072),
            flatMat 600 3072 c_s.val hcs_l r c = if r.val < ri_s.val then targetM r c else 0)
          (bg_s : Array Decic 1024#usize),
          ∃ (c_o : alloc.vec.Vec Quintic) (ri_o : Usize) (bg_o : Array Decic 1024#usize),
            AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0 { start := s, «end» := 4#usize } g_ext c_s ri_s bg_s pa base_v =
              Result.ok (c_o, ri_o, bg_o) ∧
            ri_o.val = 404 + 8 * (qi.val + 1) ∧
            ∃ hco_l : c_o.val.length = 600 * 3072,
            (∀ idx (hidx : idx < c_o.val.length), CanonF (c_o.val[idx]'hidx)) ∧
            ∀ (r : Fin 600) (c : Fin 3072),
              flatMat 600 3072 c_o.val hco_l r c = if r.val < ri_o.val then targetM r c else 0 := by
        intro rs; induction rs with
        | zero =>
          intro s hs c_s hcs_l hcs_c ri_s hris hcs_v bg_s
          have hse : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
          subst hse; refine ⟨c_s, ri_s, bg_s, ?_, by omega, hcs_l, hcs_c, hcs_v⟩
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0; rw [loop]
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0.body; dsimp only; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
        | succ rs ihs =>
          intro s hs c_s hcs_l hcs_c ri_s hris hcs_v bg_s
          have hslt : s.val < 4 := by omega
          let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega))
          have hnexts := usize_range_next_lt' s 4#usize (by change s.val < 4; exact hslt) (by decide)
          obtain ⟨sl_z, hsl_z_ok, hsl_z_v⟩ := slice_fill_ok' Decic.Insts.CoreCloneClone (fun _ => rfl)
            (Array.to_slice_mut bg_s).1 Decic.ZERO (by rw [array_to_slice_mut_val, bg_s.property]; norm_num)
          let bg_z := (Array.to_slice_mut bg_s).2 sl_z
          have hbg_zv : bg_z.val = List.replicate 1024 Decic.ZERO := by
            simp [bg_z, Array.to_slice_mut, hsl_z_v, bg_s.property]
          -- Inner loops j = 0..63, t = 0..3
          have hfill64 : ∀ (rj : ℕ) (j : Usize) (_ : j.val + rj = 64) (bg : Array Decic 1024#usize)
              (hbg_c : ∀ idx : Fin 1024, CanonG (bg.val[idx.val]'(by rw [bg.property]; exact idx.isLt)))
              (hbg_v : ∀ idx : Fin 1024, absG (bg.val[idx.val]'(by rw [bg.property]; exact idx.isLt)) =
                if (idx.val / 4) % 4 = s.val ∧ idx.val / 16 < j.val then
                  p.alpha ^ (idx.val % 4) * algebraMap F G (algebraMap M F (line (p.node ⟨qi.val, hqlt⟩) (4 * (idx.val / 16)) 8))
                else 0),
              ∃ bg1 : Array Decic 1024#usize,
                AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0 { start := j, «end» := 64#usize } bg pa base_v s = Result.ok bg1 ∧
                (∀ idx : Fin 1024, CanonG (bg1.val[idx.val]'(by rw [bg1.property]; exact idx.isLt))) ∧
                ∀ idx : Fin 1024, absG (bg1.val[idx.val]'(by rw [bg1.property]; exact idx.isLt)) =
                  L_NK (toPoints5 p) (64 + 4 * qi.val + s.val) idx.val := by
            intro rj; induction rj with
            | zero =>
              intro j hj bg hbg_c hbg_v
              have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
              subst hje; refine ⟨bg, ?_, hbg_c, fun idx => ?_⟩
              · unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0; rw [loop]; dsimp only
                unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
              · rw [hbg_v idx]; unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta, toPoints5_node, zk5_line_eq_zk3]
                rw [ite_eq_right (show ¬ 64 + 4 * qi.val + s.val < 64 by omega), ite_eq_left (show 64 + 4 * qi.val + s.val < 148 by omega)]
                simp only [show (64 + 4 * qi.val + s.val - 64) % 4 = s.val by omega,
                  show (64 + 4 * qi.val + s.val - 64) / 4 % 21 = qi.val by omega,
                  show idx.val / 16 < (64#usize).val by change idx.val / 16 < 64; omega, and_true]
            | succ rj ihj =>
              intro j hj bg hbg_c hbg_v
              have hjlt : j.val < 64 := by omega
              let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
              have hnextj := usize_range_next_lt' j 64#usize (by change j.val < 64; exact hjlt) (by decide)
              have hfill4 : ∀ (rt : ℕ) (t : Usize) (_ : t.val + rt = 4) (bg' : Array Decic 1024#usize)
                  (hbg'_c : ∀ idx : Fin 1024, CanonG (bg'.val[idx.val]'(by rw [bg'.property]; exact idx.isLt)))
                  (hbg'_v : ∀ idx : Fin 1024, absG (bg'.val[idx.val]'(by rw [bg'.property]; exact idx.isLt)) =
                    if (idx.val / 4) % 4 = s.val ∧ (idx.val / 16 < j.val ∨ (idx.val / 16 = j.val ∧ idx.val % 4 < t.val)) then
                      p.alpha ^ (idx.val % 4) * algebraMap F G (algebraMap M F (line (p.node ⟨qi.val, hqlt⟩) (4 * (idx.val / 16)) 8))
                    else 0),
                  ∃ bg_m : Array Decic 1024#usize,
                    AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0 { start := t, «end» := 4#usize } bg' pa base_v s j = Result.ok bg_m ∧
                    (∀ idx : Fin 1024, CanonG (bg_m.val[idx.val]'(by rw [bg_m.property]; exact idx.isLt))) ∧
                    ∀ idx : Fin 1024, absG (bg_m.val[idx.val]'(by rw [bg_m.property]; exact idx.isLt)) =
                      if (idx.val / 4) % 4 = s.val ∧ idx.val / 16 < j1.val then
                        p.alpha ^ (idx.val % 4) * algebraMap F G (algebraMap M F (line (p.node ⟨qi.val, hqlt⟩) (4 * (idx.val / 16)) 8))
                      else 0 := by
                intro rt; induction rt with
                | zero =>
                  intro t ht bg' hbg'_c hbg'_v
                  have hte : t = 4#usize := UScalar.val_eq_imp _ _ (by change t.val = 4; omega)
                  subst hte; refine ⟨bg', ?_, hbg'_c, fun idx => ?_⟩
                  · unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0; rw [loop]; dsimp only
                    unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
                  · rw [hbg'_v idx]
                    have hiff : (idx.val / 16 < j.val ∨ idx.val / 16 = j.val ∧ idx.val % 4 < (4#usize).val) ↔ idx.val / 16 < j1.val := by
                      change (idx.val / 16 < j.val ∨ idx.val / 16 = j.val ∧ idx.val % 4 < 4) ↔ idx.val / 16 < j.val + 1; omega
                    simp only [hiff]
                | succ rt iht =>
                  intro t ht bg' hbg'_c hbg'_v
                  have htlt : t.val < 4 := by omega
                  let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
                  have hnextt := usize_range_next_lt' t 4#usize (by change t.val < 4; exact htlt) (by decide)
                  have hga := arr_idx' pa t (by rw [pa.property]; exact htlt)
                  let j4 := Usize.wrapping_mul 4#usize j
                  have hj4 : j4.val = 4 * j.val := usize_mul_ok' 4#usize j (by change 4 * j.val ≤ _; omega)
                  have hgb := vec_idx' base_v j4 (by rw [hbase_l, hj4]; omega)
                  obtain ⟨d1, hd1_ok, cd1, ad1⟩ := g_mul_m31 _ _ (hpa_c ⟨t.val, htlt⟩) (hbase_c j4.val (by rw [hbase_l, hj4]; omega))
                  let idx_u := Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul 16#usize j) (Usize.wrapping_mul 4#usize s)) t
                  have hidx_v : idx_u.val = 16 * j.val + 4 * s.val + t.val := by
                    have h1 : (Usize.wrapping_mul 16#usize j).val = 16 * j.val := usize_mul_ok' 16#usize j (by change 16 * j.val ≤ _; omega)
                    have h2 : (Usize.wrapping_mul 4#usize s).val = 4 * s.val := usize_mul_ok' 4#usize s (by change 4 * s.val ≤ _; omega)
                    have h3 : (Usize.wrapping_add (Usize.wrapping_mul 16#usize j) (Usize.wrapping_mul 4#usize s)).val = 16 * j.val + 4 * s.val := by
                      rw [usize_add_ok' _ _ (by rw [h1, h2]; omega), h1, h2]
                    rw [usize_add_ok' _ t (by omega), h3]
                  obtain ⟨bg'', hup_b, hbg''v⟩ := arr_upd' bg' idx_u d1 (by rw [bg'.property, hidx_v]; change 16 * j.val + 4 * s.val + t.val < 1024; omega)
                  obtain ⟨bg_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bg''
                    (fun idx => by
                    simp only [hbg''v]
                    by_cases hi : idx.val = idx_u.val
                    · simp only [hi, List.getElem_set_self]; exact cd1
                    · rw [List.getElem_set_ne (Ne.symm hi) _]; exact hbg'_c idx)
                    (fun idx => by
                      simp only [hbg''v]
                      by_cases hi : idx.val = idx_u.val
                      · simp only [hi, List.getElem_set_self, ad1, hpa_v ⟨t.val, htlt⟩, hj4, hidx_v]
                        rw [ite_eq_left ⟨by omega, Or.inr ⟨by omega, by change (16 * j.val + 4 * s.val + t.val) % 4 < t.val + 1; omega⟩⟩]
                        rw [show (16 * j.val + 4 * s.val + t.val) % 4 = t.val by omega,
                            show (16 * j.val + 4 * s.val + t.val) / 16 = j.val by omega]
                        simp only [show ((0 : Fin 2).val) = 0 from rfl, ha0, hbase_v (4 * j.val) (by rw [hbase_l]; omega), haln_p]
                      · rw [List.getElem_set_ne (Ne.symm hi) _, hbg'_v idx]
                        have hiff : ((idx.val / 4) % 4 = s.val ∧ (idx.val / 16 < j.val ∨ idx.val / 16 = j.val ∧ idx.val % 4 < t.val)) ↔
                            ((idx.val / 4) % 4 = s.val ∧ (idx.val / 16 < j.val ∨ idx.val / 16 = j.val ∧ idx.val % 4 < t1.val)) := by
                          change _ ↔ (_ ∧ (_ ∨ _ ∧ idx.val % 4 < t.val + 1)); omega
                        by_cases h : (idx.val / 4) % 4 = s.val ∧ (idx.val / 16 < j.val ∨ idx.val / 16 = j.val ∧ idx.val % 4 < t.val)
                        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))])
                  refine ⟨bg_m, ?_, hc1, hv1⟩
                  have hbodyt : AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body pa base_v s j { start := t, «end» := 4#usize } bg' =
                      Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bg'')) := by
                    unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body
                    rw [hnextt, prod_bind_ok]; dsimp only
                    rw [hga, bind_ok, bind_lift]; dsimp only [j4] at hgb hd1_ok
                    rw [hgb, bind_ok, hd1_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
                    dsimp only [idx_u] at hup_b; rw [hup_b, bind_ok]
                  unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0; rw [loop]; dsimp only
                  rw [hbodyt, bind_ok]; exact hrest
              obtain ⟨bg_m, hbg_m_ok, hbgm_c, hbgm_v⟩ := hfill4 4 0#usize (by decide) bg hbg_c
                (fun idx => by rw [hbg_v idx]; simp)
              obtain ⟨bg1, hrest, hc1, hv1⟩ := ihj j1 (by change j.val + 1 + rj = 64; omega) bg_m hbgm_c hbgm_v
              refine ⟨bg1, ?_, hc1, hv1⟩
              have hbodyj : AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body pa base_v s { start := j, «end» := 64#usize } bg =
                  Result.ok (ControlFlow.cont ({ start := j1, «end» := 64#usize }, bg_m)) := by
                unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body
                rw [hnextj, prod_bind_ok]; dsimp only; rw [hbg_m_ok, bind_ok]
              unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0; rw [loop]; dsimp only
              rw [hbodyj, bind_ok]; exact hrest
          obtain ⟨bg1, hbg1_ok, hbg1_c, hbg1_v⟩ := hfill64 64 0#usize (by decide) bg_z
            (fun t => by simp only [hbg_zv, List.getElem_replicate]; exact g_zero_canon) (fun t => by simp only [hbg_zv, List.getElem_replicate]; rw [ite_eq_right (by simp)]; exact g_zero_abs)
          have hdm : (alloc.vec.Vec.deref_mut c_s).1.val = c_s.val := rfl
          obtain ⟨s_out, ri_m, hpbg_ok, hrim_v, hso_l, hso_c, hso_v⟩ :=
            push_batch_g_refines (alloc.vec.Vec.deref_mut c_s).1 (by rw [hdm]; exact hcs_l)
              (fun idx hidx => by simpa only [hdm] using hcs_c idx (by simpa only [hdm] using hidx))
              ri_s (by omega)
              (fun r hr1 hr2 c => by
                have : flatMat 600 3072 (alloc.vec.Vec.deref_mut c_s).1.val (by rw [hdm]; exact hcs_l) r c =
                    flatMat 600 3072 c_s.val hcs_l r c := rfl
                rw [this, hcs_v r c, ite_eq_right (by omega)])
              bg1 hbg1_c g_ext hg_c
          let c_m := (alloc.vec.Vec.deref_mut c_s).2 s_out
          have hcm_val : c_m.val = s_out.val := rfl
          have hcm_l : c_m.val.length = 600 * 3072 := by rw [hcm_val]; exact hso_l
          have hcm_v : ∀ (r : Fin 600) (c : Fin 3072),
              flatMat 600 3072 c_m.val hcm_l r c = if r.val < ri_m.val then targetM r c else 0 := fun r c => by
            have hEq : flatMat 600 3072 c_m.val hcm_l r c = flatMat 600 3072 s_out.val hso_l r c := by
              unfold flatMat; simp only [hcm_val]
            rw [hEq, hso_v r c]
            by_cases hlt : r.val < ri_s.val
            · rw [dite_eq_right (by omega), ite_eq_left (by omega)]
              exact (hcs_v r c).trans (ite_eq_left hlt)
            · by_cases hmid : r.val < ri_m.val
              · rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_left hmid]
                dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]; try simp only [toPoints5_g, toPoints5_alpha, toPoints5_beta, zk5_coord_eq_zk3]
                rw [ite_eq_right (show ¬ 572 ≤ r.val by omega), one_mul]; simp only [Equiv.coe_fn_mk, show ¬ r.val < 276 by omega, ↓reduceDIte, ↓reduceIte]
                rw [hg_v ⟨c.val / 1024, by omega⟩, hbg1_v ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩,
                    show (r.val - 276) / 2 = 64 + 4 * qi.val + s.val by omega, show r.val - ri_s.val = r.val % 2 by omega]
              · rw [dite_eq_right (by omega), ite_eq_right hmid]
                exact (hcs_v r c).trans (ite_eq_right hlt)
          obtain ⟨c_o, ri_o, bg_o, hrest, hrio, hco_l, hco_c, hco_v⟩ :=
            ihs s1 (by change s.val + 1 + rs = 4; omega) c_m hcm_l
              (fun idx hidx => by simpa only [hcm_val] using hso_c idx (by simpa only [hcm_val] using hidx))
              ri_m (by change ri_m.val = 404 + 8 * qi.val + 2 * (s.val + 1); omega) hcm_v bg1
          refine ⟨c_o, ri_o, bg_o, ?_, hrio, hco_l, hco_c, hco_v⟩
          have hbodys : AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0.body g_ext pa base_v { start := s, «end» := 4#usize } c_s ri_s bg_s =
              Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, c_m, ri_m, bg1)) := by
            unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0.body
            rw [hnexts, prod_bind_ok]; dsimp only
            rw [bind_lift]
            have hsl_z_ok' : core.slice.Slice.fill Decic.Insts.CoreCloneClone bg_s.to_slice Decic.ZERO = Result.ok sl_z := hsl_z_ok
            change (do let sl2 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone bg_s.to_slice Decic.ZERO
                       let bg1' ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0 { start := 0#usize, «end» := 64#usize } (bg_s.from_slice sl2) pa base_v s
                       let (s3, back) ← lift c_s.deref_mut
                       let (s4, row_idx1) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g s3 ri_s bg1' g_ext
                       Result.ok (ControlFlow.cont (({ start := s1, «end» := 4#usize } : core.ops.range.Range Usize), back s4, row_idx1, bg1'))) = _
            rw [hsl_z_ok']; refine (bind_ok sl_z _).trans ?_
            dsimp only [bg_z] at hbg1_ok
            rw [show bg_s.from_slice sl_z = (Array.to_slice_mut bg_s).2 sl_z from rfl, hbg1_ok]
            refine (bind_ok bg1 _).trans ?_; refine (bind_lift _ _).trans ?_
            have hpbg_ok' : AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g c_s.slice ri_s bg1 g_ext = Result.ok (s_out, ri_m) := hpbg_ok
            change (do let (s4, row_idx1) ← AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g c_s.slice ri_s bg1 g_ext
                       Result.ok (ControlFlow.cont (({ start := s1, «end» := 4#usize } : core.ops.range.Range Usize), c_s.deref_mut.2 s4, row_idx1, bg1))) = _
            rw [hpbg_ok']
            exact bind_ok (s_out, ri_m) _
          unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0; rw [loop]; dsimp only
          rw [hbodys, bind_ok]; exact hrest
      obtain ⟨c_o, ri_o, bg_o, hin_ok, hrio, hco_l, hco_c, hco_v⟩ :=
        hinner_s 4 0#usize (by decide) cur hcur_l hcur_c row_idx (by change row_idx.val = 404 + 8 * qi.val + 0; omega) hcur_v buf_g
      obtain ⟨m4, bg2, hrest, hm4_l, hm4_c, hm4_v⟩ :=
        ih qi1 (by change qi.val + 1 + rem = 21; omega) c_o hco_l hco_c ri_o hrio hco_v bg_o
      refine ⟨m4, bg2, ?_, hm4_l, hm4_c, hm4_v⟩
      have hbody : AspisV2Prover.f5w24_rank.ranks_joint_g_loop5.body g_ext queries pa { start := qi, «end» := Slice.len queries } cur row_idx buf_g =
          Result.ok (ControlFlow.cont ({ start := qi1, «end» := Slice.len queries }, c_o, ri_o, bg_o)) := by
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgu, bind_ok, bind_lift]; dsimp only [iu, u] at hfi_ok
        rw [hfi_ok, bind_ok, hunw_fi, bind_ok, hln_ok, bind_ok, hbase_ok, bind_ok, hin_ok, bind_ok]; rfl
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop5; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨m4, bg2, hloop5_ok, hm4_l, hm4_c, hm4_v⟩ :=
    hloop5 21 0#usize (by decide) m3 hm3_l hm3_c 404#usize (by decide) hm3_v bg1
  -- fold_f_to_g_dual relation_weights alpha[0] → next[i] = dual_NK (toPoints5 p) i
  obtain ⟨next_v, hnext_ok, hnext_l, hnext_c, hnext_v⟩ :=
    fold_f_to_g_dual_refines relation_weights 256 le_rfl (by omega) hrw_c (alpha.val[0]'(by rw [alpha.property]; decide)) (ha_c 0)
  have hnext_dual : ∀ i (hi : i < 256), absG (next_v.val[i]'(by omega)) = dual_NK (toPoints5 p) i := fun i hi => by
    rw [hnext_v i hi, ha0]; unfold foldGVal dual_NK; simp only [toPoints5_alpha]
    simp only [↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hq : ∀ h : ℕ, h < 4 →
        (if hh : 4 * i + h < relation_weights.val.length then algebraMap F G (absF (relation_weights.val[4 * i + h]'hh)) else 0) =
          dualWeight_NK (toPoints5 p) (4 * i + h) := fun h hh => by
      rw [dite_eq_left (by omega)]; exact hrw_v ⟨4 * i + h, by omega⟩
    simp only [Nat.add_zero]
    rw [show (if h : 4 * i < relation_weights.val.length then algebraMap F G (absF (relation_weights.val[4 * i]'h)) else 0) = dualWeight_NK (toPoints5 p) (4 * i) from by simpa using hq 0 (by decide), hq 1 (by decide), hq 2 (by decide), hq 3 (by decide)]
    ring
  -- Loop 6: rows 572..599 (r = 0..6, push_batch_f + push_batch_g, scaled by 4!)
  -- Loop 6: rows 572..599 (r = 0..6, push_batch_f + push_batch_g, scaled by 4!)
  obtain ⟨m5, hloop6_ok, hm5_l, hm5_c, hm5_v⟩ :=
    ranks_joint_g_loop6_nk_refines p relation_weights hrw_len hrw_c hrw_v g_ext hg_c hg_v alpha ha0 pa hpa_c hpa_v next_v hnext_l (fun i hi => hnext_c i (by omega)) hnext_dual
      7 0#usize (by decide) m4 hm4_l hm4_c 572#usize (by decide) hm4_v bf2 bg2
  -- Loop 7: column classes
  let cls (c : Fin 3072) : ℕ :=
    if c.val < 2048 then (if inactiveBoolNK (c.val % 1024) = false then 3 else 2)
    else (if V2.ZK3.Concrete.selected (c.val - 2048) = true then 1 else 0)
  obtain ⟨cls0, hcls0_ok, hcls0_v⟩ := vec_from_elem_ok' core.clone.CloneU8 (fun _ => rfl) 0#u8 3072#usize (by decide)
  have hloop7 : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 3072)
      (cl : alloc.vec.Vec U8) (hcl_l : cl.val.length = 3072)
      (hcl_v : ∀ c : Fin 3072, c.val < j.val → (cl.val[c.val]'(by omega)).val = cls c),
      ∃ cl1 : alloc.vec.Vec U8,
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop7 { start := j, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } active1 cl = Result.ok cl1 ∧
        ∃ hcl1_l : cl1.val.length = 3072,
        ∀ c : Fin 3072, (cl1.val[c.val]'(by rw [hcl1_l]; exact c.isLt)).val = cls c := by
    intro rem; induction rem with
    | zero =>
      intro j hj cl hcl_l hcl_v
      have hje : j = AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS := UScalar.val_eq_imp _ _ (by rw [AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS]; change j.val = 3072; omega)
      subst hje; refine ⟨cl, ?_, hcl_l, fun c => hcl_v c (by rw [AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS]; exact c.isLt)⟩
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop7; rw [loop]; dsimp only
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop7.body; dsimp only; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj cl hcl_l hcl_v
      have hjlt : j.val < 3072 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
        (by rw [AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS]; exact hjlt) (by rw [AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS]; decide)
      let c_u8 : U8 :=
        if j.val < 2048 then (if inactiveBoolNK (j.val % 1024) = false then 3#u8 else 2#u8)
        else (if V2.ZK3.Concrete.selected (j.val - 2048) = true then 1#u8 else 0#u8)
      have hc_u8_v : c_u8.val = cls ⟨j.val, hjlt⟩ := by unfold c_u8 cls; split_ifs <;> rfl
      have hbr_step : (if j < 2048#usize then do
            let i1 ← j % 1024#usize; let b ← Array.index_usize active1 i1
            let i2 ← if b then Result.ok 3#u8 else Result.ok 2#u8
            Result.ok (({ start := j1, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } : core.ops.range.Range Usize), i2)
          else do
            let i1 ← lift (Usize.wrapping_sub j 2048#usize); let b ← AspisV2Prover.f5w24_rank.selected i1
            let i2 ← if b then Result.ok 1#u8 else Result.ok 0#u8
            Result.ok (({ start := j1, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } : core.ops.range.Range Usize), i2)) =
          Result.ok (({ start := j1, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } : core.ops.range.Range Usize), c_u8) := by
        by_cases h2048 : j.val < 2048
        · rw [ite_eq_left (show j < 2048#usize from h2048)]
          obtain ⟨jm, hjm_ok, hjm_v⟩ := usize_rem_ok' j 1024#usize (by decide)
          have hga := arr_idx' active1 jm (by rw [active1.property, hjm_v]; exact Nat.mod_lt _ (by decide))
          rw [hjm_ok, bind_ok, hga, bind_ok]; simp only [hjm_v, show (1024#usize).val = 1024 from rfl, hact1_v (j.val % 1024) (Nat.mod_lt _ (by decide))]
          unfold c_u8; rw [ite_eq_left h2048]
          cases hin : inactiveBoolNK (j.val % 1024) <;> simp
        · rw [ite_eq_right (show ¬ j < 2048#usize from h2048), bind_lift]
          let jsub := Usize.wrapping_sub j 2048#usize
          have hjsub : jsub.val = j.val - 2048 := usize_sub_ok' j 2048#usize (by change 2048 ≤ j.val; omega)
          have hsel := selected_refines hrc jsub
          dsimp only [jsub] at hsel; rw [hsel, bind_ok, hjsub]
          unfold c_u8; rw [ite_eq_right h2048]
          cases hse : V2.ZK3.Concrete.selected (j.val - 2048) <;> simp
      have hmut := vec_idx_mut' cl j (by omega)
      let cl_m := alloc.vec.Vec.set cl j c_u8
      obtain ⟨cl1, hrest, hcl1_l, hcl1_v⟩ := ih j1 (by change j.val + 1 + rem = 3072; omega) cl_m
        (by simp [cl_m, hcl_l]) (fun c hc => by
          simp only [cl_m, alloc.vec.Vec.set_val_eq]
          by_cases hcj : c.val = j.val
          · have hce : c = ⟨j.val, hjlt⟩ := Fin.ext hcj; simp only [List.getElem_set_self, hce, hc_u8_v]
          · rw [List.getElem_set_ne (Ne.symm hcj) _]; exact hcl_v c (by change c.val < j.val + 1 at hc; omega))
      refine ⟨cl1, ?_, hcl1_l, hcl1_v⟩
      have hbody : AspisV2Prover.f5w24_rank.ranks_joint_g_loop7.body active1 { start := j, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } cl =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS }, cl_m)) := by
        unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop7.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hbr_step, prod_bind_ok, hmut, prod_bind_ok]
      unfold AspisV2Prover.f5w24_rank.ranks_joint_g_loop7; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨cls1, hloop7_ok, hcls1_l, hcls1_v⟩ := hloop7 3072 0#usize (by decide) cls0
    (by rw [hcls0_v, List.length_replicate]; rfl) (fun _ h => by simp at h)
  -- Eliminate groups on m5
  have hdm5 : (alloc.vec.Vec.deref_mut m5).1.val = m5.val := rfl
  obtain ⟨res, m_out, helim_ok, hres_l, hres_v⟩ :=
    eliminate_groups_flat_f5_refines hclr 600 3072 4 (by decide) (by decide) (by decide)
      (alloc.vec.Vec.deref_mut m5).1 (by rw [hdm5]; exact hm5_l)
      (fun idx hidx => by simpa only [hdm5] using hm5_c idx (by simpa only [hdm5] using hidx))
      600#usize AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS 4#usize rfl (by rw [AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS]; rfl) rfl
      (alloc.vec.Vec.deref cls1) (by simpa [alloc.vec.Vec.deref] using hcls1_l)
  have hclasses_blocks := concrete_joint_col_classes_nk p
  have hrank_eq : ∀ g : Fin 4,
      (res.val[g.val]'(by omega)).val =
        Module.finrank F (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ g.val ∧ v = (jointMatrixNK (toPoints5 p)).col c }) := fun g => by
    rw [hres_v g]
    have hset : { v : Fin 600 → F | ∃ j : Fin 3072, ((alloc.vec.Vec.deref cls1).val[j.val]'(by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hcls1_l]; exact j.isLt)).val ≤ g.val ∧
        v = (flatMat 600 3072 (alloc.vec.Vec.deref_mut m5).1.val (by rw [hdm5]; exact hm5_l)).col j } =
      { v : Fin 600 → F | ∃ j ∈ { c : Fin 3072 | cls c ≤ g.val }, v = (flatMat 600 3072 m5.val hm5_l).col j } := by
      ext v; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, by simpa only [alloc.vec.Vec.deref, Slice.from_val, hcls1_v j] using hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, by simpa only [alloc.vec.Vec.deref, Slice.from_val, hcls1_v j] using hj, rfl⟩
    rw [hset]
    exact rank_subspace_eq_of_row_equiv (flatMat 600 3072 m5.val hm5_l) (jointMatrixNK (toPoints5 p))
      jointRowPerm jointRowScale jointRowScale_ne_zero hm5_v { c : Fin 3072 | cls c ≤ g.val }
  have hi5 := vec_idx' res 0#usize (by rw [hres_l]; decide)
  have hi6 := vec_idx' res 1#usize (by rw [hres_l]; decide)
  have hi7 := vec_idx' res 2#usize (by rw [hres_l]; decide)
  have hi8 := vec_idx' res 3#usize (by rw [hres_l]; decide)
  let r_arr := Array.make 4#usize [res.val[0]'(by rw [hres_l]; decide), res.val[1]'(by rw [hres_l]; decide), res.val[2]'(by rw [hres_l]; decide), res.val[3]'(by rw [hres_l]; decide)]
  refine ⟨r_arr, ?_,
    (by simpa only [r_arr, Array.make_val, List.getElem_cons_zero, Fin.val_zero] using (hrank_eq 0).trans (congrArg (fun S : Submodule F (Fin 600 → F) => Module.finrank F ↥S) hclasses_blocks.1)),
    (by simpa only [r_arr, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, Fin.val_one] using (hrank_eq 1).trans (congrArg (fun S : Submodule F (Fin 600 → F) => Module.finrank F ↥S) hclasses_blocks.2.1)),
    (by simpa only [r_arr, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, Fin.val_two] using (hrank_eq 2).trans (congrArg (fun S : Submodule F (Fin 600 → F) => Module.finrank F ↥S) hclasses_blocks.2.2.1)),
    (by simpa only [r_arr, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, show ((3 : Fin 4).val) = 3 from rfl] using (hrank_eq 3).trans (congrArg (fun S : Submodule F (Fin 600 → F) => Module.finrank F ↥S) hclasses_blocks.2.2.2))⟩
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g
  simp only [eq_f5w24_format_QUERIES, eq_f5w24_rank_ranks_joint_g_loop1,
    eq_f5w24_rank_ranks_joint_g_ROWS, eq_f5w24_rank_ranks_joint_g_NCOLS,
    eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_decic_Decic_ZERO,
    eq_f5w24_weights_powers_g, eq_f5w24_rank_ranks_joint_g_loop3,
    eq_f5w24_rank_ranks_joint_g_loop4,
    eq_f5w24_rank_fold_f_to_g_dual, eq_f5w24_rank_ranks_joint_g_loop6,
    eq_f5w24_rank_ranks_joint_g_loop7, eq_f5w24_rank_eliminate_groups_flat_f5]
  have hqlen_eq : Slice.len queries = AspisV2Prover.f5w24_format.QUERIES := UScalar.val_eq_imp _ _ (by rw [AspisV2Prover.f5w24_format.QUERIES]; exact hqlen)
  have hm_q : massert (Slice.len queries = AspisV2Prover.f5w24_format.QUERIES) = Result.ok () := by unfold massert; rw [ite_eq_left hqlen_eq]
  have hm_207 : massert (215#i32 = 215#i32) = Result.ok () := by unfold massert; rw [ite_eq_left rfl]
  have hm_280 : massert (280#i32 = 280#i32) = Result.ok () := by unfold massert; rw [ite_eq_left rfl]
  have hm_600 : massert (600#usize = 600#usize) = Result.ok () := by unfold massert; rw [ite_eq_left rfl]
  dsimp only [total_u] at hm0_ok
  rw [hm_q, bind_ok, hloop0_ok, prod_bind_ok]
  change (do massert (215#i32 = 215#i32)
             massert (280#i32 = 280#i32)
             AspisV2Prover.f5w24_rank.ranks_joint_g_loop1 { start := 0#usize, «end» := 1024#usize } active1
             let i1 ← AspisV2Prover.f5w24_rank.ranks_joint_g.ROWS
             let i2 ← lift (Usize.wrapping_mul i1 AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS)
             let m ← alloc.vec.from_elem Quintic.Insts.CoreCloneClone Quintic.ZERO i2
             let d ← alpha.index_usize 0#usize
             let a ← AspisV2Prover.f5w24_weights.powers_g 4#usize d
             let d1 ← alpha.index_usize 1#usize
             let b ← AspisV2Prover.f5w24_weights.powers_g 4#usize d1
             let (m1, row_idx, buf_f1) ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2 { start := 0#usize, «end» := 8#usize } w m 0#usize (Array.repeat 1024#usize Quintic.ZERO)
             let (m2, row_idx1, buf_f2) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop3 { start := 0#usize, «end» := queries.len } queries m1 row_idx buf_f1
             let (m3, row_idx2, buf_g1) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop4 { start := 0#usize, «end» := 64#usize } g_ext m2 row_idx1 (Array.repeat 1024#usize Decic.ZERO) a b
             let (m4, row_idx3, buf_g2) ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5 { start := 0#usize, «end» := queries.len } g_ext queries m3 row_idx2 buf_g1 a
             let d2 ← alpha.index_usize 0#usize
             let next ← AspisV2Prover.f5w24_rank.fold_f_to_g_dual relation_weights d2
             let (m5, row_idx4) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6 { start := 0#usize, «end» := 7#usize } relation_weights g_ext m4 row_idx3 buf_f2 buf_g2 a next
             massert (row_idx4 = i1)
             let classes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
             let classes1 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop7 { start := 0#usize, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } active1 classes
             let (s, _) ← lift m5.deref_mut
             let (res, _) ← AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5 s i1 AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS classes1.deref 4#usize
             let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 0#usize
             let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 1#usize
             let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 2#usize
             let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 3#usize
             Result.ok (Array.make 4#usize [i5, i6, i7, i8] rfl)) = Result.ok r_arr
  rw [hm_207, bind_ok, hm_280, bind_ok, hloop1_ok, bind_ok, ranks_joint_g_rows_eq, bind_ok, bind_lift,
      hm0_ok, bind_ok, hga0, bind_ok]
  have hpa_ok' : AspisV2Prover.f5w24_weights.powers_g 4#usize (alpha.val[(0#usize).val]'(by rw [alpha.property]; decide)) = Result.ok pa := hpa_ok
  have hpb_ok' : AspisV2Prover.f5w24_weights.powers_g 4#usize (alpha.val[(1#usize).val]'(by rw [alpha.property]; decide)) = Result.ok pb := hpb_ok
  have hnext_ok' : AspisV2Prover.f5w24_rank.fold_f_to_g_dual relation_weights (alpha.val[(0#usize).val]'(by rw [alpha.property]; decide)) = Result.ok next_v := hnext_ok
  rw [hpa_ok', bind_ok, hga1, bind_ok, hpb_ok', bind_ok, hloop2_ok, prod_bind_ok]
  change (do let (m2, row_idx1, buf_f2) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop3 { start := 0#usize, «end» := queries.len } queries m1 24#usize bf1
             let (m3, row_idx2, buf_g1) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop4 { start := 0#usize, «end» := 64#usize } g_ext m2 row_idx1 (Array.repeat 1024#usize Decic.ZERO) pa pb
             let (m4, row_idx3, buf_g2) ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5 { start := 0#usize, «end» := queries.len } g_ext queries m3 row_idx2 buf_g1 pa
             let d2 ← Result.ok (alpha.val[(0#usize).val]'(by rw [alpha.property]; decide))
             let next ← AspisV2Prover.f5w24_rank.fold_f_to_g_dual relation_weights d2
             let (m5, row_idx4) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6 { start := 0#usize, «end» := 7#usize } relation_weights g_ext m4 row_idx3 buf_f2 buf_g2 pa next
             massert (row_idx4 = 600#usize)
             let classes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
             let classes1 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop7 { start := 0#usize, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } active1 classes
             let (s, _) ← lift m5.deref_mut
             let (res, _) ← AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5 s 600#usize AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS classes1.deref 4#usize
             let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 0#usize
             let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 1#usize
             let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 2#usize
             let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 3#usize
             Result.ok (Array.make 4#usize [i5, i6, i7, i8] rfl)) = Result.ok r_arr
  rw [hloop3_ok, prod_bind_ok]
  change (do let (m3, row_idx2, buf_g1) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop4 { start := 0#usize, «end» := 64#usize } g_ext m2 276#usize (Array.repeat 1024#usize Decic.ZERO) pa pb
             let (m4, row_idx3, buf_g2) ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5 { start := 0#usize, «end» := queries.len } g_ext queries m3 row_idx2 buf_g1 pa
             let d2 ← Result.ok (alpha.val[(0#usize).val]'(by rw [alpha.property]; decide))
             let next ← AspisV2Prover.f5w24_rank.fold_f_to_g_dual relation_weights d2
             let (m5, row_idx4) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6 { start := 0#usize, «end» := 7#usize } relation_weights g_ext m4 row_idx3 bf2 buf_g2 pa next
             massert (row_idx4 = 600#usize)
             let classes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
             let classes1 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop7 { start := 0#usize, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } active1 classes
             let (s, _) ← lift m5.deref_mut
             let (res, _) ← AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5 s 600#usize AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS classes1.deref 4#usize
             let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 0#usize
             let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 1#usize
             let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 2#usize
             let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 3#usize
             Result.ok (Array.make 4#usize [i5, i6, i7, i8] rfl)) = Result.ok r_arr
  rw [hloop4_ok, prod_bind_ok]
  have hpa_cd : ∀ d ∈ pa.val, Pin9ProverHelpers.CanonD d := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    have hk4 : k < 4 := by rw [pa.property] at hk; exact hk
    have cg := hpa_c ⟨k, hk4⟩
    unfold CanonG CanonF CanonM31 limb at cg
    constructor
    · intro i hi
      match i, hi with
      | 0, _ => exact cg.1.1
      | 1, _ => exact cg.1.2.1
      | 2, _ => exact cg.1.2.2.1
      | 3, _ => exact cg.1.2.2.2.1
      | 4, _ => exact cg.1.2.2.2.2
    · intro i hi
      match i, hi with
      | 0, _ => exact cg.2.1
      | 1, _ => exact cg.2.2.1
      | 2, _ => exact cg.2.2.2.1
      | 3, _ => exact cg.2.2.2.2.1
      | 4, _ => exact cg.2.2.2.2.2
  change (do let (m4, row_idx3, buf_g2) ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5 { start := 0#usize, «end» := queries.len } g_ext queries m3 404#usize bg1 pa
             let d2 ← Result.ok (alpha.val[(0#usize).val]'(by rw [alpha.property]; decide))
             let next ← AspisV2Prover.f5w24_rank.fold_f_to_g_dual relation_weights d2
             let (m5, row_idx4) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6 { start := 0#usize, «end» := 7#usize } relation_weights g_ext m4 row_idx3 bf2 buf_g2 pa next
             massert (row_idx4 = 600#usize)
             let classes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
             let classes1 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop7 { start := 0#usize, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } active1 classes
             let (s, _) ← lift m5.deref_mut
             let (res, _) ← AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5 s 600#usize AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS classes1.deref 4#usize
             let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 0#usize
             let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 1#usize
             let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 2#usize
             let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 3#usize
             Result.ok (Array.make 4#usize [i5, i6, i7, i8] rfl)) = Result.ok r_arr
  rw [Pin9ProverHelpers.ranks_joint_g_loop5_eq_of_canon _ _ _ _ _ _ pa hpa_cd, hloop5_ok, prod_bind_ok]
  change (do let d2 ← Result.ok (alpha.val[(0#usize).val]'(by rw [alpha.property]; decide))
             let next ← AspisV2Prover.f5w24_rank.fold_f_to_g_dual relation_weights d2
             let (m5, row_idx4) ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop6 { start := 0#usize, «end» := 7#usize } relation_weights g_ext m4 572#usize bf2 bg2 pa next
             massert (row_idx4 = 600#usize)
             let classes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
             let classes1 ← AspisV2Prover.f5w24_rank.ranks_joint_g_loop7 { start := 0#usize, «end» := AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS } active1 classes
             let (s, _) ← lift m5.deref_mut
             let (res, _) ← AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5 s 600#usize AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS classes1.deref 4#usize
             let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 0#usize
             let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 1#usize
             let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 2#usize
             let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 3#usize
             Result.ok (Array.make 4#usize [i5, i6, i7, i8] rfl)) = Result.ok r_arr
  rw [bind_ok, hnext_ok', bind_ok, hloop6_ok, prod_bind_ok]
  have hcls0_ok' : alloc.vec.from_elem core.clone.CloneU8 0#u8 AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS = Result.ok cls0 := by
    rw [show AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS = 3072#usize from by unfold AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS; rfl]
    exact hcls0_ok
  rw [hm_600, bind_ok, hcls0_ok', bind_ok, hloop7_ok, bind_ok, bind_lift]
  change (do let (res, _) ← AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5 m5.deref_mut.1 600#usize AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS cls1.deref 4#usize
             let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 0#usize
             let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 1#usize
             let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 2#usize
             let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) res 3#usize
             Result.ok (Array.make 4#usize [i5, i6, i7, i8] rfl)) = Result.ok r_arr
  rw [helim_ok, prod_bind_ok]
  rw [hi5, bind_ok, hi6, bind_ok, hi7, bind_ok, hi8, bind_ok]
  rfl

/-! ### 4. `hiding_rank_f5` exact equivalence with `StrictRank.basis ∧ fourNK` -/

/-- **Headline `AspisV2ProverPin8.f5w24_rank.hiding_rank_f5` refinement**: given the four ranks returned by
`ranks_joint_g` and canonical decic helper multipliers `(a, b)`, `hiding_rank_f5 r a b` returns
`Result.ok true` if and only if the `2 × 2` helper-multiplier determinant is nonzero
(`absF a.lo * absF b.hi ≠ absF a.hi * absF b.lo`, matching `StrictRank.determinantTest`) AND
`fourNK (blocksNK (toPoints5 p))` holds. -/
theorem hiding_rank_f5_nk_refines (p : Points) (r : Array Usize 4#usize)
    (hr0 : (r.val[0]'(by rw [r.property]; decide)).val = Module.finrank F (spareDNK (blocksNK (toPoints5 p))))
    (hr1 : (r.val[1]'(by rw [r.property]; decide)).val = Module.finrank F (allDNK (blocksNK (toPoints5 p))))
    (hr2 : (r.val[2]'(by rw [r.property]; decide)).val = Module.finrank F (LinearMap.range (blocksNK (toPoints5 p)).random))
    (hr3 : (r.val[3]'(by rw [r.property]; decide)).val = Module.finrank F (LinearMap.range (blocksNK (toPoints5 p)).whole))
    (a b : Decic) (ha : CanonG a) (hb : CanonG b) :
    AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 r a b =
      Result.ok (decide ((absF a.lo * absF b.hi ≠ absF a.hi * absF b.lo) ∧ fourNK (blocksNK (toPoints5 p)))) := by
  rw [eq_f5w24_rank_hiding_rank_f5]
  unfold AspisV2Prover.f5w24_rank.hiding_rank_f5
  obtain ⟨q, hq_ok, cq, aq⟩ := f_mul a.lo b.hi ha.1 hb.2
  obtain ⟨q1, hq1_ok, cq1, aq1⟩ := f_mul a.hi b.lo ha.2 hb.1
  have hne := quintic_ne_refines q q1 cq cq1
  rw [aq, aq1] at hne
  rw [hq_ok, bind_ok, hq1_ok, bind_ok, hne, bind_ok]
  by_cases hdet : absF a.lo * absF b.hi ≠ absF a.hi * absF b.lo
  · rw [decide_eq_true hdet, ite_eq_left rfl]
    have hg0 := arr_idx' r 0#usize (by rw [r.property]; decide)
    have hg1 := arr_idx' r 1#usize (by rw [r.property]; decide)
    have hg2 := arr_idx' r 2#usize (by rw [r.property]; decide)
    have hg3 := arr_idx' r 3#usize (by rw [r.property]; decide)
    rw [hg1, bind_ok, hg0, bind_ok, bind_lift]
    have hr0_le : (r.val[0]'(by rw [r.property]; decide)).val ≤ 600 := by
      rw [hr0]; have hle := Submodule.finrank_le (spareDNK (blocksNK (toPoints5 p)))
      simpa [Module.finrank_pi] using hle
    have hadd1 : (Usize.wrapping_add (r.val[0]'(by rw [r.property]; decide)) 1#usize).val =
        (r.val[0]'(by rw [r.property]; decide)).val + 1 := usize_add_ok' _ 1#usize (by change (r.val[0]'(by rw [r.property]; decide)).val + 1 ≤ 2 ^ 30; omega)
    have hiff1 : (r.val[1]'(by rw [r.property]; decide) = Usize.wrapping_add (r.val[0]'(by rw [r.property]; decide)) 1#usize) ↔
        Module.finrank F (allDNK (blocksNK (toPoints5 p))) = Module.finrank F (spareDNK (blocksNK (toPoints5 p))) + 1 := by
      constructor
      · intro h; have := congrArg UScalar.val h; omega
      · intro h; exact UScalar.val_eq_imp _ _ (by omega)
    by_cases hf1 : Module.finrank F (allDNK (blocksNK (toPoints5 p))) = Module.finrank F (spareDNK (blocksNK (toPoints5 p))) + 1
    · have hiff1' : (r.val[(1#usize).val]'(by rw [r.property]; decide) = Usize.wrapping_add (r.val[(0#usize).val]'(by rw [r.property]; decide)) 1#usize) := hiff1.mpr hf1
      rw [ite_eq_left hiff1', hg3, bind_ok, hg2, bind_ok]
      have hiff2 : (r.val[3]'(by rw [r.property]; decide) = r.val[2]'(by rw [r.property]; decide)) ↔
          Module.finrank F (LinearMap.range (blocksNK (toPoints5 p)).whole) = Module.finrank F (LinearMap.range (blocksNK (toPoints5 p)).random) := by
        constructor
        · intro h; have := congrArg UScalar.val h; omega
        · intro h; exact UScalar.val_eq_imp _ _ (by omega)
      congr 1; apply decide_eq_decide.mpr
      have hiff2' : (r.val[(3#usize).val]'(by rw [r.property]; decide) = r.val[(2#usize).val]'(by rw [r.property]; decide)) ↔
          Module.finrank F (LinearMap.range (blocksNK (toPoints5 p)).whole) = Module.finrank F (LinearMap.range (blocksNK (toPoints5 p)).random) := hiff2
      rw [hiff2']
      simp only [fourNK, hf1, true_and]
      exact (and_iff_right hdet).symm
    · have hiff1' : ¬ (r.val[(1#usize).val]'(by rw [r.property]; decide) = Usize.wrapping_add (r.val[(0#usize).val]'(by rw [r.property]; decide)) 1#usize) := fun h => hf1 (hiff1.mp h)
      rw [ite_eq_right hiff1']
      congr 1; symm; apply decide_eq_false
      intro ⟨_, h4⟩; exact hf1 h4.1
  · rw [decide_eq_false hdet, ite_eq_right (by decide : ¬ (false = true))]
    congr 1; symm; apply decide_eq_false
    intro ⟨hd, _⟩; exact hdet hd

#print axioms concrete_joint_col_classes_nk
#print axioms ranks_joint_g_loop6_nk_refines
#print axioms ranks_joint_g_nk_refines
#print axioms hiding_rank_f5_nk_refines

end V2.NKWallet.Arith
