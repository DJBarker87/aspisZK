import nkmodel.Base
import nkmodel.certs.Mask
import nkmodel.certs.Trace
import nkmodel.certs.Helper
import nkmodel.certs.D
import Rank5.Products
import Rank5.Pin3.Ranks

/-!
# Certified Masking Rank Minors and Joint Layout for `V2-PIN-8` / `NKSPLIT`

Certifies the exact NKSPLIT masking geometry (215 active rows, 809 inactive rows,
220 common free rows, 744 spare D columns, 8,246 relation-free base draws, D balancing
row 960, 1,618 inactive helper entries, 430 active helper entries) and lifts the four
Lean-verified GF(`2^31 - 1`) square right-inverse certificates emitted by `gen_rank.py`
(`Mask 92×744 → 91`, `Trace 119×220 → 119`, `Helper 254×809 → 209`, `D 416×744 → 319`)
to `M`, `F`, and `G` right-inverse, non-zero determinant, and exact rank theorems.

Also proves that `traceMatrixNK p = V2.ZK5.Concrete.traceMatrix p` identically (since the
two newly active coefficient-order positions `0` and `752` are not common free rows and
`1023` remains inactive), and re-proves the structural joint-matrix rank step
(`spare_zero_nk`, `active_zero_nk`, `constant_unit_nk`, `joint_strict_nk`, `joint_pass_nk`)
for the 809-inactive-row (`2362`-spare-column, `430`-active-column) NKSPLIT partition.
-/

noncomputable section
namespace V2Model.NK.Rank

open V2.Sound V2.Sound.IOP.Payment V2.ZK5.Concrete V2.ZK5.Concrete.Fibre V2.ZK5.Packed V2.ZK5.Packed.Eval V2.ZK5.Honest
open LinearMap Module
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Exact NKSPLIT active/inactive mask and layout verification -/

/-- The 64-block active row bitmask of the 139-link NKSPLIT schedule (`nksplit/overlay.py`):
identical to B3 except block 0 gains bit 0 (`6144 → 6145`, logical row 0) and block 3 gains
bit 11 (`0 → 2048`, logical row 59). -/
def activeMasksNK : List ℕ :=
  [6145, 6144, 6145, 2048, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
   6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6144, 6145, 6144, 6145, 2049, 6144, 6145,
   2049, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
   6145, 6145, 6145, 6145, 6145, 4097, 6145, 6145, 4097, 26214, 26214, 26214, 26214, 26214, 26214,
   725]

/-- Coefficient-order inactivity predicate for NKSPLIT (`j < 1024`). -/
def inactiveBoolNK (j : ℕ) : Bool :=
  !((activeMasksNK[V2.ZK5.Concrete.row j / 16]?.getD 0).testBit (V2.ZK5.Concrete.row j % 16))

/-- `inactiveBoolNK` agrees with `Base.inactiveNK` on every coefficient-order index `j < 1024`. -/
theorem inactiveBoolNK_matches_base :
    ∀ j : Fin 1024, inactiveBoolNK j.val = inactiveNK j.val := by
  decide

/-- Exact NKSPLIT column counts: `809` inactive, `215` active, `220` common free, `744` spare D. -/
theorem inactiveCountNK : ((List.range 1024).filter inactiveBoolNK).length = 809 := by decide
theorem activeCountNK : ((List.range 1024).filter fun j => !inactiveBoolNK j).length = 215 := by decide
theorem commonCountNK : ((List.range 1024).filter common).length = 220 := by decide
theorem spareCountNK : ((List.range 1024).filter fun j => !selected j).length = 744 := by decide

/-- Row `1023` (coefficient index `1023`) remains inactive, and all 280 selected D positions
remain inactive. -/
theorem inactiveNK_1023 : inactiveBoolNK 1023 = true := by decide

theorem selected_inactiveNK : ∀ j : Fin 1024, selected j.val = true → inactiveBoolNK j.val = true := by
  decide

/-- The first spare inactive coefficient-order index `j` maps to logical row `960`
(the NKSPLIT D balancing row). -/
theorem balanceRowNK :
    (((List.range 1024).filter fun j => !selected j && inactiveBoolNK j)[0]?.map
      V2.ZK5.Concrete.row) = some 960 := by
  decide

/-- The only coefficient-order positions where NKSPLIT inactivity differs from B3 (`Rank5`)
are `0` (logical row 0) and `752` (logical row 59). -/
theorem inactiveBoolNK_diff_b3 :
    (List.range 1024).filter (fun j => inactiveBoolNK j != V2.ZK5.Concrete.inactive j) = [0, 752] := by
  decide

/-- On all 220 common free columns, NKSPLIT inactivity equals B3 inactivity identically. -/
theorem common_inactive_eq_b3 :
    ∀ j : Fin 1024, common j.val = true → inactiveBoolNK j.val = V2.ZK5.Concrete.inactive j.val := by
  decide

/-- Relation-free base draws (`row < 1023`) remain unchanged at `8,246`. -/
theorem freeBaseDrawsNK : Fintype.card V2.ZK5.Concrete.Free = 8246 :=
  V2.ZK5.Concrete.sizeFree

/-! ## 2. Exact NKSPLIT masking matrices (`Trace`, `Mask`, `Helper`, `D`, `Joint`) -/

section Matrices
variable (p : Points)

def W_NK (r j : ℕ) : F :=
  if r = 0 then (if inactiveBoolNK j then 1 else 0)
  else if r < 8 then weights p (r - 1) j else algebraMap M F (leaf p (r - 8) j)

def dualWeight_NK (j : ℕ) : G :=
  algebraMap F G (∑ k ∈ Finset.range 8, p.kappa ^ k * W_NK p k j)

def dual_NK (i : ℕ) : G :=
  (∑ h ∈ Finset.range 4, dualWeight_NK p (4 * i + h) * p.alpha ^ ((4 - h) % 4)) / 4

def L_NK (r j : ℕ) : G :=
  let i := j / 4
  let t := j % 4
  let s := i % 4
  if r < 64 then if j / 16 = r then p.alpha ^ t * p.beta ^ s else 0
  else if r < 148 then
    if s = (r - 64) % 4 then p.alpha ^ t *
      algebraMap F G (algebraMap M F (line (p.node ⟨((r - 64) / 4) % 21, by omega⟩) (4 * (j / 16)) 8))
    else 0
  else
    let d := (r - 148) / 2
    if r % 2 = 0 then
      if t ≤ d ∧ d < t + 4 then dualWeight_NK p (4 * i + (t + 8 - d) % 4) / 4 else 0
    else if s ≤ d ∧ d < s + 4 then p.alpha ^ t * dual_NK p (4 * (i / 4) + (s + 8 - d) % 4) / 4 else 0

/-- NKSPLIT `Trace` matrix (`119 × 220` over `M`). -/
def traceMatrixNK : Matrix (Fin 119) (Fin 220) M :=
  fun i k =>
    let j := column common k.val
    baseEntry p i.val j - (if inactiveBoolNK j then baseEntry p i.val 1023 else 0)

/-- NKSPLIT `Mask` matrix (`92 × 744` over `F`). -/
def maskW_NK : Matrix (Fin 92) (Fin 744) F :=
  fun i k => W_NK p i.val (column (fun t => !selected t) k.val)

/-- NKSPLIT `Helper` matrix (`254 × 809` over `G`). -/
def helperMatrixNK : Matrix (Fin 254) (Fin 809) G :=
  fun i k =>
    let j := column inactiveBoolNK k.val
    if i.val < 92 then algebraMap F G (W_NK p i.val j) else L_NK p (i.val - 92) j

/-- NKSPLIT `D` matrix (`416 × 744` over `F`). -/
def directMatrixNK : Matrix (Fin 416) (Fin 744) F :=
  fun i k =>
    let j := column (fun t => !selected t) k.val
    if i.val < 92 then W_NK p i.val j
    else coord field_tower.1.ne_zero (L_NK p ((i.val - 92) / 2) j) (i.val % 2)

/-- NKSPLIT joint matrix (`600 × 3072` over `F`). -/
def jointMatrixNK : Matrix (Fin 600) (Fin 3072) F :=
  fun i k =>
    let j := k.val % 1024
    let col : Fin 3 := ⟨k.val / 1024, by omega⟩
    if i.val < 276 then if i.val / 92 = col.val then W_NK p (i.val % 92) j else 0
    else coord field_tower.1.ne_zero (p.g col * L_NK p ((i.val - 276) / 2) j) (i.val % 2)

/-- `traceMatrixNK p` is byte-identical to `V2.ZK5.Concrete.traceMatrix p` for EVERY `p`. -/
theorem traceMatrixNK_eq_b3 : traceMatrixNK p = V2.ZK5.Concrete.traceMatrix p := by
  ext i k
  unfold traceMatrixNK V2.ZK5.Concrete.traceMatrix
  have hcol_lt : column common k.val < 1024 := (column_spec common k.val).1
  have hcol_mem : common (column common k.val) = true := by
    have hlt : k.val < ((List.range 1024).filter common).length := by rw [commonCountNK]; exact k.isLt
    have hget : column common k.val = ((List.range 1024).filter common)[k.val]'hlt := by
      unfold column; rw [List.getElem?_eq_getElem hlt]; rfl
    rw [hget]
    exact (List.mem_filter.mp (List.getElem_mem hlt)).2
  dsimp only
  rw [common_inactive_eq_b3 ⟨column common k.val, hcol_lt⟩ hcol_mem]

end Matrices

/-! ## 3. Exact 809-inactive-row (`2362`-spare, `430`-active) joint block partition -/

/-- Column map for the `2,362 = 2 × 809 + 744` spare columns of `jointMatrixNK`. -/
def spareColNK (k : Fin 2362) : Fin 3072 :=
  if h : k.val < 1618 then
    let j := column inactiveBoolNK (k.val % 809)
    ⟨1024 * (k.val / 809) + j, by have := (column_spec inactiveBoolNK (k.val % 809)).1; omega⟩
  else ⟨2048 + (spareIndex ⟨k.val - 1618, by omega⟩).val, by omega⟩

/-- Column map for the `430 = 2 × 215` active helper columns of `jointMatrixNK`. -/
def activeColNK (k : Fin 430) : Fin 3072 :=
  ⟨1024 * (k.val / 215) + column (fun j => !inactiveBoolNK j) (k.val % 215),
    by have := (column_spec (fun j => !inactiveBoolNK j) (k.val % 215)).1; omega⟩

/-- Parameterized block decomposition for the NKSPLIT `2362 / 280 / 430` partition. -/
structure BlocksNK (K : Type) [Field K] where
  spare : (Fin 2362 → K) →ₗ[K] (Fin 600 → K)
  selected : (Fin 280 → K) →ₗ[K] (Fin 600 → K)
  active : (Fin 430 → K) →ₗ[K] (Fin 600 → K)

def BlocksNK.random {K : Type} [Field K] (B : BlocksNK K) :
    ((Fin 2362 → K) × (Fin 280 → K)) →ₗ[K] (Fin 600 → K) :=
  B.spare.coprod B.selected

def BlocksNK.whole {K : Type} [Field K] (B : BlocksNK K) :
    (((Fin 2362 → K) × (Fin 280 → K)) × (Fin 430 → K)) →ₗ[K] (Fin 600 → K) :=
  B.random.coprod B.active

def BlocksNK.Pass {K : Type} [Field K] (B : BlocksNK K) : Prop :=
  range B.active ≤ range B.random ∧ finrank K (range B.spare) < finrank K (range B.random)

def restrictColsNK (p : Points) {n : ℕ} (index : Fin n → Fin 3072) : Matrix (Fin 600) (Fin n) F :=
  fun i j => jointMatrixNK p i (index j)

def blocksNK (p : Points) : BlocksNK F where
  spare := (restrictColsNK p spareColNK).mulVecLin
  selected := (restrictColsNK p maskCol).mulVecLin
  active := (restrictColsNK p activeColNK).mulVecLin

theorem terminal_entry_nk (p : Points) (k : Fin 3072) :
    terminal ((jointMatrixNK p).col k) =
      if 2048 ≤ k.val then W_NK p 4 (k.val % 1024) else 0 := by
  change (if 2 = k.val / 1024 then W_NK p 4 (k.val % 1024) else 0) = _
  simp only [show 2 = k.val / 1024 ↔ 2048 ≤ k.val by omega]

theorem W_NK_eq_W_of_ne_zero (p : Points) (r j : ℕ) (hr : r ≠ 0) :
    W_NK p r j = W p r j := by
  unfold W_NK W; simp [hr]

theorem spare_zero_nk (p : Points) : range (blocksNK p).spare ≤ ker terminal := by
  unfold blocksNK; dsimp only
  rw [Matrix.range_mulVecLin, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  change terminal ((jointMatrixNK p).col (spareColNK k)) = 0
  unfold spareColNK
  split
  · rw [terminal_entry_nk]
    have hlt : column inactiveBoolNK (k.val % 809) < 1024 :=
      (column_spec inactiveBoolNK (k.val % 809)).1
    rw [ite_eq_right (by dsimp only; omega)]
  · rename_i h
    let i : Fin 744 := ⟨k.val - 1618, by omega⟩
    rw [terminal_entry_nk]
    change (if 2048 ≤ 2048 + (spareIndex i).val then
      W_NK p 4 ((2048 + (spareIndex i).val) % 1024) else 0) = 0
    rw [ite_eq_left (by omega), show (2048 + (spareIndex i).val) % 1024 = (spareIndex i).val by omega,
      W_NK_eq_W_of_ne_zero p 4 _ (by decide), zeroWeight]

theorem active_zero_nk (p : Points) : range (blocksNK p).active ≤ ker terminal := by
  unfold blocksNK; dsimp only
  rw [Matrix.range_mulVecLin, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  change terminal ((jointMatrixNK p).col (activeColNK k)) = 0
  rw [terminal_entry_nk]
  have hlt : column (fun j => !inactiveBoolNK j) (k.val % 215) < 1024 :=
    (column_spec (fun j => !inactiveBoolNK j) (k.val % 215)).1
  rw [ite_eq_right (by unfold activeColNK; dsimp only; omega)]

theorem constant_unit_nk (p : Points) :
    ∃ z, positive z = 0 ∧ terminal ((blocksNK p).selected z) = 1 := by
  refine ⟨Pi.single (270 : Fin 280) 1, ?_, ?_⟩
  · funext j
    have h : (⟨j.val, by omega⟩ : Fin 280) ≠ 270 := by
      intro he; have : j.val = 270 := congrArg Fin.val he; omega
    simp only [positive, pi_apply, LinearMap.smul_apply, proj_apply, Pi.single_eq_of_ne h,
      smul_zero, Pi.zero_apply]
  · change terminal ((restrictColsNK p maskCol).mulVecLin _) = 1
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    change terminal ((jointMatrixNK p).col (maskCol 270)) = 1
    rw [terminal_entry_nk]
    change W_NK p 4 (maskIndex 0 0) = 1
    rw [W_NK_eq_W_of_ne_zero p 4 _ (by decide)]
    exact (onMask p 0 0).trans (pow_zero _)

theorem joint_strict_nk (p : Points) :
    finrank F (range (blocksNK p).spare) < finrank F (range (blocksNK p).random) := by
  obtain ⟨z, _, h⟩ := constant_unit_nk p
  apply Submodule.finrank_lt_finrank_of_lt
  rw [BlocksNK.random, range_coprod]
  exact lt_of_le_not_ge le_sup_left fun le => one_ne_zero
    (h.symm.trans (spare_zero_nk p (le (Submodule.mem_sup_right (mem_range_self _ z)))))

theorem whole_sub_nk (p : Points) :
    range (blocksNK p).whole ≤ range (jointMatrixNK p).mulVecLin := by
  have sub {n : ℕ} (f : Fin n → Fin 3072) :
      range (restrictColsNK p f).mulVecLin ≤ range (jointMatrixNK p).mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨f k, rfl⟩
  rw [BlocksNK.whole, BlocksNK.random, range_coprod, range_coprod]
  exact sup_le (sup_le (sub spareColNK) (sub maskCol)) (sub activeColNK)

theorem joint_pass_nk (p : Points) (lo : 509 ≤ finrank F (range (blocksNK p).spare))
    (hi : finrank F (range (jointMatrixNK p).mulVecLin) ≤ 510) :
    (blocksNK p).Pass := by
  have rise := joint_strict_nk p
  have sub : range (blocksNK p).random ≤ range (blocksNK p).whole := by
    rw [BlocksNK.whole, range_coprod]; exact le_sup_left
  have cap := (Submodule.finrank_mono (whole_sub_nk p)).trans hi
  have eq : finrank F (range (blocksNK p).random) = finrank F (range (blocksNK p).whole) := by
    have hle := Submodule.finrank_mono sub; omega
  have heq : range (blocksNK p).random = range (blocksNK p).whole :=
    Submodule.eq_of_le_of_finrank_eq sub eq
  refine ⟨?_, rise⟩
  rw [heq, BlocksNK.whole, range_coprod]
  exact le_sup_right

/-! ## 4. Certified GF(`2^31 - 1`) right-inverse and full-rank theorems for all four NKSPLIT minors -/

private theorem rank_eq_of_right_inv {K : Type} [Field K] {n : ℕ}
    {A R : Matrix (Fin n) (Fin n) K} (h : A * R = 1) :
    A.det ≠ 0 ∧ A.rank = n := by
  have hdet : A.det ≠ 0 := by
    intro hz
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hsurj : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨R.mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have hr : A.rank = n := by
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hdet, hr⟩

/-- **Certified NKSPLIT `Mask` minor (`92 × 744`, rank `91`)** over `F`. -/
theorem maskCertNK :
    let A := (algebraMap M F).mapMatrix (matrix 91 V2Model.NK.Certs.Mask.lhs)
    let R := (algebraMap M F).mapMatrix (inverseTable 91 V2Model.NK.Certs.Mask.rhs)
    A * R = 1 ∧ A.det ≠ 0 ∧ A.rank = 91 := by
  have hinv : (algebraMap M F).mapMatrix (matrix 91 V2Model.NK.Certs.Mask.lhs) *
      (algebraMap M F).mapMatrix (inverseTable 91 V2Model.NK.Certs.Mask.rhs) = 1 := by
    rw [← map_mul, V2Model.NK.Certs.Mask.identity, map_one]
  exact ⟨hinv, rank_eq_of_right_inv hinv⟩

/-- **Certified NKSPLIT `Trace` minor (`119 × 220`, rank `119`)** over `M`, together with
full rank `119` of the concrete `traceMatrixNK (Base.sample vector)` matrix. -/
theorem traceCertNK :
    let A := matrix 119 V2Model.NK.Certs.Trace.lhs
    let R := inverseTable 119 V2Model.NK.Certs.Trace.rhs
    A * R = 1 ∧ A.det ≠ 0 ∧ A.rank = 119 ∧
    (traceMatrixNK (Base.sample vector)).rank = 119 := by
  have hinv := V2Model.NK.Certs.Trace.identity
  obtain ⟨hdet, hrk⟩ := rank_eq_of_right_inv hinv
  have hfull : (traceMatrixNK (Base.sample vector)).rank = 119 := by
    rw [traceMatrixNK_eq_b3]
    have hprod := V2.ZK5.Packed.traceProduct
    have hle : (V2.ZK5.Concrete.traceMatrix (Base.sample vector)).rank ≤ 119 :=
      Matrix.rank_le_height _
    have hge : 119 ≤ (V2.ZK5.Concrete.traceMatrix (Base.sample vector)).rank :=
      (rank_eq_of_right_inv hprod).2.symm.trans_le (Matrix.rank_submatrix_le _ _ _)
    omega
  exact ⟨hinv, hdet, hrk, hfull⟩

/-- **Certified NKSPLIT `Helper` minor (`254 × 809`, rank `209`)** over `G`. -/
theorem helperCertNK :
    let A := (algebraMap M G).mapMatrix (matrix 209 V2Model.NK.Certs.Helper.lhs)
    let R := (algebraMap M G).mapMatrix (inverseTable 209 V2Model.NK.Certs.Helper.rhs)
    A * R = 1 ∧ A.det ≠ 0 ∧ A.rank = 209 := by
  have hinv : (algebraMap M G).mapMatrix (matrix 209 V2Model.NK.Certs.Helper.lhs) *
      (algebraMap M G).mapMatrix (inverseTable 209 V2Model.NK.Certs.Helper.rhs) = 1 := by
    rw [← map_mul, V2Model.NK.Certs.Helper.identity, map_one]
  exact ⟨hinv, rank_eq_of_right_inv hinv⟩

/-- **Certified NKSPLIT `D` minor (`416 × 744`, rank `319`)** over `F`. -/
theorem directCertNK :
    let A := (algebraMap M F).mapMatrix (matrix 319 V2Model.NK.Certs.D.lhs)
    let R := (algebraMap M F).mapMatrix (inverseTable 319 V2Model.NK.Certs.D.rhs)
    A * R = 1 ∧ A.det ≠ 0 ∧ A.rank = 319 := by
  have hinv : (algebraMap M F).mapMatrix (matrix 319 V2Model.NK.Certs.D.lhs) *
      (algebraMap M F).mapMatrix (inverseTable 319 V2Model.NK.Certs.D.rhs) = 1 := by
    rw [← map_mul, V2Model.NK.Certs.D.identity, map_one]
  exact ⟨hinv, rank_eq_of_right_inv hinv⟩

/-- Combined NKSPLIT masking-rank and layout certificate summary. -/
theorem fourMinorsCertifiedNK :
    ((List.range 1024).filter inactiveBoolNK).length = 809 ∧
    ((List.range 1024).filter fun j => !inactiveBoolNK j).length = 215 ∧
    ((List.range 1024).filter common).length = 220 ∧
    ((List.range 1024).filter fun j => !selected j).length = 744 ∧
    ((algebraMap M F).mapMatrix (matrix 91 V2Model.NK.Certs.Mask.lhs)).rank = 91 ∧
    (matrix 119 V2Model.NK.Certs.Trace.lhs).rank = 119 ∧
    ((algebraMap M G).mapMatrix (matrix 209 V2Model.NK.Certs.Helper.lhs)).rank = 209 ∧
    ((algebraMap M F).mapMatrix (matrix 319 V2Model.NK.Certs.D.lhs)).rank = 319 :=
  ⟨inactiveCountNK, activeCountNK, commonCountNK, spareCountNK,
   maskCertNK.2.2, traceCertNK.2.2.1, helperCertNK.2.2, directCertNK.2.2⟩

#print axioms inactiveBoolNK_matches_base
#print axioms inactiveCountNK
#print axioms activeCountNK
#print axioms balanceRowNK
#print axioms selected_inactiveNK
#print axioms traceMatrixNK_eq_b3
#print axioms spare_zero_nk
#print axioms active_zero_nk
#print axioms constant_unit_nk
#print axioms joint_strict_nk
#print axioms joint_pass_nk
#print axioms maskCertNK
#print axioms traceCertNK
#print axioms helperCertNK
#print axioms directCertNK
#print axioms fourMinorsCertifiedNK
end V2Model.NK.Rank
