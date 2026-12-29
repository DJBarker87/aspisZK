import nkwallet.join.Helper3NK
import nkwallet.mask.B12P14AttemptedNK
import B12P14Instance

/-!
# Split-Key Real Masked Arithmetic Instance, NK Decoder, and Leaf/Body Correspondence (`RealArithInstanceNK`)

Ports `B12P12{Semantic,FinalRounds,FoldOpen,Batch,Combined,JointOpen,Decoder}` and
`B12P14{RealArith,Instance}` onto the `V2-PIN-8` / `NKSPLIT` split-key layout:
- `W_NK`, `dualWeight_NK`, `L_NK`, `unrestrictedNK`, `jointMatrixNK`, `blocksNK`, `BalancedNK`,
- `809` inactive rows (`inactiveBoolNK`), `215` active rows, `430` active helper columns,
- `139` copy links (`NKCopy.terminalAtNK`), `freeMapNK`, `normalNK`.

Defines:
1. `endValueNK`, `relationWeightNK`, `wideNK`, `restoreNK`, `decodeNK`, `renderPaymentNK`:
   exact 139-link split-key wire decoder and renderer.
2. `realArithNK`: exact NK `Online.Arithmetic` built from `freeMapNK`, `jointVecNK`, `correctedNK`,
   `balCoinsNK`, `realFixedNK`, `messageNK`, `terminalAtNK`, `varyNK`, `unrestrictedNK`, `wideNK`.
3. `realArithNK_isRealMaskedNK`, `realArithNK_firstLeaf`, `realArithNK_secondLeaf`,
   `realArithNK_foldedLeaf`, and `realArithNK_body`, matching `decodeNK` on every leaf and body row.
-/

noncomputable section
namespace V2.NKWallet.Join.RealArithInstanceNK

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO
open V2.ZK5 V2.ZK5.Concrete V2.ZK5.Concrete.Fibre V2.ZK5.Concrete.Dependence V2.ZK5.Honest
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.RankUpper
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "ι" => algebraMap M F
local notation "φ" => algebraMap F G

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Exact `V2.ZK5.Concrete.Points` matching `Wire.points e z`. -/
def pointsNK (e : Fin orderF ≃ F) (z : PoolNK) : V2.ZK5.Concrete.Points :=
  pts5of3 (Wire.points e z)

theorem full5_eq_full3 (p : V2.ZK5.Concrete.Points) (t : IOP.Witness M) :
    V2.ZK5.Concrete.full p t = V2.ZK3.Concrete.full (pts3of5 p) t := by
  funext c k
  unfold V2.ZK5.Concrete.full V2.ZK3.Concrete.full V2.ZK5.Concrete.observe V2.ZK3.Concrete.observe
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem W_NK_eq_W3_of_ne_zero (p : V2.ZK5.Concrete.Points) {r : ℕ} (hr : r ≠ 0) (j : ℕ) :
    W_NK p r j = V2.ZK3.Concrete.W (pts3of5 p) r j := by
  unfold W_NK V2.ZK3.Concrete.W
  simp [hr]; rfl

theorem L_NK_eq_L3_of_lt148 (p : V2.ZK5.Concrete.Points) {r : ℕ} (hr : r < 148) (j : ℕ) :
    L_NK p r j = V2.ZK3.Concrete.L (pts3of5 p) r j := by
  unfold L_NK V2.ZK3.Concrete.L
  by_cases h64 : r < 64
  · simp [h64]; rfl
  · simp [h64, hr]; rfl

theorem collapse5_eq_collapse3 (p : V2.ZK5.Concrete.Points) (v : V F 600) :
    V2.ZK5.Concrete.collapse p v = V2.ZK3.Concrete.collapse (pts3of5 p) v := rfl

/-! ## 1. 139-link NK semantic terminal value, dual weights, folding restore, and renderer -/

def endValueNK (a : Input) (e : Fin orderF ≃ F) (x : Prefix)
    (p : V2.ZK5.Concrete.Points) (b : V2.ZK5.Base M) (y : V F 600) : F :=
  let r := fun k => Wire.scalar e x (2 + 3 * k)
  terminalAtNK a.statement ((r 0, r 1), r 2, r 3) (r 4) (fun i => r (5 + i.val))
    (r 15) (r 16) p.x (fun i => Wire.answerAt b y i.val)

def relationWeightNK (p : V2.ZK5.Concrete.Points) (k : ℕ) : G :=
  (∑ s ∈ Finset.range 16, dualWeight_NK p (16 * k + s) *
    p.alpha ^ ((4 - s % 4) % 4) * p.beta ^ ((4 - s / 4) % 4)) / 16

def claimsNK (p : V2.ZK5.Concrete.Points) (z : PoolNK) (e : Fin orderF ≃ F) (x : Prefix)
    (v : V2.ZK5.Concrete.Dependence.Y) (k : ℕ) : G :=
  Wire.dot64 (Wire.foldedMessage v) (if k = 0 then relationWeightNK p else Wire.queryWeight z e x)

def dualVectorNK (p : V2.ZK5.Concrete.Points) (z : PoolNK) (e : Fin orderF ≃ F) (x : Prefix)
    (j : ℕ) : G :=
  relationWeightNK p j + φ (Wire.scalar e x 225) * Wire.queryWeight z e x j

def certificateAtNK (p : V2.ZK5.Concrete.Points) (z : PoolNK) (e : Fin orderF ≃ F) (x : Prefix)
    (v : V2.ZK5.Concrete.Dependence.Y) (n k : ℕ) : G :=
  let f := Wire.reducePairs e x (Wire.foldedMessage v) n
  let g := Wire.reducePairs e x (dualVectorNK p z e x) n
  ∑ j ∈ Finset.range (32 / 2 ^ n),
    if k = 0 then f (2 * j) * g (2 * j)
    else (f (2 * j + 1) - f (2 * j)) * (g (2 * j + 1) - g (2 * j))

def wideNK (p : V2.ZK5.Concrete.Points) (z : PoolNK) (e : Fin orderF ≃ F) (x : Prefix)
    (v : V2.ZK5.Concrete.Dependence.Y) (r k : ℕ) : G :=
  if r = 32 then V2.ZK5.Concrete.Dependence.read (C (Wire.degree k)) v
  else if r = 33 then V2.ZK5.Concrete.Dependence.read (E (Wire.degree k)) v
  else if r = 34 then Wire.foldedMessage v k
  else if r = 49 then claimsNK p z e x v k
  else certificateAtNK p z e x v (r - 50) k

def restoreNK (p : V2.ZK5.Concrete.Points) (w : V G 92) (y : V F 600) :
    V2.ZK5.Concrete.Dependence.Y :=
  V2.ZK5.Concrete.collapse p y + (unrestrictedNK p).mulVecLin (sectionWNK p w)

def decodeNK (e : Fin orderF ≃ F) (x : Prefix) : Wire.Reconstruct :=
  Wire.recover e fun a z b y =>
    let p3 := Wire.points e z
    let p := pts5of3 p3
    let v := restoreNK p (Wire.combine (Wire.mixers e x) b) y.1
    let last := endValueNK a e x p b y.1
    let narrow := fun r k =>
      if r = 16 then Wire.backward p3 y.2 last 10
      else if r < 27 then Wire.sentAt p3 y.2 last (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 k)
      else Wire.answerAt b y.1 ((if r = 30 then 4 else 0) + k / 30) (Fin.ofNat 30 k)
    ⟨fun u k => match chooseSet z.1.2 with
        | none => 0
        | some q => Wire.limb k (Wire.atSibling q u v (Fin.ofNat 4 (k / 10))),
      fun r k => if r ≤ 30 then Base.proj (Fin.ofNat 5 k) (narrow r (k / 5))
        else Wire.limb k (wideNK p z e x v r (k / 10))⟩

def renderPaymentNK (e : Fin orderF ≃ F) (a : Input) : Renderer := fun u rs z b y =>
  let raw := replies (nodes (V2.ZK3.Campaign.Seeded.Online.Wire.tape u z)) (Fin.ofNat 8 rs.length)
  Wire.assemble e (decodeNK e raw) a u rs z b y

theorem hasSizeNK (e : Fin orderF ≃ F) (a : Input) (u rs z b y) :
    Wire.Fits (Wire.serialise (renderPaymentNK e a u rs z b y)) :=
  Wire.assembled e a _ u rs z b y

/-! ## 2. NK batch, joint-opening, and folding identities -/

def weightedNK (p : V2.ZK5.Concrete.Points) (t : IOP.Witness M) (c : Fin 27) (i : Fin 92) : F :=
  ∑ j : Fin 1024, W_NK p i.val j.val * ι (Wire.coeffs t c j)

theorem W_NK_eq_W_of_ne_zero (p : V2.ZK5.Concrete.Points) {r : ℕ} (hr : r ≠ 0) (j : ℕ) :
    W_NK p r j = W p r j := by
  unfold W_NK W
  simp [hr]

theorem L_NK_eq_L_of_lt148 (p : V2.ZK5.Concrete.Points) {r : ℕ} (hr : r < 148) (j : ℕ) :
    L_NK p r j = L p r j := by
  unfold L_NK L
  by_cases h64 : r < 64
  · simp [h64]
  · simp [h64, hr]

theorem weightRecoveredNK (p : V2.ZK5.Concrete.Points) (t : IOP.Witness M) (c : Fin 27) (i : Fin 92)
    (balanced : weightedNK p t c 0 = 0) :
    Wire.baseWeight (V2.ZK5.Concrete.full p t) c i = weightedNK p t c i := by
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    rw [balanced]; rfl
  · have hwnk : weightedNK p t c i = Wire.weighted (pts3of5 p) t c i := by
      unfold weightedNK Wire.weighted
      exact Finset.sum_congr rfl fun j _ => by rw [W_NK_eq_W3_of_ne_zero p hi]
    rw [hwnk]
    unfold Wire.baseWeight
    rw [ite_eq_right hi]
    split
    next h8 =>
      rw [full5_eq_full3]
      simp only [Wire.byComponent (pts3of5 p) t c i hi h8, Base.component]
      exact Base.unpack _
    next h8 =>
      rw [full5_eq_full3, Wire.baseSum, map_sum, Wire.weighted]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [V2.ZK3.Concrete.baseEntry, ite_eq_right (by omega : ¬ 35 + (i.val - 8) < 35),
          show 35 + (i.val - 8) - 35 = i.val - 8 by omega, map_mul, V2.ZK3.Concrete.W,
          ite_eq_right hi, ite_eq_right h8]

theorem referenceNK (p : V2.ZK5.Concrete.Points) (t : IOP.Witness M) (g : Fin 27 → G)
    (h : ∀ d, weightedNK p t d 0 = 0) :
    Wire.combine g (V2.ZK5.Concrete.full p t) = outputWNK p (Wire.batchBase g t) := by
  funext i
  simp only [Wire.combine, weightRecoveredNK p t _ i (h _), weightedNK, map_sum, map_mul,
    outputWNK, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, unrestrictedNK,
    ite_eq_left i.isLt, Wire.batchBase, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem maskBalancedNK (t : IOP.Witness M) (ht : normalNK t) (x : V M 8246)
    (p : V2.ZK5.Concrete.Points) (c : Fin 27) :
    weightedNK p (V2.NKWallet.Mask.RealArithNK.freeMapNK x + t) c 0 = 0 := by
  have h : normalNK (V2.NKWallet.Mask.RealArithNK.freeMapNK x + t) := by
    unfold normalNK at *
    rw [map_add, balancedFreeNK, ht, zero_add]
  have eq := congrArg ι (congrFun h c)
  rw [V2.ZK5.Concrete.observe, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply,
    map_sum, map_zero] at eq
  rw [weightedNK]
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro j _
  simp only [W_NK, Fin.val_zero, ite_true, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul, map_mul, apply_ite ι, map_one, map_zero, Wire.coeffs]

theorem subNK (p : V2.ZK5.Concrete.Points) (i : Fin 21) (s : Fin 4) (b d : Fin 3) (j : Fin 1024) :
    jointMatrixNK p (Wire.jointPos b i s) (atColNK d j) =
      if b = d then ι (V2.ZK5.Concrete.baseEntry p (Wire.position i s) j) else 0 := by
  have a : (Wire.jointPos b i s).val < 276 := by unfold Wire.jointPos; simp only; omega
  have r : (Wire.jointPos b i s).val % 92 = 8 + 4 * i.val + s.val := by
    unfold Wire.jointPos; simp only; omega
  have t : (Wire.jointPos b i s).val / 92 = b.val := by unfold Wire.jointPos; simp only; omega
  simp only [jointMatrixNK, ite_eq_left a, t, r, atColNK,
    show (1024 * d.val + j.val) / 1024 = d.val by omega,
    show (1024 * d.val + j.val) % 1024 = j.val by omega, Fin.val_inj, W_NK,
    V2.ZK5.Concrete.baseEntry, Wire.position,
    ite_eq_right (by omega : 8 + 4 * i.val + s.val ≠ 0),
    ite_eq_right (by omega : ¬ 8 + 4 * i.val + s.val < 8),
    ite_eq_right (by omega : ¬ 35 + 4 * i.val + s.val < 35),
    show 8 + 4 * i.val + s.val - 8 = 4 * i.val + s.val by omega,
    show 35 + 4 * i.val + s.val - 35 = 4 * i.val + s.val by omega]

theorem lowNK (p : V2.ZK5.Concrete.Points) (i : Fin 21) (s : Fin 4) (b : Fin 3) (k : Fin 5)
    (v : V F 3072) :
    Base.proj k ((jointMatrixNK p).mulVecLin v (Wire.jointPos b i s)) =
      V2.ZK5.Concrete.full p (Wire.face v b k) 0 (Wire.position i s) := by
  have eq (d : Fin 3) (j : Fin 1024) : finProdFinEquiv (d, j) = atColNK d j := by
    apply Fin.ext; simp [atColNK, finProdFinEquiv]; omega
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 1024)), Fintype.sum_prod_type,
    Finset.sum_eq_single b]
  · simp only [eq, subNK, ite_true, ← Algebra.smul_def, map_sum, map_smul,
      V2.ZK5.Concrete.full, V2.ZK5.Concrete.observe, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.sum_apply, LinearMap.smul_apply, Wire.face,
      Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  · intro d _ ne
    simp only [eq, subNK, ite_eq_right (Ne.symm ne), zero_mul, Finset.sum_const_zero]
  · simp

theorem scatteredNK (p : V2.ZK5.Concrete.Points) {n : ℕ} (f : Fin n → Fin 3072) (v : V F n) :
    (jointMatrixNK p).mulVecLin (scatterNK f v) = (restrictColsNK p f).mulVecLin v := by
  funext i
  simp only [scatterNK, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul]
  change _ = ∑ j, jointMatrixNK p i (f j) * v j
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem compressedNK (p : V2.ZK5.Concrete.Points) (v : V F 3072) :
    V2.ZK5.Concrete.collapse p ((jointMatrixNK p).mulVecLin v) =
      (unrestrictedNK p).mulVecLin (Wire.batchRest (pts3of5 p) v) := by
  have dec : (jointMatrixNK p).mulVecLin v = ∑ k, v k • (jointMatrixNK p).col k := by
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply, mul_comm]
  rw [dec, Wire.batchRest, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, collapsedNK p k]
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, Matrix.col_apply, Pi.single_apply, Algebra.smul_def,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : withinCol k = V2.ZK3.Concrete.withinCol k := rfl
  have h2 : p.g (groupOf k) = (pts3of5 p).g (V2.ZK3.Concrete.groupOf k) := rfl
  rw [h1, h2]
  ring

theorem columnsNK (p : V2.ZK5.Concrete.Points) (u : BalancedNK p) (a : V F 430) :
    openingsNK p u + (blocksNK p).active a = (jointMatrixNK p).mulVecLin (togetherNK p u a) := by
  rw [togetherNK, map_add, map_add, scatteredNK, scatteredNK, scatteredNK]
  simp only [openingsNK, BlocksNK.random, blocksNK]
  rfl

theorem agreementNK (p : V2.ZK5.Concrete.Points) (u : BalancedNK p) (a : V F 430) (q : V G 1024)
    (i : Fin 21) (s : Fin 4) (b : Fin 3) (k : Fin 5) :
    Base.proj k ((openingsNK p u + displacementNK p q a) (Wire.jointPos b i s)) =
      V2.ZK5.Concrete.full p (Wire.face (togetherNK p u a) b k) 0 (Wire.position i s) := by
  rw [← lowNK, togetherNK, map_add, map_add, scatteredNK, scatteredNK, scatteredNK]
  have lt : (Wire.jointPos b i s).val < 276 := by unfold Wire.jointPos; simp only; omega
  simp only [openingsNK, BlocksNK.random, blocksNK, LinearMap.comp_apply, LinearMap.coprod_apply,
    Submodule.coe_subtype, displacementNK, Pi.add_apply, baseDeltaNK, dite_eq_left lt, zero_add]

theorem addBackNK (p : V2.ZK5.Concrete.Points) (v : V F 600) (b q : V G 1024)
    (h : V2.ZK5.Concrete.collapse p v = (unrestrictedNK p).mulVecLin b) :
    restoreNK p (outputWNK p q) (v + baseDeltaNK p q) = (unrestrictedNK p).mulVecLin (b + q) := by
  have r : V2.ZK5.Concrete.collapse p (baseDeltaNK p q) = (unrestrictedNK p).mulVecLin (residualNK p q) :=
    congrArg Prod.fst (deltaValueNK p q)
  rw [restoreNK, map_add, h, r, residualNK, map_sub, map_add]
  abel

theorem batchedNK (p : V2.ZK5.Concrete.Points) (u : BalancedNK p) (a : V F 430)
    (t : IOP.Witness M) (g : Fin 27 → G) (h : ∀ c, weightedNK p t c 0 = 0) :
    restoreNK p (Wire.combine g (V2.ZK5.Concrete.full p t))
        (openingsNK p u + displacementNK p (Wire.batchBase g t) a) =
      (unrestrictedNK p).mulVecLin (Wire.batchRest (pts3of5 p) (togetherNK p u a) + Wire.batchBase g t) := by
  rw [referenceNK p t g h, displacementNK, add_comm (baseDeltaNK _ _), ← add_assoc, columnsNK]
  exact addBackNK p _ _ _ (compressedNK p _)

theorem opensFoldNK (q : V2.Sound.Sample) (p : V2.ZK5.Concrete.Points)
    (h : ∀ i, p.node i = V2.ZK3.Honest.Trial.Domain.node (IOP.order q i).val)
    (j : Line₁) (hj : j ∈ q.val) (z : V G 1024) (s : Fin 4) (f : G →ₗ[M] M) :
    f (Wire.atSibling q (Wire.asLeaf j) ((unrestrictedNK p).mulVecLin z) s) =
      foldedAt (Wire.asLeaf j) (fun k => f (Wire.reduced (pts3of5 p) z k)) s := by
  have heq : Wire.atSibling q (Wire.asLeaf j) ((unrestrictedNK p).mulVecLin z) s =
      Wire.atSibling q (Wire.asLeaf j) ((V2.ZK3.Concrete.unrestricted (pts3of5 p)).mulVecLin z) s := by
    unfold Wire.atSibling Wire.evalFold
    refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
    unfold V2.ZK3.Concrete.Dependence.read V2.ZK3.Concrete.Dependence.chan
    simp only [LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * z k) ?_
    have hlt254 : 156 + 4 * (Wire.foldedSite q (Wire.asLeaf j)).val + t.val < 254 := by
      have h1 := (Wire.foldedSite q (Wire.asLeaf j)).isLt
      have h2 := t.isLt
      omega
    have hmod : (156 + 4 * (Wire.foldedSite q (Wire.asLeaf j)).val + t.val) % 254 =
        156 + 4 * (Wire.foldedSite q (Wire.asLeaf j)).val + t.val := Nat.mod_eq_of_lt hlt254
    have hge : ¬ (156 + 4 * (Wire.foldedSite q (Wire.asLeaf j)).val + t.val < 92) := by omega
    have hlt : 156 + 4 * (Wire.foldedSite q (Wire.asLeaf j)).val + t.val - 92 < 148 := by omega
    unfold unrestrictedNK V2.ZK3.Concrete.unrestricted
    simp only [hmod, hge, ↓reduceIte]
    exact L_NK_eq_L3_of_lt148 p hlt k.val
  rw [heq]
  exact Wire.opensFold q (pts3of5 p) h j hj z s f

theorem faceBlock2IndepNK (e : Fin orderF ≃ F) (d : Observer.Expansion) (act : V F 430) (k : Fin 5) :
    Wire.face (jointVecNK e d act) 2 k = Wire.face (jointVecNK e d 0) 2 k := by
  funext c r
  simp only [Wire.face, jointVecNK, Pi.add_apply, scatterNK, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have zero : (∑ j : Fin 430, act j * (if Wire.atCol 2 (Payment.number r) = activeColNK j then (1 : F) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have ne : Wire.atCol 2 (Payment.number r) ≠ activeColNK j := by
      intro eq
      have hv := congrArg Fin.val eq
      have lt := activeColNK_lt j
      simp only [Wire.atCol] at hv
      omega
    rw [if_neg ne, mul_zero]
  rw [zero, add_zero]

/-! ## 3. `realArithNK` and exact leaf/body correspondence with `decodeNK` -/

attribute [local irreducible] V2.ZK5.Concrete.column blocksNK correctedNK V2.ZK5.Concrete.full
  V2.NKWallet.Mask.RealArithNK.freeMapNK

def realArithNK (e : Fin orderF ≃ F) (a : Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) : Arithmetic where
  first d c :=
    if h : c.val < 27 then Wire.coeffs (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) ⟨c.val, h⟩
    else Wire.coeffs (Wire.face (jointVecNK e d 0) 2 ⟨c.val - 27, by omega⟩) 0
  second d raw c :=
    Wire.coeffs (Wire.face (jointVecNK e d (actOf (X d) (copyCh e raw))) ⟨c.val / 5, by omega⟩ ⟨c.val % 5, by omega⟩) 0
  folded d raw c :=
    let z := challenges raw
    let p3 := Wire.points e z
    let v := jointVecNK e d (actOf (X d) (copyCh e raw))
    fun k => Wire.limb c.val (Wire.reduced p3 (Wire.batchRest p3 v + Wire.batchBase (Wire.mixers e raw) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) k)
  body d raw r k :=
    let z := challenges raw
    let p3 := Wire.points e z
    let p := pts5of3 p3
    let act := actOf (X d) (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let v := jointVecNK e d act
    let b := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)
    let y1 := (jointMatrixNK p).mulVecLin v
    let fix := realFixedNK e t (X d) raw act
    let y2 := messageNK p a.statement fix (V2.ZK3.Honest.value e 21 z.2) u
    let last := terminalAtNK a.statement fix.z fix.theta fix.y fix.mu (V2.ZK3.Honest.value e 21 z.2) p.x
      (varyNK p fix u p.x)
    let vRest := (unrestrictedNK p).mulVecLin (Wire.batchRest p3 v + Wire.batchBase (Wire.mixers e raw) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    if r ≤ 30 then
      let narrow :=
        if r = 16 then Wire.backward p3 y2 last 10
        else if r < 27 then Wire.sentAt p3 y2 last (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 (k / 5))
        else Wire.answerAt b y1 ((if r = 30 then 4 else 0) + (k / 5) / 30) (Fin.ofNat 30 (k / 5))
      Base.proj (Fin.ofNat 5 k) narrow
    else Wire.limb k (wideNK p z e raw vRest r (k / 10))

theorem realArithNK_isRealMaskedNK (e : Fin orderF ≃ F) (a : Input) (D : Geometry M F G)
    (t : IOP.Witness M) (actOf : ActiveFnNK) (hv : ValidPaymentNK a.statement D t actOf) :
    IsRealMaskedNK e a D t actOf (realArithNK e a t actOf) where
  validPay := hv
  baseCols := fun d c => by simp only [realArithNK, dif_pos c.isLt]

section CorrespondenceNK
variable (e : Fin orderF ≃ F) (a : Input) (t : IOP.Witness M) (ht : normalNK t)
  (actOf : ActiveFnNK) (d : Observer.Expansion) (raw : Prefix)

theorem obsJointLowNK (p : V2.ZK5.Concrete.Points) (u : BalancedNK p) (act : V F 430)
    (q : V G 1024) (i : Fin 600) (hi : i.val < 276) :
    (openingsNK p u + displacementNK p q act) i =
      (jointMatrixNK p).mulVecLin (togetherNK p u act) i := by
  rw [displacementNK, add_comm (baseDeltaNK p q), ← add_assoc, columnsNK, Pi.add_apply,
    baseDeltaNK, dif_pos hi, add_zero]

theorem obsAnswerEqNK (p : V2.ZK5.Concrete.Points) (u : BalancedNK p) (act : V F 430)
    (q : V G 1024) (b : V2.ZK5.Base M) (r : ℕ) (hr : r < 91) (c : IOP.Col) :
    Wire.answerAt b (openingsNK p u + displacementNK p q act) r c =
      Wire.answerAt b ((jointMatrixNK p).mulVecLin (togetherNK p u act)) r c := by
  unfold Wire.answerAt
  by_cases hc : c.val < 27
  · rw [dif_pos hc, dif_pos hc]
  · rw [dif_neg hc, dif_neg hc]
    have lt276 : (Fin.ofNat 600 (92 * (c.val - 27) + r + 1)).val < 276 := by
      have c30 : c.val < 30 := c.isLt
      have h : 92 * (c.val - 27) + r + 1 < 276 := by omega
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (h.trans (by decide : 276 < 600))]
      exact h
    exact obsJointLowNK p u act q _ lt276

theorem obsLinkNK (z : PoolNK) (i : Fin 21) (s : Fin 4) (b : Fin 3) (k : Fin 5) :
    let p := pointsNK e z
    let act := actOf (X d) (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let fix := realFixedNK e t (X d) raw act
    let y1 := openingsNK p u + displacementNK p fix.batch fix.active
    Base.proj k (y1 (Wire.jointPos b i s)) =
      V2.ZK5.Concrete.full p (Wire.face (jointVecNK e d act) b k) 0 (Wire.position i s) := by
  intro p act u fix y1
  have hact : fix.active = act := rfl
  rw [← jointVecNK_eq e p d act]
  change Base.proj k ((openingsNK p u + displacementNK p fix.batch fix.active) (Wire.jointPos b i s)) = _
  rw [hact]
  exact agreementNK p u act fix.batch i s b k

include ht in
theorem obsRestoredNK (z : PoolNK) :
    let p := pointsNK e z
    let act := actOf (X d) (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let fix := realFixedNK e t (X d) raw act
    let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p t
    let y1 := openingsNK p u + displacementNK p fix.batch fix.active
    restoreNK p (Wire.combine (Wire.mixers e raw) bObs) y1 =
      (unrestrictedNK p).mulVecLin (Wire.batchRest (pts3of5 p) (jointVecNK e d act) +
        Wire.batchBase (Wire.mixers e raw) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) := by
  intro p act u fix bObs y1
  have hb : bObs = V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) :=
    (map_add _ _ _).symm
  have hbatch : fix.batch = Wire.batchBase (Wire.mixers e raw) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) := rfl
  have hact : fix.active = act := rfl
  rw [hb, ← jointVecNK_eq e p d act]
  change restoreNK p (Wire.combine (Wire.mixers e raw) (V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)))
    (openingsNK p u + displacementNK p (Wire.batchBase (Wire.mixers e raw) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) act) = _
  exact batchedNK p u act (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) (Wire.mixers e raw)
    (maskBalancedNK t ht (X d) p)

private theorem weightsPts5Eq (p : V2.ZK5.Concrete.Points) (i : Fin 4) (j : ℕ) :
    V2.ZK5.Concrete.weights p i.val j = V2.ZK5.Concrete.weights (pts5 p.x) i.val j := by
  fin_cases i <;> unfold V2.ZK5.Concrete.weights V2.ZK5.Concrete.shifted pts5 <;> simp

private theorem weightsPts5Eq0 (p : V2.ZK5.Concrete.Points) (j : ℕ) :
    V2.ZK5.Concrete.weights p 0 j = V2.ZK5.Concrete.weights (pts5 p.x) 0 j :=
  weightsPts5Eq p 0 j

private theorem openedBaseEqNK (t : IOP.Witness M) (ht : normalNK t) (x : V M 8246)
    (act : V F 430) (p : V2.ZK5.Concrete.Points) (y1 : V F 600) (i : Fin 4) (c0 : Fin 27) :
    Wire.answerAt (V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK x + t)) y1 i.val (IOP.baseCol c0) =
      Payment.openedAt (realTraceNK t x act) p.x i (IOP.baseCol c0) := by
  have hi : i.val + 1 ≠ 0 := by omega
  have h8 : i.val + 1 < 8 := by omega
  have hbal := maskBalancedNK t ht x p c0
  have hrec := weightRecoveredNK p (V2.NKWallet.Mask.RealArithNK.freeMapNK x + t) c0 ⟨i.val + 1, by omega⟩ hbal
  rw [Wire.answerAt, dite_eq_left (show (IOP.baseCol c0).val < 27 from c0.isLt)]
  have hfn : Fin.ofNat 92 (i.val + 1) = ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hcol_eq : (⟨(IOP.baseCol c0).val, c0.isLt⟩ : Fin 27) = c0 := rfl
  rw [hfn, hcol_eq, hrec, weightedNK, Payment.openedAt, ← Equiv.sum_comp Payment.number.symm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Equiv.apply_symm_apply]
  have hrt : realTraceNK t x act (IOP.baseCol c0) (Payment.number.symm j) =
      ι ((V2.NKWallet.Mask.RealArithNK.freeMapNK x + t) c0 (Payment.number.symm j)) := by
    unfold realTraceNK
    rw [dite_eq_left (show (IOP.baseCol c0).val < 27 from c0.isLt)]
    rfl
  rw [hrt, W_NK, ite_eq_right hi, ite_eq_left h8, Nat.add_sub_cancel, Wire.coeffs, mul_comm]
  exact congrArg (_ * ·) (weightsPts5Eq p i j.val)

private theorem helperRowEqNK (p : V2.ZK5.Concrete.Points) (u : BalancedNK p) (act : V F 430)
    (b : Fin 2) :
    (jointMatrixNK p).mulVecLin (togetherNK p u act) ⟨92 * b.val + 1, by omega⟩ =
      Payment.openedAt (realTraceNK 0 0 act) p.x 0 ⟨27 + b.val, by omega⟩ +
      paddingNK p p.x b u := by
  rw [togetherNK, map_add, map_add, scatteredNK, scatteredNK, scatteredNK]
  simp only [Pi.add_apply]
  have maskZ : ((restrictColsNK p maskCol).mulVecLin u.val.2) ⟨92 * b.val + 1, by omega⟩ = 0 := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero; intro k _
    change jointMatrixNK p ⟨92 * b.val + 1, by omega⟩ (maskCol k) * u.val.2 k = 0
    have hmc : 2048 ≤ (maskCol k).val := maskColGe k
    simp only [jointMatrixNK, if_pos (show 92 * b.val + 1 < 276 by omega),
      show (92 * b.val + 1) / 92 = b.val by omega,
      show (maskCol k).val / 1024 = 2 by omega, show b.val ≠ 2 by omega, if_false, zero_mul]
  rw [maskZ, add_zero, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Payment.openedAt,
      ← Equiv.sum_comp Payment.number.symm]
    have step1 : ∑ k : Fin 430, restrictColsNK p activeColNK ⟨92 * b.val + 1, by omega⟩ k * act k =
        ∑ j : Fin 1024, scatterNK activeColNK act (atColNK ⟨b.val, by omega⟩ j) *
          V2.ZK5.Concrete.weights (pts5 p.x) 0 j.val := by
      have eq (k : Fin 430) :
          restrictColsNK p activeColNK ⟨92 * b.val + 1, by omega⟩ k * act k =
            ∑ j : Fin 1024, (if atColNK ⟨b.val, by omega⟩ j = activeColNK k then act k else 0) *
              V2.ZK5.Concrete.weights (pts5 p.x) 0 j.val := by
        by_cases hb : k.val / 215 = b.val
        · let j0 : Fin 1024 := ⟨V2.ZK5.Concrete.column (fun m => !inactiveBoolNK m) (k.val % 215),
            (V2.ZK5.Concrete.column_spec (fun m => !inactiveBoolNK m) (k.val % 215)).1⟩
          have hit : atColNK ⟨b.val, by omega⟩ j0 = activeColNK k := by
            apply Fin.ext; simp only [activeColNK, atColNK, j0, hb]
          rw [Finset.sum_eq_single j0]
          · rw [ite_eq_left hit, ← weightsPts5Eq0 p j0.val]
            change jointMatrixNK p ⟨92 * b.val + 1, by omega⟩ (activeColNK k) * act k = _
            rw [← hit]
            simp only [jointMatrixNK, ite_eq_left (show 92 * b.val + 1 < 276 by omega), atColNK,
              show (92 * b.val + 1) / 92 = b.val by omega, show (92 * b.val + 1) % 92 = 1 by omega,
              show (1024 * b.val + j0.val) / 1024 = b.val by omega,
              show (1024 * b.val + j0.val) % 1024 = j0.val by omega, ite_true, W_NK]
            rw [mul_comm]; rfl
          · intro j _ ne
            have nq : atColNK ⟨b.val, by omega⟩ j ≠ activeColNK k := by
              rw [← hit]; intro h; apply ne; apply Fin.ext
              have hv := congrArg Fin.val h; simp only [atColNK] at hv; omega
            rw [if_neg nq, zero_mul]
          · simp
        · have noneHit (j : Fin 1024) : atColNK ⟨b.val, by omega⟩ j ≠ activeColNK k := by
            intro h; apply hb
            have hv := congrArg Fin.val h
            have hc := (V2.ZK5.Concrete.column_spec (fun m => !inactiveBoolNK m) (k.val % 215)).1
            simp only [activeColNK, atColNK] at hv; omega
          have lhs0 : restrictColsNK p activeColNK ⟨92 * b.val + 1, by omega⟩ k = 0 := by
            have hc := (V2.ZK5.Concrete.column_spec (fun m => !inactiveBoolNK m) (k.val % 215)).1
            change jointMatrixNK p ⟨92 * b.val + 1, by omega⟩ (activeColNK k) = 0
            simp only [jointMatrixNK, if_pos (show 92 * b.val + 1 < 276 by omega), activeColNK,
              show (92 * b.val + 1) / 92 = b.val by omega,
              show (1024 * (k.val / 215) + V2.ZK5.Concrete.column (fun m => !inactiveBoolNK m) (k.val % 215)) / 1024 = k.val / 215 by omega,
              if_neg (Ne.symm hb)]
          rw [lhs0, zero_mul, Finset.sum_eq_zero]
          intro j _; rw [if_neg (noneHit j), zero_mul]
      simp_rw [eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      refine congrArg (· * _) ?_
      unfold scatterNK
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [step1]
    apply Finset.sum_congr rfl
    intro j _
    rw [Equiv.apply_symm_apply]
    obtain ⟨bv, hbv⟩ := b
    interval_cases bv <;> (rw [realTraceNK]; dsimp only)
    · rw [dite_eq_right (by decide : ¬ 27 < 27), ite_eq_left rfl, Equiv.apply_symm_apply]; rfl
    · rw [dite_eq_right (by decide : ¬ 28 < 27), ite_eq_right (by decide : 28 ≠ 27), ite_eq_left rfl, Equiv.apply_symm_apply]; rfl
  · rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, paddingNK]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.fst_apply, Submodule.coe_subtype, smul_eq_mul]
    rw [← Finset.sum_subset (s₁ := Finset.image (fun j : Fin 809 => (⟨809 * b.val + j.val, by omega⟩ : Fin 2362)) Finset.univ)
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (by intro x1 _ x2 _ h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
      apply Finset.sum_congr rfl
      intro j _
      have lt : 809 * b.val + j.val < 1618 := by omega
      have hc := (V2.ZK5.Concrete.column_spec inactiveBoolNK j.val).1
      change jointMatrixNK p ⟨92 * b.val + 1, by omega⟩ (spareColNK ⟨809 * b.val + j.val, by omega⟩) * _ = _
      simp only [jointMatrixNK, ite_eq_left (show 92 * b.val + 1 < 276 by omega), spareColNK, dif_pos lt,
        show (809 * b.val + j.val) % 809 = j.val by omega, show (809 * b.val + j.val) / 809 = b.val by omega,
        show (92 * b.val + 1) / 92 = b.val by omega, show (92 * b.val + 1) % 92 = 1 by omega,
        show (1024 * b.val + V2.ZK5.Concrete.column inactiveBoolNK j.val) / 1024 = b.val by omega,
        show (1024 * b.val + V2.ZK5.Concrete.column inactiveBoolNK j.val) % 1024 = V2.ZK5.Concrete.column inactiveBoolNK j.val by omega,
        ite_true, W_NK]
      rw [weightsPts5Eq0 p]; rfl
    · intro k _ hk
      by_cases lt : k.val < 1618
      · have ne : k.val / 809 ≠ b.val := by
          intro eq; apply hk
          refine Finset.mem_image.mpr ⟨⟨k.val % 809, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
          simp only; omega
        have hc := (V2.ZK5.Concrete.column_spec inactiveBoolNK (k.val % 809)).1
        change jointMatrixNK p ⟨92 * b.val + 1, by omega⟩ (spareColNK k) * u.val.1 k = 0
        simp only [jointMatrixNK, if_pos (show 92 * b.val + 1 < 276 by omega), spareColNK, dif_pos lt,
          show (92 * b.val + 1) / 92 = b.val by omega,
          show (1024 * (k.val / 809) + V2.ZK5.Concrete.column inactiveBoolNK (k.val % 809)) / 1024 = k.val / 809 by omega,
          if_neg (Ne.symm ne), zero_mul]
      · have hs := (spareIndex ⟨k.val - 1618, by omega⟩).isLt
        change jointMatrixNK p ⟨92 * b.val + 1, by omega⟩ (spareColNK k) * u.val.1 k = 0
        simp only [jointMatrixNK, if_pos (show 92 * b.val + 1 < 276 by omega), spareColNK, dif_neg lt,
          show (92 * b.val + 1) / 92 = b.val by omega,
          show (2048 + (spareIndex ⟨k.val - 1618, by omega⟩).val) / 1024 = 2 by omega,
          show b.val ≠ 2 by omega, if_false, zero_mul]

private theorem maskRowEqNK (p : V2.ZK5.Concrete.Points) (u : BalancedNK p) (act : V F 430) :
    (jointMatrixNK p).mulVecLin (togetherNK p u act) 188 = maskEvalNK p p.x u := by
  rw [togetherNK, map_add, map_add, scatteredNK, scatteredNK, scatteredNK]
  simp only [Pi.add_apply]
  have actZ : ((restrictColsNK p activeColNK).mulVecLin act) 188 = 0 := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero; intro k _
    have lt := activeColNK_lt k
    change jointMatrixNK p 188 (activeColNK k) * act k = 0
    simp only [jointMatrixNK, if_pos (by decide : (188 : Fin 600).val < 276),
      show (188 : Fin 600).val / 92 = 2 by decide,
      show (2 : ℕ) ≠ (activeColNK k).val / 1024 by omega, if_false, zero_mul]
  have spareZ : ((restrictColsNK p spareColNK).mulVecLin u.val.1) 188 = 0 := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero; intro k _
    change jointMatrixNK p 188 (spareColNK k) * u.val.1 k = 0
    by_cases lt : k.val < 1618
    · have hc := (V2.ZK5.Concrete.column_spec inactiveBoolNK (k.val % 809)).1
      simp only [jointMatrixNK, if_pos (by decide : (188 : Fin 600).val < 276), spareColNK, dif_pos lt,
        show (188 : Fin 600).val / 92 = 2 by decide,
        show (1024 * (k.val / 809) + V2.ZK5.Concrete.column inactiveBoolNK (k.val % 809)) / 1024 = k.val / 809 by omega,
        show (2 : ℕ) ≠ k.val / 809 by omega, if_false, zero_mul]
    · have hs := (spareIndex ⟨k.val - 1618, by omega⟩).isLt
      simp only [jointMatrixNK, ite_eq_left (by decide : (188 : Fin 600).val < 276), spareColNK, dif_neg lt,
        show (188 : Fin 600).val / 92 = 2 by decide, show (188 : Fin 600).val % 92 = 4 by decide,
        show (2048 + (spareIndex ⟨k.val - 1618, by omega⟩).val) / 1024 = 2 by omega,
        show (2048 + (spareIndex ⟨k.val - 1618, by omega⟩).val) % 1024 = (spareIndex ⟨k.val - 1618, by omega⟩).val by omega,
        ite_true]
      rw [W_NK_eq_W_of_ne_zero p (by decide), zeroWeight, zero_mul]
  rw [actZ, spareZ, zero_add, add_zero, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  have h188 : ∀ k : Fin 280, restrictColsNK p maskCol 188 k = restrictCols p maskCol 188 k := by
    intro k
    change jointMatrixNK p 188 (maskCol k) = jointMatrix p 188 (maskCol k)
    have hm : 2048 ≤ (maskCol k).val := by
      unfold maskCol; split_ifs <;> dsimp only <;> omega
    have hlt := (maskCol k).isLt
    simp only [jointMatrixNK, jointMatrix, ite_eq_left (by decide : (188 : Fin 600).val < 276),
      show (188 : Fin 600).val / 92 = 2 by decide, show (188 : Fin 600).val % 92 = 4 by decide,
      show (maskCol k).val / 1024 = 2 by omega, ite_true]
    exact W_NK_eq_W_of_ne_zero p (by decide) _
  simp_rw [h188]
  have hmask : ∑ k : Fin 280, restrictCols p maskCol 188 k * u.val.2 k =
      Payment.maskFunction u.val.2 p.x := by
    have hsplit : ∑ k : Fin 280, restrictCols p maskCol 188 k * u.val.2 k =
        (∑ i : Fin 10, u.val.2 ⟨270 + i.val, by omega⟩) +
          ∑ j : Fin 270, u.val.2 ⟨j.val, by omega⟩ * (p.x (Payment.roundAt j)) ^ (j.val % 27 + 1) := by
      have term (k : Fin 280) : restrictCols p maskCol 188 k =
          if h : k.val < 270 then (p.x ⟨k.val / 27, by omega⟩) ^ (k.val % 27 + 1) else 1 := by
        by_cases h : k.val < 270
        · let i : Fin 10 := ⟨k.val / 27, by omega⟩
          let j : Fin 28 := ⟨k.val % 27 + 1, by omega⟩
          have hm := (V2.ZK5.Concrete.position i j).2
          have mc : (maskCol k).val = 2048 + maskIndex i j := by simp only [maskCol, if_pos h]; rfl
          change jointMatrix p 188 (maskCol k) = _
          rw [dif_pos h]
          simp only [jointMatrix, if_pos (by decide : (188 : Fin 600).val < 276), mc,
            show (188 : Fin 600).val / 92 = 2 by decide, show (188 : Fin 600).val % 92 = 4 by decide,
            show (2048 + maskIndex i j) / 1024 = 2 by omega,
            show (2048 + maskIndex i j) % 1024 = maskIndex i j by omega, if_true, onMask]
          rfl
        · let i : Fin 10 := ⟨k.val - 270, by omega⟩
          let j : Fin 28 := ⟨0, by decide⟩
          have hm := (V2.ZK5.Concrete.position i j).2
          have mc : (maskCol k).val = 2048 + maskIndex i j := by simp only [maskCol, if_neg h]; rfl
          change jointMatrix p 188 (maskCol k) = _
          rw [dif_neg h]
          simp only [jointMatrix, if_pos (by decide : (188 : Fin 600).val < 276), mc,
            show (188 : Fin 600).val / 92 = 2 by decide, show (188 : Fin 600).val % 92 = 4 by decide,
            show (2048 + maskIndex i j) / 1024 = 2 by omega,
            show (2048 + maskIndex i j) % 1024 = maskIndex i j by omega, if_true]
          exact (onMask p i j).trans (pow_zero _)
      simp_rw [term]
      rw [Fin.sum_univ_add (a := 270) (b := 10), add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro i _
        rw [Fin.natAdd, dif_neg (show ¬ (⟨270 + i.val, by omega⟩ : Fin 280).val < 270 by dsimp; omega), one_mul]
      · apply Finset.sum_congr rfl; intro j _
        rw [Fin.castAdd, dif_pos (show (Fin.castLE (Nat.le_add_right 270 10) j).val < 270 from j.isLt), mul_comm]
        rfl
    rw [hsplit, Payment.maskFunction]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Payment.mono]
  rw [hmask]
  unfold maskEvalNK Payment.maskFunction
  have hsplit28 : ∀ i : Fin 10,
      (∑ k : Fin 28, (if k.val = 0 then u.val.2 ⟨270 + i.val, by omega⟩
        else u.val.2 ⟨27 * i.val + (k.val - 1), by omega⟩) * p.x i ^ k.val) =
      u.val.2 ⟨270 + i.val, by omega⟩ +
        ∑ j : Fin 27, u.val.2 ⟨27 * i.val + j.val, by omega⟩ * p.x i ^ (j.val + 1) := by
    intro i
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ite_true, pow_zero, mul_one, Fin.val_succ, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel]
  simp_rw [hsplit28]
  rw [Finset.sum_add_distrib]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine congrArg ((∑ i : Fin 10, u.val.2 ⟨270 + i.val, by omega⟩) + ·) ?_
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 10) (n := 27)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hv : (finProdFinEquiv (i, j)).val = 27 * i.val + j.val := by
    simp [finProdFinEquiv]; omega
  simp only [Payment.mono, Payment.roundAt, hv,
    show (27 * i.val + j.val) / 27 = i.val by omega,
    show (27 * i.val + j.val) % 27 = j.val by omega]

attribute [local irreducible] scatterNK activeColNK V2.ZK3.Concrete.full
  V2.ZK5.Honest.Trial.Domain.node V2.ZK3.Honest.Trial.Domain.node

private theorem atPointNK_congr (s : Payment.Statement) (z : Challenges F) (x : Fin 10 → F)
    (a₁ a₂ : Payment.Opening)
    (hb : ∀ i (c : Fin 27), a₁ i (IOP.baseCol c) = a₂ i (IOP.baseCol c))
    (h27 : a₁ 0 27 = a₂ 0 27) (h28 : a₁ 0 28 = a₂ 0 28) (j : Fin 33) :
    atPointNK s z x a₁ j = atPointNK s z x a₂ j := by
  have hslot : ∀ side k zz, atSlotNK s x a₁ side k zz = atSlotNK s x a₂ side k zz := fun side k zz => by
    unfold atSlotNK
    have hf : (fun (c : Fin 27) (_ : IOP.Row) => a₁ 0 (IOP.baseCol c)) =
        (fun (c : Fin 27) (_ : IOP.Row) => a₂ 0 (IOP.baseCol c)) := by
      funext c _; exact hb 0 c
    rw [hf]
  have hhelp : ∀ zz h, helperAtNK s x a₁ zz h = helperAtNK s x a₂ zz h := fun zz h => by
    unfold helperAtNK; rw [hslot, hslot, hslot, hslot]
  have hst : ∀ b : Fin 4, (fun k : ℕ => a₁ b (IOP.baseCol ⟨k % 27, by omega⟩)) =
      (fun k : ℕ => a₂ b (IOP.baseCol ⟨k % 27, by omega⟩)) := fun b =>
    funext fun k => hb b _
  unfold atPointNK
  dsimp only
  split_ifs
  · rw [hst 0, hst 1, hst 2]
  · rw [hst 0, hst 1, hst 2]
  · rw [h27, hhelp]
  · rw [h28, hhelp]

attribute [local irreducible] realTraceNK Payment.openedAt jointMatrixNK togetherNK paddingNK maskEvalNK

private theorem realTraceNK_27 (t : IOP.Witness M) (x : V M 8246) (act : V F 430) (j : IOP.Row) :
    realTraceNK t x act 27 j = scatterNK activeColNK act (atColNK 0 (Payment.number j)) := by
  unfold realTraceNK
  rw [dite_eq_right (show ¬(27 : IOP.Col).val < 27 by decide)]
  simp only [show ((27 : IOP.Col).val = 27) = true by decide, ite_true]

private theorem realTraceNK_28 (t : IOP.Witness M) (x : V M 8246) (act : V F 430) (j : IOP.Row) :
    realTraceNK t x act 28 j = scatterNK activeColNK act (atColNK 1 (Payment.number j)) := by
  unfold realTraceNK
  rw [dite_eq_right (show ¬(28 : IOP.Col).val < 27 by decide)]
  simp only [show ((28 : IOP.Col).val = 27) = false by decide,
    show ((28 : IOP.Col).val = 28) = true by decide, Bool.false_eq_true, ite_false, ite_true]

private theorem realTraceNK_29 (t : IOP.Witness M) (x : V M 8246) (act : V F 430) (j : IOP.Row) :
    realTraceNK t x act 29 j = 0 := by
  unfold realTraceNK
  rw [dite_eq_right (show ¬(29 : IOP.Col).val < 27 by decide)]
  simp only [show ((29 : IOP.Col).val = 27) = false by decide,
    show ((29 : IOP.Col).val = 28) = false by decide, Bool.false_eq_true, ite_false]

include ht in
theorem endValueNKEq (x : V M 8246) (z : PoolNK) (hz : challenges raw = z) :
    let p := pointsNK e z
    let act := actOf x (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let b := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK x + t)
    let y1 := (jointMatrixNK p).mulVecLin (togetherNK p u act)
    endValueNK a e raw p b y1 =
      terminalAtNK a.statement (realFixedNK e t x raw act).z
        (realFixedNK e t x raw act).theta (realFixedNK e t x raw act).y
        (realFixedNK e t x raw act).mu (V2.ZK3.Honest.value e 21 z.2) p.x
        (varyNK p (realFixedNK e t x raw act) u p.x) := by
  intro p act u b y1
  have etaEq : Wire.scalar e raw 50 = V2.ZK3.Honest.value e 21 z.2 := by rw [← hz]; rfl
  have eqOpen (i : Fin 4) (c : IOP.Col)
      (h : c.val < 27 ∨ (i = 0 ∧ (c = 27 ∨ c = 28)) ∨ (i = 3 ∧ c = 29)) :
      Wire.answerAt b y1 i.val c = varyNK p (realFixedNK e t x raw act) u p.x i c := by
    rcases h with hc | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · let c0 : Fin 27 := ⟨c.val, hc⟩
      have eqc : c = IOP.baseCol c0 := Fin.ext rfl
      rw [eqc, openedBaseEqNK t ht x act p y1 i c0, varyNK]
      have ne27 : IOP.baseCol c0 ≠ 27 := fun he => by have := congrArg Fin.val he; simp [IOP.baseCol] at this; omega
      have ne28 : IOP.baseCol c0 ≠ 28 := fun he => by have := congrArg Fin.val he; simp [IOP.baseCol] at this; omega
      have ne29 : IOP.baseCol c0 ≠ 29 := fun he => by have := congrArg Fin.val he; simp [IOP.baseCol] at this; omega
      simp only [ne27, ne28, ne29, and_false, ite_false, realFixedNK]
    · have idx : Fin.ofNat 600 (92 * ((27 : IOP.Col).val - 27) + (0 : Fin 4).val + 1) = ⟨92 * (0 : Fin 2).val + 1, by omega⟩ := by decide
      rw [Wire.answerAt, dite_eq_right (by decide : ¬ (27 : IOP.Col).val < 27), idx]
      simp only [varyNK, realFixedNK, and_self, ite_true]
      have h0 := helperRowEqNK p u act 0
      have hcol27 : (⟨27 + (0 : Fin 2).val, by omega⟩ : IOP.Col) = 27 := rfl
      rw [hcol27] at h0
      have trEq : Payment.openedAt (realTraceNK t x act) p.x 0 27 =
          Payment.openedAt (realTraceNK 0 0 act) p.x 0 27 := by
        unfold Payment.openedAt; apply Finset.sum_congr rfl; intro j _
        rw [realTraceNK_27, realTraceNK_27]
      rw [trEq]; exact h0
    · have idx : Fin.ofNat 600 (92 * ((28 : IOP.Col).val - 27) + (0 : Fin 4).val + 1) = ⟨92 * (1 : Fin 2).val + 1, by omega⟩ := by decide
      rw [Wire.answerAt, dite_eq_right (by decide : ¬ (28 : IOP.Col).val < 27), idx]
      simp only [varyNK, realFixedNK, show (28 : IOP.Col) ≠ 27 by decide, and_false, and_self, ite_false, ite_true]
      have h1 := helperRowEqNK p u act 1
      have hcol28 : (⟨27 + (1 : Fin 2).val, by omega⟩ : IOP.Col) = 28 := rfl
      rw [hcol28] at h1
      have trEq : Payment.openedAt (realTraceNK t x act) p.x 0 28 =
          Payment.openedAt (realTraceNK 0 0 act) p.x 0 28 := by
        unfold Payment.openedAt; apply Finset.sum_congr rfl; intro j _
        rw [realTraceNK_28, realTraceNK_28]
      rw [trEq]; exact h1
    · have idx : Fin.ofNat 600 (92 * ((29 : IOP.Col).val - 27) + (3 : Fin 4).val + 1) = 188 := by decide
      rw [Wire.answerAt, dite_eq_right (by decide : ¬ (29 : IOP.Col).val < 27), idx]
      simp only [varyNK, realFixedNK, show (3 : Fin 4) ≠ 0 by decide, false_and, ite_false, and_self, ite_true]
      have trEq : Payment.openedAt (realTraceNK t x act) p.x 3 29 = 0 := by
        unfold Payment.openedAt; apply Finset.sum_eq_zero; intro j _
        rw [realTraceNK_29, zero_mul]
      rw [trEq, zero_add]
      exact maskRowEqNK p u act
  unfold endValueNK terminalAtNK
  dsimp only
  have h27 := eqOpen 0 27 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have h28 := eqOpen 0 28 (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have h29 := eqOpen 3 29 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hat : atPointNK a.statement (copyCh e raw) p.x (fun i => Wire.answerAt b y1 i.val) =
      atPointNK a.statement (realFixedNK e t x raw act).z p.x (varyNK p (realFixedNK e t x raw act) u p.x) :=
    funext (atPointNK_congr a.statement (copyCh e raw) p.x _ _
      (fun i c => eqOpen i (IOP.baseCol c) (Or.inl c.isLt)) h27 h28)
  have hz_eq : ((Wire.scalar e raw (2 + 3 * 0), Wire.scalar e raw (2 + 3 * 1)),
      Wire.scalar e raw (2 + 3 * 2), Wire.scalar e raw (2 + 3 * 3)) = (realFixedNK e t x raw act).z := rfl
  have hth_eq : Wire.scalar e raw (2 + 3 * 4) = (realFixedNK e t x raw act).theta := rfl
  have hy_eq : ∀ i : Fin 10, Wire.scalar e raw (2 + 3 * (5 + i.val)) = (realFixedNK e t x raw act).y i :=
    fun i => congrArg (Wire.scalar e raw) (by omega)
  have hmu_eq : Wire.scalar e raw (2 + 3 * 15) = (realFixedNK e t x raw act).mu := rfl
  have heta_eq : Wire.scalar e raw (2 + 3 * 16) = V2.ZK3.Honest.value e 21 z.2 := etaEq
  simp_rw [hy_eq]
  rw [hz_eq, hth_eq, hmu_eq, heta_eq, h27, h28, h29]
  have hat' : atPointNK a.statement (realFixedNK e t x raw act).z p.x (fun i => Wire.answerAt b y1 i.val) =
      atPointNK a.statement (realFixedNK e t x raw act).z p.x (varyNK p (realFixedNK e t x raw act) u p.x) := hat
  rw [hat']

theorem realArithNK_firstLeaf (z : PoolNK)
    (q : V2.Sound.Sample) (hq : chooseSet z.1.2 = some q) (j : Line₁) (hj : j ∈ q.val) (r : ℕ) :
    let p := pointsNK e z
    let act := actOf (X d) (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let fix := realFixedNK e t (X d) raw act
    let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p t
    let y1 := openingsNK p u + displacementNK p fix.batch fix.active
    let y2 := messageNK p a.statement fix (V2.ZK3.Honest.value e 21 z.2) u
    valueAt (Exchange.line j) ((realArithNK e a t actOf).first d (Fin.ofNat 32 r)) (r / 32) =
      (decodeNK e raw a z bObs (y1, y2)).leaf 0 (Exchange.line j) r := by
  intro p act u fix bObs y1 y2
  have dec0 : (decodeNK e raw a z bObs (y1, y2)).leaf 0 (Exchange.line j) r =
      Wire.first e z bObs y1 (Exchange.line j) r := by
    simp only [decodeNK, Wire.recover, ite_true]
  have link : ∀ i s b k, Base.proj k (y1 (Wire.jointPos b i s)) =
      V2.ZK3.Concrete.full (Wire.points e z) (Wire.face (jointVecNK e d act) b k) 0 (Wire.position i s) := by
    intro i s b k
    have h1 := obsLinkNK e t actOf d raw z i s b k
    dsimp only at h1
    rw [full5_eq_full3 (pointsNK e z)] at h1
    exact h1
  rw [dec0]
  unfold Wire.first
  have hb_add : bObs = V2.ZK3.Concrete.full (Wire.points e z) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) := by
    have h1 : bObs = V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) := (map_add _ _ _).symm
    rw [full5_eq_full3 p] at h1
    exact h1
  by_cases hlt : r % 32 < 27
  · rw [dite_eq_left hlt]
    have hlt' : (Fin.ofNat 32 r).val < 27 := hlt
    dsimp only [realArithNK]
    rw [dite_eq_left hlt', hb_add]
    exact (Wire.opens e z q hq j hj (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) ⟨r % 32, hlt⟩ (r / 32)).symm
  · rw [dite_eq_right hlt]
    have hlt' : ¬ (Fin.ofNat 32 r).val < 27 := hlt
    dsimp only [realArithNK]
    rw [dite_eq_right hlt', ← faceBlock2IndepNK e d act]
    exact (Wire.jointOpens e z q hq j hj y1 (jointVecNK e d act) link 2 ⟨r % 32 - 27, by omega⟩ (r / 32)).symm

theorem realArithNK_secondLeaf (z : PoolNK)
    (q : V2.Sound.Sample) (hq : chooseSet z.1.2 = some q) (j : Line₁) (hj : j ∈ q.val) (r : ℕ) :
    let p := pointsNK e z
    let act := actOf (X d) (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let fix := realFixedNK e t (X d) raw act
    let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p t
    let y1 := openingsNK p u + displacementNK p fix.batch fix.active
    let y2 := messageNK p a.statement fix (V2.ZK3.Honest.value e 21 z.2) u
    valueAt (Exchange.line j) ((realArithNK e a t actOf).second d raw (Fin.ofNat 10 r)) (r / 10) =
      (decodeNK e raw a z bObs (y1, y2)).leaf 1 (Exchange.line j) r := by
  intro p act u fix bObs y1 y2
  have dec1 : (decodeNK e raw a z bObs (y1, y2)).leaf 1 (Exchange.line j) r =
      Wire.second e z y1 (Exchange.line j) r := by
    simp only [decodeNK, Wire.recover, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
  have link : ∀ i s b k, Base.proj k (y1 (Wire.jointPos b i s)) =
      V2.ZK3.Concrete.full (Wire.points e z) (Wire.face (jointVecNK e d act) b k) 0 (Wire.position i s) := by
    intro i s b k
    have h1 := obsLinkNK e t actOf d raw z i s b k
    dsimp only at h1
    rw [full5_eq_full3 (pointsNK e z)] at h1
    exact h1
  rw [dec1]
  exact (Wire.secondWord e z q hq j hj y1 (jointVecNK e d act) link r).symm

include ht in
theorem realArithNK_foldedLeaf (z : PoolNK) (hz : challenges raw = z)
    (q : V2.Sound.Sample) (hq : chooseSet z.1.2 = some q) (j : Line₁) (hj : j ∈ q.val)
    (r : ℕ) (hr : r < 40) :
    let p := pointsNK e z
    let act := actOf (X d) (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let fix := realFixedNK e t (X d) raw act
    let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p t
    let y1 := openingsNK p u + displacementNK p fix.batch fix.active
    let y2 := messageNK p a.statement fix (V2.ZK3.Honest.value e 21 z.2) u
    foldedAt (Wire.asLeaf j) ((realArithNK e a t actOf).folded d raw (Fin.ofNat 10 r)) (r / 10) =
      (decodeNK e raw a z bObs (y1, y2)).leaf 2 (Wire.asLeaf j) r := by
  intro p act u fix bObs y1 y2
  have dec2 : (decodeNK e raw a z bObs (y1, y2)).leaf 2 (Wire.asLeaf j) r =
      Wire.limb r (Wire.atSibling q (Wire.asLeaf j) (restoreNK p (Wire.combine (Wire.mixers e raw) bObs) y1) (Fin.ofNat 4 (r / 10))) := by
    simp only [decodeNK, Wire.recover, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ite_false, hq]; rfl
  rw [dec2, obsRestoredNK e t ht actOf d raw z]
  have hnodes (i : Fin 21) : p.node i = V2.ZK3.Honest.Trial.Domain.node (IOP.order q i).val := by
    simp only [p, pointsNK, pts5of3, Wire.points, V2.ZK3.Honest.Trial.pointsOf,
      V2.ZK3.Honest.Trial.remaining, hq, Option.map_some, Option.getD_some]
  have hf := opensFoldNK q p hnodes j hj
    (Wire.batchRest (pts3of5 p) (jointVecNK e d act) + Wire.batchBase (Wire.mixers e raw) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    (Fin.ofNat 4 (r / 10)) (Wire.limb r)
  have mod10 : Wire.limb (Fin.ofNat 10 r).val = Wire.limb r := by
    ext g
    simp only [Wire.limb, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Fin.val_ofNat]
    have h5 : r % 10 % 5 = r % 5 := by omega
    have h2 : r % 10 / 5 % 2 = r / 5 % 2 := by omega
    simp only [h5, h2]
  have h4 : (Fin.ofNat 4 (r / 10)).val = r / 10 := Nat.mod_eq_of_lt (by omega)
  rw [hf, h4]
  change foldedAt (Wire.asLeaf j) (fun k => Wire.limb (Fin.ofNat 10 r).val
    (Wire.reduced (Wire.points e (challenges raw))
      (Wire.batchRest (Wire.points e (challenges raw)) (jointVecNK e d act) +
        Wire.batchBase (Wire.mixers e raw) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) k)) (r / 10) = _
  rw [hz, mod10]
  rfl

include ht in
theorem realArithNK_body (z : PoolNK) (hz : challenges raw = z) (r k : ℕ)
    (hk : r ≤ 30 → r ≠ 16 → ¬ r < 27 → (k / 5) / 30 < 87) :
    let p := pointsNK e z
    let act := actOf (X d) (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let fix := realFixedNK e t (X d) raw act
    let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p t
    let y1 := openingsNK p u + displacementNK p fix.batch fix.active
    let y2 := messageNK p a.statement fix (V2.ZK3.Honest.value e 21 z.2) u
    (realArithNK e a t actOf).body d raw r k = (decodeNK e raw a z bObs (y1, y2)).row r k := by
  intro p act u fix bObs y1 y2
  have hb : bObs = V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) :=
    (map_add _ _ _).symm
  have hend : endValueNK a e raw p bObs y1 =
      terminalAtNK a.statement fix.z fix.theta fix.y fix.mu (V2.ZK3.Honest.value e 21 z.2) p.x
        (varyNK p fix u p.x) := by
    have eqA : (fun i : Fin 4 => Wire.answerAt bObs y1 i.val) =
        (fun i : Fin 4 => Wire.answerAt (V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
          ((jointMatrixNK p).mulVecLin (togetherNK p u act)) i.val) := by
      funext i c; rw [hb]; exact obsAnswerEqNK p u act fix.batch _ i.val (by omega) c
    have eqE : endValueNK a e raw p bObs y1 =
        endValueNK a e raw p (V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
          ((jointMatrixNK p).mulVecLin (togetherNK p u act)) := by
      unfold endValueNK; dsimp only; rw [eqA]
    rw [eqE]
    exact endValueNKEq e a t ht actOf d raw (X d) z hz
  have hrest := obsRestoredNK e t ht actOf d raw z
  have lhsEq : (realArithNK e a t actOf).body d raw r k =
      if r ≤ 30 then
        Base.proj (Fin.ofNat 5 k) (if r = 16 then Wire.backward (pts3of5 p) y2 (endValueNK a e raw p bObs y1) 10
          else if r < 27 then Wire.sentAt (pts3of5 p) y2 (endValueNK a e raw p bObs y1) (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 (k / 5))
          else Wire.answerAt (V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
            ((jointMatrixNK p).mulVecLin (jointVecNK e d act))
            ((if r = 30 then 4 else 0) + (k / 5) / 30) (Fin.ofNat 30 (k / 5)))
      else Wire.limb k (wideNK p z e raw (restoreNK p (Wire.combine (Wire.mixers e raw) bObs) y1) r (k / 10)) := by
    have hbody : (realArithNK e a t actOf).body d raw r k =
        if r ≤ 30 then
          Base.proj (Fin.ofNat 5 k) (if r = 16 then Wire.backward (pts3of5 p) y2
              (terminalAtNK a.statement fix.z fix.theta fix.y fix.mu (V2.ZK3.Honest.value e 21 z.2) p.x (varyNK p fix u p.x)) 10
            else if r < 27 then Wire.sentAt (pts3of5 p) y2
              (terminalAtNK a.statement fix.z fix.theta fix.y fix.mu (V2.ZK3.Honest.value e 21 z.2) p.x (varyNK p fix u p.x))
              (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 (k / 5))
            else Wire.answerAt (V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
              ((jointMatrixNK p).mulVecLin (jointVecNK e d act))
              ((if r = 30 then 4 else 0) + (k / 5) / 30) (Fin.ofNat 30 (k / 5)))
        else Wire.limb k (wideNK p z e raw ((unrestrictedNK p).mulVecLin
          (Wire.batchRest (pts3of5 p) (jointVecNK e d act) +
            Wire.batchBase (Wire.mixers e raw) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))) r (k / 10)) := by
      unfold realArithNK
      dsimp only
      rw [hz]
      rfl
    rw [hbody, ← hend, ← hrest]
  have rhsEq : (decodeNK e raw a z bObs (y1, y2)).row r k =
      if r ≤ 30 then
        Base.proj (Fin.ofNat 5 k) (if r = 16 then Wire.backward (pts3of5 p) y2 (endValueNK a e raw p bObs y1) 10
          else if r < 27 then Wire.sentAt (pts3of5 p) y2 (endValueNK a e raw p bObs y1) (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 (k / 5))
          else Wire.answerAt bObs y1 ((if r = 30 then 4 else 0) + (k / 5) / 30) (Fin.ofNat 30 (k / 5)))
      else Wire.limb k (wideNK p z e raw (restoreNK p (Wire.combine (Wire.mixers e raw) bObs) y1) r (k / 10)) := rfl
  rw [lhsEq, rhsEq]
  by_cases h30 : r ≤ 30
  · rw [ite_eq_left h30, ite_eq_left h30]
    apply congrArg (Base.proj (Fin.ofNat 5 k))
    by_cases h16 : r = 16
    · rw [ite_eq_left h16, ite_eq_left h16]
    · rw [ite_eq_right h16, ite_eq_right h16]
      by_cases h27 : r < 27
      · rw [ite_eq_left h27, ite_eq_left h27]
      · rw [ite_eq_right h27, ite_eq_right h27, hb, ← jointVecNK_eq e p d act]
        have lt91 : (if r = 30 then 4 else 0) + (k / 5) / 30 < 91 := by
          have := hk h30 h16 h27; split_ifs <;> omega
        exact (obsAnswerEqNK p u act fix.batch _ _ lt91 _).symm
  · rw [ite_eq_right h30, ite_eq_right h30]

end CorrespondenceNK

#print axioms hasSizeNK
#print axioms referenceNK
#print axioms maskBalancedNK
#print axioms agreementNK
#print axioms batchedNK
#print axioms opensFoldNK
#print axioms realArithNK_isRealMaskedNK
#print axioms endValueNKEq
#print axioms realArithNK_firstLeaf
#print axioms realArithNK_secondLeaf
#print axioms realArithNK_foldedLeaf
#print axioms realArithNK_body
end V2.NKWallet.Join.RealArithInstanceNK
