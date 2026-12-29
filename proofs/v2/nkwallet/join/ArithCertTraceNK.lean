import ArithCertTrace
import nkwallet.join.RealArithInstanceNK

/-!
# V2-PIN-8 Certificate Sumcheck Trace Correspondence (`ArithCertTraceNK`)

Ports `ArithCertTrace.lean` onto `V2.ZK5.Concrete.Points`, `dualVectorNK`, and
`certificateAtNK` (reusing `encG_eq_limbs` from `ArithCertTrace`).
-/

noncomputable section
namespace V2.NKWallet.Join.ArithCertTraceNK

open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Coupling.Fifteen.Arith
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Mask.RealArithNK
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def encGNK (x : G) : Bytes :=
  (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).1 i).val)).flatten ++
  (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).2 i).val)).flatten

private theorem encGNK_eq_limbs (x : G) :
    encGNK x = (List.ofFn fun k : Fin 10 => le32 (Wire.limb k.val x).val).flatten :=
  encG_eq_limbs x

/-- Byte payload of certificate sumcheck round `r` in the balanced NK model (`certificateAtNK`). -/
def modelCertRoundBytesNK (p : V2.ZK5.Concrete.Points) (z : PoolNK) (e : Fin orderF ≃ F)
    (x : Prefix) (v : V2.ZK5.Concrete.Dependence.Y) (r : ℕ) : Bytes :=
  (List.ofFn fun j : Fin 20 =>
    le32 (Wire.limb j.val (certificateAtNK p z e x v r (j.val / 10))).val).flatten

theorem modelCertRoundBytesNK_eq (p : V2.ZK5.Concrete.Points) (z : PoolNK) (e : Fin orderF ≃ F)
    (x : Prefix) (v : V2.ZK5.Concrete.Dependence.Y) (r : ℕ) :
    modelCertRoundBytesNK p z e x v r =
      encGNK (certificateAtNK p z e x v r 0) ++ encGNK (certificateAtNK p z e x v r 1) := by
  rw [encGNK_eq_limbs, encGNK_eq_limbs, ← List.flatten_append]
  unfold modelCertRoundBytesNK
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro n hn1 hn2
    by_cases h10 : n < 10
    · rw [List.getElem_append_left (by simp; exact h10), List.getElem_ofFn, List.getElem_ofFn]
      simp only [show n / 10 = 0 by omega]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
      rw [List.length_ofFn] at hn1
      simp only [List.length_ofFn, show n / 10 = 1 by omega]
      have hlimb : Wire.limb n = Wire.limb (n - 10) := by
        ext g
        simp only [Wire.limb, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          show n % 5 = (n - 10) % 5 by omega, show n / 5 % 2 = (n - 10) / 5 % 2 by omega]
      rw [hlimb]

/-- Exact 6-round correspondence between `certSumcheckTrace` and `certificateAtNK`
for every canonical input and challenge transcript `x : Prefix`. -/
theorem certSumcheckTrace_eq_modelNK
    (O : Bytes → Block)
    (e : Fin orderF ≃ F) (p : V2.ZK5.Concrete.Points) (z : PoolNK) (x : Prefix)
    (v : V2.ZK5.Concrete.Dependence.Y)
    (f0 u0 : ℕ → G)
    (hf0 : f0 = Wire.foldedMessage v)
    (hu0 : u0 = dualVectorNK p z e x)
    (st : ℕ → Block)
    (hstep : ∀ k : Fin 6,
      let msg := modelCertRoundBytesNK p z e x v k.val
      let d := O (octets (value (st k.val)) ++ [0, (160 + (50 + k.val)).toUInt8] ++ le32 80 ++ msg)
      RO.reduce sampleBasis (value (O (octets (value d) ++ [1]))) = scalar e x (228 + 3 * k.val) ∧
      O (octets (value d) ++ [2]) = st (k.val + 1))
    (k : ℕ) (hk : k ≤ 6) :
    certSumcheckTrace O f0 u0 (st 0) k hk =
      (st k,
       (List.range k).flatMap (modelCertRoundBytesNK p z e x v),
       Wire.reducePairs e x (Wire.foldedMessage v) k,
       Wire.reducePairs e x (dualVectorNK p z e x) k) := by
  induction k with
  | zero =>
    subst hf0 hu0
    simp [certSumcheckTrace_zero, Wire.reducePairs]
  | succ k ih =>
    have hkl : k < 6 := by omega
    rw [certSumcheckTrace_succ O f0 u0 (st 0) k hk, ih (by omega)]
    dsimp only
    have hs0 : (∑ m ∈ Finset.range (32 / 2 ^ k),
        Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m) *
          Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m)) =
        certificateAtNK p z e x v k 0 := by
      unfold certificateAtNK; simp
    have hc2 : (∑ m ∈ Finset.range (32 / 2 ^ k),
        (Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m + 1) -
          Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m)) *
        (Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m + 1) -
          Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m))) =
        certificateAtNK p z e x v k 1 := by
      unfold certificateAtNK; simp
    have hmsg : encGNK (certificateAtNK p z e x v k 0) ++
        encGNK (certificateAtNK p z e x v k 1) =
        modelCertRoundBytesNK p z e x v k :=
      (modelCertRoundBytesNK_eq p z e x v k).symm
    obtain ⟨hr, hst⟩ := hstep ⟨k, hkl⟩
    simp only at hr hst
    have hrange : (List.range (k + 1)).flatMap (modelCertRoundBytesNK p z e x v) =
        (List.range k).flatMap (modelCertRoundBytesNK p z e x v) ++
          modelCertRoundBytesNK p z e x v k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hmsg_eq :
        ((List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis
            (∑ m ∈ Finset.range (32 / 2 ^ k),
              Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m) *
                Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m))).1 i).val).flatten ++
          (List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis
            (∑ m ∈ Finset.range (32 / 2 ^ k),
              Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m) *
                Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m))).2 i).val).flatten) ++
        ((List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis
            (∑ m ∈ Finset.range (32 / 2 ^ k),
              (Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m + 1) -
                Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m)) *
              (Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m + 1) -
                Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m)))).1 i).val).flatten ++
          (List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis
            (∑ m ∈ Finset.range (32 / 2 ^ k),
              (Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m + 1) -
                Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m)) *
              (Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m + 1) -
                Wire.reducePairs e x (dualVectorNK p z e x) k (2 * m)))).2 i).val).flatten) =
        modelCertRoundBytesNK p z e x v k := by
      change encGNK _ ++ encGNK _ = _
      rw [hs0, hc2, hmsg]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; rw [hmsg_eq, hst]
    · dsimp only; rw [hrange, hmsg_eq]
    · dsimp only; funext m; rw [hmsg_eq, hr]; rfl
    · dsimp only; funext m; rw [hmsg_eq, hr]; rfl

#print axioms modelCertRoundBytesNK_eq
#print axioms certSumcheckTrace_eq_modelNK

end V2.NKWallet.Join.ArithCertTraceNK
