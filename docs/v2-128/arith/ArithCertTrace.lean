import ArithCertMath
import B12P14Instance
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3 V2.ZK3.Concrete V2.ZK3.Concrete.Dependence V2.ZK3.Honest V2.ZK3.Honest.Trial
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def encG (x : G) : Bytes :=
  (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).1 i).val)).flatten ++
  (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).2 i).val)).flatten

private theorem decicBasis_fst (x : G) : (decicBasis x).1 = Fibre.Four.component 0 x := by
  have hdim : (AdjoinRoot.powerBasis field_tower.1.ne_zero).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, Sound.quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hlt : 0 < (AdjoinRoot.powerBasis field_tower.1.ne_zero).dim := by omega
  simp only [decicBasis, Equiv.trans_apply, Equiv.coe_fn_mk, Payload.basis,
    Fibre.Four.component, dite_eq_left hlt]
  rfl

private theorem decicBasis_snd (x : G) : (decicBasis x).2 = Fibre.Four.component 1 x := by
  have hdim : (AdjoinRoot.powerBasis field_tower.1.ne_zero).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, Sound.quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hlt : 1 < (AdjoinRoot.powerBasis field_tower.1.ne_zero).dim := by omega
  simp only [decicBasis, Equiv.trans_apply, Equiv.coe_fn_mk, Payload.basis,
    Fibre.Four.component, dite_eq_left hlt]
  rfl

/-- `WireAssemblyPart1`'s `encG` agrees byte-for-byte with `Wire.limb` encoding of `G`. -/
theorem encG_eq_limbs (x : G) :
    encG x = (List.ofFn fun k : Fin 10 => le32 (Wire.limb k.val x).val).flatten := by
  have hsplit : (List.ofFn fun k : Fin 10 => le32 (Wire.limb k.val x).val) =
      (List.ofFn fun i : Fin 5 => le32 (Wire.limb i.val x).val) ++
      (List.ofFn fun i : Fin 5 => le32 (Wire.limb (5 + i.val) x).val) := by
    apply List.ext_getElem
    · simp
    · intro n hn1 hn2
      by_cases h5 : n < 5
      · rw [List.getElem_append_left (by simp; exact h5), List.getElem_ofFn, List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
        simp only [List.length_ofFn]
        exact congrArg (fun k => le32 (Wire.limb k x).val) (show n = 5 + (n - 5) by omega)
  rw [hsplit, List.flatten_append]
  unfold encG
  congr 1
  · congr 1; apply congrArg List.ofFn; funext i
    rw [decicBasis_fst, ← Fibre.Base.component]
    simp only [Wire.limb, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      show i.val % 5 = i.val from Nat.mod_eq_of_lt i.isLt,
      show i.val / 5 % 2 = 0 by omega]
  · congr 1; apply congrArg List.ofFn; funext i
    rw [decicBasis_snd, ← Fibre.Base.component]
    simp only [Wire.limb, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      show (5 + i.val) % 5 = i.val by omega,
      show (5 + i.val) / 5 % 2 = 1 by omega]

/-- Byte payload of certificate sumcheck round `r` in the balanced model (`Wire.certificateAt`). -/
def modelCertRoundBytes (p : Points) (z : Trial.Pool) (e : Fin orderF ≃ F)
    (x : Prefix) (v : Y) (r : ℕ) : Bytes :=
  (List.ofFn fun j : Fin 20 =>
    le32 (Wire.limb j.val (Wire.certificateAt p z e x v r (j.val / 10))).val).flatten

theorem modelCertRoundBytes_eq (p : Points) (z : Trial.Pool) (e : Fin orderF ≃ F)
    (x : Prefix) (v : Y) (r : ℕ) :
    modelCertRoundBytes p z e x v r =
      encG (Wire.certificateAt p z e x v r 0) ++ encG (Wire.certificateAt p z e x v r 1) := by
  rw [encG_eq_limbs, encG_eq_limbs, ← List.flatten_append]
  unfold modelCertRoundBytes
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

/-- Exact 6-round correspondence between `WireAssemblyPart1.certSumcheckTrace` and
`B12P12FinalRounds.{reducePairs, certificateAt}` for EVERY canonical input and
EVERY challenge transcript `x : Prefix`. -/
theorem certSumcheckTrace_eq_model
    (O : Bytes → Block)
    (e : Fin orderF ≃ F) (p : Points) (z : Trial.Pool) (x : Prefix) (v : Y)
    (f0 u0 : ℕ → G)
    (hf0 : f0 = Wire.foldedMessage v)
    (hu0 : u0 = Wire.dualVector p z e x)
    (st : ℕ → Block)
    (hstep : ∀ k : Fin 6,
      let msg := modelCertRoundBytes p z e x v k.val
      let d := O (octets (value (st k.val)) ++ [0, (160 + (50 + k.val)).toUInt8] ++ le32 80 ++ msg)
      RO.reduce sampleBasis (value (O (octets (value d) ++ [1]))) = scalar e x (228 + 3 * k.val) ∧
      O (octets (value d) ++ [2]) = st (k.val + 1))
    (k : ℕ) (hk : k ≤ 6) :
    certSumcheckTrace O f0 u0 (st 0) k hk =
      (st k,
       (List.range k).flatMap (modelCertRoundBytes p z e x v),
       Wire.reducePairs e x (Wire.foldedMessage v) k,
       Wire.reducePairs e x (Wire.dualVector p z e x) k) := by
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
          Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m)) =
        Wire.certificateAt p z e x v k 0 := by
      unfold Wire.certificateAt; simp
    have hc2 : (∑ m ∈ Finset.range (32 / 2 ^ k),
        (Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m + 1) -
          Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m)) *
        (Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m + 1) -
          Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m))) =
        Wire.certificateAt p z e x v k 1 := by
      unfold Wire.certificateAt; simp
    have hmsg : encG (Wire.certificateAt p z e x v k 0) ++
        encG (Wire.certificateAt p z e x v k 1) =
        modelCertRoundBytes p z e x v k :=
      (modelCertRoundBytes_eq p z e x v k).symm
    obtain ⟨hr, hst⟩ := hstep ⟨k, hkl⟩
    simp only at hr hst
    have hrange : (List.range (k + 1)).flatMap (modelCertRoundBytes p z e x v) =
        (List.range k).flatMap (modelCertRoundBytes p z e x v) ++
          modelCertRoundBytes p z e x v k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hmsg_eq :
        ((List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis
            (∑ m ∈ Finset.range (32 / 2 ^ k),
              Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m) *
                Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m))).1 i).val).flatten ++
          (List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis
            (∑ m ∈ Finset.range (32 / 2 ^ k),
              Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m) *
                Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m))).2 i).val).flatten) ++
        ((List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis
            (∑ m ∈ Finset.range (32 / 2 ^ k),
              (Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m + 1) -
                Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m)) *
              (Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m + 1) -
                Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m)))).1 i).val).flatten ++
          (List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis
            (∑ m ∈ Finset.range (32 / 2 ^ k),
              (Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m + 1) -
                Wire.reducePairs e x (Wire.foldedMessage v) k (2 * m)) *
              (Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m + 1) -
                Wire.reducePairs e x (Wire.dualVector p z e x) k (2 * m)))).2 i).val).flatten) =
        modelCertRoundBytes p z e x v k := by
      change encG _ ++ encG _ = _
      rw [hs0, hc2, hmsg]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; rw [hmsg_eq, hst]
    · dsimp only; rw [hrange, hmsg_eq]
    · dsimp only; funext m; rw [hmsg_eq, hr]; rfl
    · dsimp only; funext m; rw [hmsg_eq, hr]; rfl

#print axioms encG_eq_limbs
#print axioms modelCertRoundBytes_eq
#print axioms certSumcheckTrace_eq_model
end V2.Coupling.Fifteen.Arith
