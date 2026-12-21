import Couple.Scope

noncomputable section
namespace V2Model.B3.Build
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK5 V2.ZK5.Concrete
open V2.ZK5.Campaign.Seeded.Online.Wire.Attempted V2.ZK5.Campaign.Seeded.Online.Wire.Joint
open V2.ZK5.Hybrid.Lazy V2.ZK5.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (K : Payment.Digest)

theorem emptyFree (r c : ℕ) (hr : r < 1023) (hc : c < 27)
    (h : 27 - width (r/16) (r%16) ≤ c) : wTraceRaw K r c = 0 := by
  unfold wTraceRaw
  unfold width at h
  by_cases b : r / 16 < 57
  · rw [ite_eq_left b]
    rw [ite_eq_left b] at h
    unfold early at h
    unfold V2.ZK.P15.blockRowM
    by_cases endBlock : 13 ≤ r%16
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      rfl
    have outside : ¬ (2 ≤ r%16 ∧ r%16 ≤ 5) := by split_ifs at h <;> omega
    have high : ¬ c < 24 := by split_ifs at h <;> omega
    rw [ite_eq_right outside]
    split <;> simp only [high,↓reduceIte,Pi.zero_apply,ite_self,ite_apply]
  · rw [ite_eq_right b]
    rw [ite_eq_right b] at h
    by_cases j : r / 16 < 63
    · rw [ite_eq_left j]
      rw [ite_eq_left j] at h
      unfold middle at h
      have md : r%16%4 = r%4 := by omega
      rw [md] at h
      dsimp only
      split_ifs at h ⊢ <;> first | rfl | omega
    · rw [ite_eq_right j]
      rw [ite_eq_right j] at h
      have bound : (r = 1014 → 19 ≤ c) ∧ (r = 1015 → 16 ≤ c) ∧
          (r ≠ 1021 → r ≠ 1019 → 11 ≤ c) := by
        unfold last at h
        split_ifs at h <;> omega
      by_cases a : r = 1014
      · rw [ite_eq_right (show r ≠ 1008 by omega)]
        subst r
        have hc19 := bound.1 rfl
        simp only [show ¬c < 10 by omega,show c ≠ 10 by omega,ite_self,↓reduceIte,show c ≠ 0 by omega,show c ≠ 1 by omega,
          show c ≠ 2 by omega,show ¬ c < 19 by omega]
      by_cases a' : r = 1015
      · subst r
        have hc16 := bound.2.1 rfl
        simp only [show ¬c < 10 by omega,show c ≠ 10 by omega,↓reduceIte,show c ≠ 0 by omega,show c ≠ 1 by omega,
          show ¬ c < 16 by omega]; rfl
      by_cases hc11 : 11 ≤ c
      · simp only [show ¬ c < 10 by omega,show c ≠ 10 by omega,a,a',↓reduceIte,ite_self]
      have rows : r = 1021 ∨ r = 1019 := by omega
      rcases rows with rfl|rfl <;> rfl

theorem rowFacts (u : Free) :
    let r := (finProdFinEquiv u.1).val
    r < 1023 ∧ 27 - width (r/16) (r%16) ≤ (col u).val := by
  intro r
  have e : r = u.1.2.val + 16*u.1.1.val := rfl
  have lastRow : r ≠ 1023 := by
    intro endRow
    have b : u.1.1.val = 63 := by omega
    have j : u.1.2.val = 15 := by omega
    have bad : 0 < width u.1.1 u.1.2 := Nat.zero_lt_of_lt u.2.isLt
    rw [b,j] at bad
    exact Nat.not_lt_zero _ bad
  rw [show r/16 = u.1.1.val by omega,show r%16 = u.1.2.val by omega]
  exact ⟨by omega,Nat.le_add_right _ _⟩

theorem zeroAt (u : Free) :
    coeffWitness (wTraceLog K) (col u) (number.symm (coeff u)) = 0 := by
  obtain ⟨hr,hc⟩ := rowFacts u
  unfold coeffWitness IOP.unpermute coeff
  rw [perm_number_symm,Payment.involution]
  simp only [wTraceLog,Equiv.apply_symm_apply,Nat.ne_of_lt hr,↓reduceIte]
  exact emptyFree K _ _ hr (col u).isLt hc

theorem direction (u v : Free) :
    dir v (col u) (number.symm (coeff u)) = if v = u then 1 else 0 := by
  have ne : number.symm (coeff u) ≠ number.symm 1023 := by
    intro e
    have a := congrArg swapDigits (number.symm.injective e)
    rw [coeff,Payment.involution,show swapDigits 1023 = 1023 from swapDigits_1023] at a
    exact (Nat.ne_of_lt (rowFacts u).1) (congrArg Fin.val a)
  have z : Concrete.unit (col v) 1023 (col u) (number.symm (coeff u)) = 0 := by
    unfold Concrete.unit
    by_cases same : col u = col v
    · rw [same,Pi.single_eq_same,Pi.single_eq_of_ne ne]
    · rw [Pi.single_eq_of_ne same]; rfl
  unfold dir
  simp only [Pi.sub_apply,ite_apply,z,Pi.zero_apply,ite_self,sub_zero]
  by_cases eq : v = u
  · subst v; simp [Concrete.unit]
  rw [ite_eq_right eq]
  unfold Concrete.unit
  by_cases same : col u = col v
  · rw [same,Pi.single_eq_same]
    exact Pi.single_eq_of_ne (fun he =>
      eq (Concrete.independent (Prod.ext same (number.symm.injective he))).symm) _
  · rw [Pi.single_eq_of_ne same]; rfl

theorem overwrite (x : Fin 8246 → M) (u : Free) :
    (freeMap x + coeffWitness (wTraceLog K)) (col u) (number.symm (coeff u)) =
      x (source u) := by
  rw [Pi.add_apply,Pi.add_apply,zeroAt,add_zero]
  simp only [freeMap,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,Pi.smul_apply,smul_eq_mul,direction,mul_ite,mul_one,mul_zero]
  simp

#print axioms zeroAt
#print axioms overwrite
end V2Model.B3.Build

namespace V2Model.B3.Order
set_option maxRecDepth 4096
open V2.Sound V2.ZK5 V2.ZK5.Concrete V2.ZK5.Hybrid.Lazy V2.MultiRho5
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
variable (x : Observer.Expansion)

theorem legacyWords (i : Fin 21353) :
    PrivateDraws.baseWord ((Forest.tapes (layout x)).1 i) =
      Legacy.stream 21353 (Legacy.flat 21353 (Legacy.unpackAll 21353 (Forest.tapes x).1).1) i := by
  simp only [layout,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,Prod.map]
  exact Legacy.wordOrder _ _ _

private theorem via (n : ℕ) (v z : Fin n → PrivateDraws.Pair) (h : z = rolling n v) :
    collect n z = V2.Stopping5.rustRunningTape n (n*2) (by omega) (flattenPairs n v) := by
  rw [h]
  exact running n (n*2) (by omega) (flattenPairs n v)

theorem traceBlocks :
    collect 8246 (fun j => (Forest.tapes (layout x)).2.1 (source (visitOrder.symm j))) =
      V2.Stopping5.rustRunningTape 8246 (8246*2) (by decide)
        (flattenPairs 8246 (Forest.tapes x).2.1) := by
  apply via 8246 (Forest.tapes x).2.1
  funext j
  rw [baseSite,Equiv.apply_symm_apply]

theorem sampledCell (K : IOP.Payment.Digest) (u : Free) :
    (freeMap (X (layout x)) + V2.ZK5.Campaign.Seeded.Online.Wire.Attempted.coeffWitness
      (Build.wTraceLog K)) (col u) (IOP.Payment.number.symm (coeff u)) =
    (PrivateDraws.baseWord (rolling 8246 (Forest.tapes x).2.1 (visitOrder u))).getD 0 := by
  rw [Build.overwrite,X,baseSite]

#print axioms legacyWords
#print axioms traceBlocks
#print axioms sampledCell
end V2Model.B3.Order
