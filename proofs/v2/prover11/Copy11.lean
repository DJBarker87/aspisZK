import Prefix11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange V2.Prover7 V2.ProverRefine4 V2.ProverRefine5
open V2.Prover7.Withdrawal (recovered statement)
open aspis_statement.pool_v1.f5w24_trace
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

open V2.Helper3 V2.ZK3.P15
attribute [local irreducible] recovered statement clean witness rustActiveRow rustHelperOne

abbrev input := witness (clean recovered)
abbrev unmasked := Payment.base (realTrace input 0 0)
def Lanes := ∀ r j, Payment.Pin3.lanes statement unmasked r j = 0
def Links := ∀ i, Payment.Pin3.difference statement unmasked i = 0

variable {a : SumIn} {ms : List M}

theorem active (h : AtSum a ms) (k : Fin 213) :
    let z := copyCoins (wideOf a)
    fromCols a.cols 27 (rustActiveRow k) = rustHelperOne statement unmasked z.1 k ∧
    fromCols a.cols 28 (rustActiveRow k) = rustHelperOne statement unmasked z.2 k := by
  obtain ⟨_,_,hh,_⟩ := h
  have l := hh ⟨k.val,by omega⟩
  have r := hh ⟨k.val+213,by omega⟩
  dsimp only [rustActOf] at l r
  simp only [dite_eq_left k.isLt] at l
  have big : ¬ k.val+213 < 213 := by omega
  simp only [dite_eq_right big] at r
  simp only [Nat.add_sub_cancel,Fin.eta] at l r
  exact ⟨l,r⟩

theorem copy_lanes (h : AtSum a ms) (i : IOP.Row) (j : Fin 33) (hj : 31 ≤ j.val) :
    Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0 := by
  have hb := h.2.2.2.2.2.1
  rw [Payment.Pin3.rows,dite_eq_right (Nat.not_lt.mpr hj)]
  simp only [Payment.Pin3.maskAt]
  by_cases off : V2.ZK3.Concrete.inactive (Payment.number i).val = true
  · rw [ite_eq_left off]
  rw [ite_eq_right off,hb]
  obtain ⟨k,hk⟩ := rustActiveIdx_surj (Payment.number i) (Bool.eq_false_iff.mpr off)
  have eq : i = rustActiveRow k := by
    unfold rustActiveRow
    rw [hk,Equiv.symm_apply_apply]
  rw [eq]
  unfold masked
  split
  · rw [realTrace_copyLane_indep statement input _ _ 0,(active h k).1]
    exact rustHelperOne_copyLane statement unmasked (copyCoins (wideOf a)).1 k
  · rw [realTrace_copyLane_indep statement input _ _ 0,(active h k).2]
    exact rustHelperOne_copyLane statement unmasked (copyCoins (wideOf a)).2 k

theorem rows_iff (h : AtSum a ms) :
    (∀ i j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0) ↔
      Lanes := by
  have hb := h.2.2.2.2.2.1
  have first (i : IOP.Row) (j : Fin 33) (hj : j.val < 31) :
      Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j =
      Payment.Pin3.lanes statement unmasked (Payment.perm.symm i) ⟨j.val,hj⟩ := by
    rw [Payment.Pin3.rows,dite_eq_left hj,hb]
    exact realTrace_lanes_indep statement input _ _ 0 _ _
  constructor
  · intro all i j
    have z := all (Payment.perm i) ⟨j.val,by omega⟩
    rw [first _ _ j.isLt,Payment.perm.symm_apply_apply] at z
    exact z
  · intro lanes i j
    by_cases hj : j.val < 31
    · rw [first i j hj]; exact lanes _ _
    exact copy_lanes h i j (by omega)

#print axioms active
#print axioms copy_lanes
#print axioms rows_iff
end
end V2.Prover11
