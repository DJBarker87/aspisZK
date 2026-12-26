import Priv.P13.Scan
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace TrialHash
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

theorem earliestLe {n : ℕ} (p : Fin (n+1) → Prop) (j : Fin (n+1)) (yes : p j) :
    earliest p ≤ j := by
  have h : j ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
  simp only [earliest,dif_pos (show (Finset.univ.filter p).Nonempty from ⟨j,h⟩)]
  exact Finset.min'_le _ _ h

theorem past {n : ℕ} (p q : Fin (n+1) → Prop) (j : Fin (n+1))
    (sub : ∀ k < j, p k → q k) (a : j ≤ earliest q) : j ≤ earliest p := by
  by_contra! lt
  exact (not_lt.mpr (a.trans (earliestLe q _ (sub _ lt (stoppedEarly p j lt))))) lt

def scanned (x : Prefix) (k : Fin 8) :=
  21 ≤ ((Finset.univ.filter (fun i : Fin 64 => i.val < 8*k.val+7)).image
    (challenges x).1.2).card

def agreeTo (x y : Prefix) (m : ℕ) := ∀ k : Fin 245, k.val < m → x k = y k
theorem scanPast (x y : Prefix) (j : Fin 8) (same : agreeTo x y (205+2*j.val))
    (a : j ≤ earliest (scanned y)) : j ≤ earliest (scanned x) := by
  refine past _ _ _ ?_ a
  intro k hk h
  unfold scanned at *
  have eq : (Finset.univ.filter (fun i : Fin 64 => i.val < 8*k.val+7)).image
        (challenges x).1.2 = (Finset.univ.filter (fun i : Fin 64 => i.val < 8*k.val+7)).image
        (challenges y).1.2 := by
    apply Finset.image_congr
    intro i hi
    have lt := (Finset.mem_filter.mp hi).2
    apply wordEq
    apply same
    change 205 + 2*(i.val/8) < 205+2*j.val
    omega
  rw [← eq]; exact h

variable (e : Fin orderF ≃ F)
def trigger (x : Prefix) (j : Fin 3) (k : Fin 16) :=
  reduce e (x (number (.inl (j,k)))) ∉ Record.excluded

def enabled (x : Prefix) (m : ℕ) :=
  (∀ j : Fin 3, 99+16*j.val ≤ m → ∃ k, trigger e x j k) ∧
  (131 ≤ m → circles e (challenges x).1.1 ≠ none)

theorem tripleEq (x y : Prefix) (h : agreeTo x y 131) :
    (challenges x).1.1 = (challenges y).1.1 := by
  funext j k
  exact h (number (.inl (j,k))) (by simp only [number]; omega)

theorem enabledPast (x y : Prefix) (m n : ℕ) (le : m ≤ n) (h : agreeTo x y m)
    (a : enabled e y n) : enabled e x m := by
  constructor
  · intro j hj
    obtain ⟨k,hk⟩ := a.1 j (by omega)
    exact ⟨k,by unfold trigger; rw [h _ (by simp only [number]; omega)]; exact hk⟩
  · intro hi
    rw [tripleEq x y (fun k hk => h k (by omega))]
    exact a.2 (by omega)

def openSlot (x : Prefix) (m : ℕ) := operation (stops e x) m ≠ Op.skip

theorem alwaysOpen (s : Stops) (m : ℕ) (out : ¬(83 ≤ m ∧ m < 131))
    (scan : ¬(205 ≤ m ∧ m < 221)) : operation s m ≠ .skip := by
  have tripleOK (j r) : tripleAt j r ≠ .skip := by unfold tripleAt; split_ifs <;> exact nofun
  have foldOK (j r) : foldAt j r ≠ .skip := by unfold foldAt; split_ifs <;> exact nofun
  rw [operation]
  by_cases a : m ≤ 82
  · by_cases h : m = 0
    · rw [if_pos h]; exact nofun
    rw [if_neg h]
    by_cases h' : m < 82
    · rw [if_pos h']; apply tripleOK
    rw [if_neg h',if_pos (show m = 82 by omega)]; exact nofun
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),dif_neg (by omega)]
  by_cases z0 : m = 131
  · rw [if_pos z0]; exact nofun
  rw [if_neg z0]
  by_cases z1 : m = 132
  · rw [if_pos z1]; exact nofun
  rw [if_neg z1]
  by_cases z2 : m = 133
  · rw [if_pos z2]; exact nofun
  rw [if_neg z2]
  by_cases z3 : m < 192
  · rw [if_pos z3]; exact nofun
  rw [if_neg z3]
  by_cases z4 : m = 192
  · rw [if_pos z4]; exact nofun
  rw [if_neg z4]
  by_cases z5 : m < 196
  · rw [if_pos z5]; apply tripleOK
  rw [if_neg z5]
  by_cases z6 : m < 200
  · rw [if_pos z6]; apply foldOK
  rw [if_neg z6]
  by_cases z7 : m < 204
  · rw [if_pos z7]; apply foldOK
  rw [if_neg z7]
  by_cases z8 : m = 204
  · rw [if_pos z8]; exact nofun
  rw [if_neg z8]
  rw [if_neg (show ¬ m < 221 by omega)]
  split <;> apply tripleOK

theorem openPast (x y : Prefix) (m : ℕ) (h : agreeTo x y m)
    (a : openSlot e y m) : openSlot e x m := by
  by_cases out : 83 ≤ m ∧ m < 131
  · let j : Fin 3 := ⟨(m-83)/16,by omega⟩
    let k : Fin 16 := ⟨(m-83)%16,by omega⟩
    have eq : m = (number (.inl (j,k))).val := by simp only [number,j,k]; omega
    unfold openSlot at *
    rw [eq,(squeezeSlots _ j k 0).1] at a ⊢
    have le : k ≤ (stops e y).outside j := by
      split at a
      · assumption
      · contradiction
    have good : k ≤ (stops e x).outside j := by
      refine past (trigger e x j) (trigger e y j) k ?_ le
      intro u hu
      unfold trigger
      have lt : u.val < (m-83)%16 := hu
      rw [h _ (by simp only [number,j]; omega)]
      exact id
    rw [if_pos (Fin.le_def.mp good)]; exact nofun
  by_cases scan : 205 ≤ m ∧ m < 221
  · let j : Fin 8 := ⟨(m-205)/2,by omega⟩
    have op (s : Stops) : operation s m =
        if j.val ≤ s.scan.val then .readAt [if m%2 = 1 then 1 else 2] else .skip := by
      simp (disch := omega) only [operation,if_neg,dif_neg,if_pos,j]
    unfold openSlot at *
    rw [op] at a ⊢
    have le : j ≤ (stops e y).scan := by split at a <;> first | assumption | contradiction
    have good : j ≤ (stops e x).scan :=
      scanPast _ _ _ (fun k hk => h k (by simp only [j] at hk; omega)) le
    rw [if_pos (Fin.le_def.mp good)]; exact nofun
  exact alwaysOpen _ m out scan
#print axioms alwaysOpen
#print axioms earliestLe
#print axioms past
#print axioms scanPast
#print axioms tripleEq
#print axioms enabledPast
#print axioms openPast
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
