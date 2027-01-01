import poolswap.CratePool
import P6.Parameters
import funds.BoundedCollision

/-!
# Mathematical Equivalence: `solmath-fields` Poseidon2 and Aspis `Poseidon24Ref`

Proves exact symbolic equality between `AspisV2Pool.solmath_fields.Correct.permutation`
(the mathematical width-24 Poseidon2 specification over `ZMod (2^31 - 1)` in
`crates/solmath-fields/proofs/lean/Poseidon.lean`) and the Aspis Pool reference
permutation (`extLinear24`, `intLinear24`, `extRc24`, `intRc24`, `permute24` in
`docs/v2-128/funds11/Poseidon24Ref.lean`):

- Same field modulus `p = 2^31 - 1 = 2147483647` (`F = M24 = ZMod p`).
- Same S-box `x ↦ x^5`.
- Same external linear layer (6 blocks of `[2,3,1,1; 1,2,3,1; 1,1,2,3; 3,1,1,2]`
  followed by adding each of the 4 column sums).
- Same internal linear layer (`J + diag(-2, 2^0, 2^1, ..., 2^22)`).
- Same round counts (`R_F = 4 + 4 = 8` full rounds, `R_P = 22` partial rounds)
  and identical round constants (`INITIAL`/`FINAL` vs `P6.Parameters.fullConstants`,
  `INTERNAL` vs `P6.Parameters.partialConstants`).

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.PoolSwap.PoseidonEquivPool

open Aeneas Aeneas.Std
open V2.Funds.BoundedCollision
open AspisV2Pool.solmath_fields.Correct

/-- Exact 24-lane state over `M24 := ZMod (2^31 - 1)`. -/
abbrev State24 := Fin 24 → M24

/-- Aspis reference external linear layer (identical definition to
`V2.Funds11.Poseidon24Ref.extLinear24`). -/
def extLinear24 (z : State24) : State24 :=
  let mixed : Fin 24 → M24 := fun i =>
    let j := 4 * (i.val / 4)
    let a := z ⟨j, by omega⟩
    let b := z ⟨j + 1, by omega⟩
    let c := z ⟨j + 2, by omega⟩
    let d := z ⟨j + 3, by omega⟩
    match i.val % 4 with
    | 0 => 2 * a + 3 * b + c + d
    | 1 => a + 2 * b + 3 * c + d
    | 2 => a + b + 2 * c + 3 * d
    | _ => 3 * a + b + c + 2 * d
  fun i => mixed i + ∑ g : Fin 6, mixed ⟨4 * g.val + i.val % 4, by omega⟩

/-- Aspis reference internal linear layer (identical definition to
`V2.Funds11.Poseidon24Ref.intLinear24`). -/
def intLinear24 (z : State24) : State24 :=
  let s : M24 := ∑ j : Fin 24, z j
  fun i => if i.val = 0 then s - 2 * z ⟨0, by decide⟩ else s + (2 : M24) ^ (i.val - 1) * z i

/-- Aspis external round constants from `P6/Parameters.lean` cast into `M24`. -/
def extRc24 (r : Nat) (i : Fin 24) : M24 :=
  (((V2.Sound.IOP.Payment.fullConstants[r]?.getD [])[i.val]?.getD 0 : Nat) : M24)

/-- Aspis internal round constants from `P6/Parameters.lean` cast into `M24`. -/
def intRc24 (r : Nat) : M24 :=
  ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : M24)

def fullRound24 (rc : Fin 24 → M24) (z : State24) : State24 :=
  extLinear24 (fun i => (z i + rc i) ^ 5)

def internalRound24 (rc : M24) (z : State24) : State24 :=
  intLinear24 (fun i => if i.val = 0 then (z i + rc) ^ 5 else z i)

def applyFullRounds24 (start : Nat) : Nat → State24 → State24
  | 0, z => z
  | n + 1, z => applyFullRounds24 (start + 1) n (fullRound24 (extRc24 start) z)

def applyInternalRounds24 (start : Nat) : Nat → State24 → State24
  | 0, z => z
  | n + 1, z => applyInternalRounds24 (start + 1) n (internalRound24 (intRc24 start) z)

/-- Aspis reference 30-round width-24 Poseidon2 permutation (identical definition to
`V2.Funds11.Poseidon24Ref.permute24`). -/
def permute24 (z : State24) : State24 :=
  let z0 := extLinear24 z
  let z1 := applyFullRounds24 0 4 z0
  let z2 := applyInternalRounds24 0 22 z1
  applyFullRounds24 4 4 z2

theorem p_eq_P24 : AspisV2Pool.solmath_fields.Correct.p = P24 := rfl

/-! ## 1. Round-constant table equalities -/

private theorem initialC_nat_eq :
    ∀ (r : Fin 4) (i : Fin 24),
      con (AspisV2Pool.solmath_fields.poseidon2.INITIAL.val.getD r.val (Array.repeat 24#usize 0#u32)) i.val =
        (V2.Sound.IOP.Payment.fullConstants[r.val]?.getD [])[i.val]?.getD 0 := by
  unfold con AspisV2Pool.solmath_fields.poseidon2.INITIAL V2.Sound.IOP.Payment.fullConstants
  decide

private theorem finalC_nat_eq :
    ∀ (r : Fin 4) (i : Fin 24),
      con (AspisV2Pool.solmath_fields.poseidon2.FINAL.val.getD r.val (Array.repeat 24#usize 0#u32)) i.val =
        (V2.Sound.IOP.Payment.fullConstants[4 + r.val]?.getD [])[i.val]?.getD 0 := by
  unfold con AspisV2Pool.solmath_fields.poseidon2.FINAL V2.Sound.IOP.Payment.fullConstants
  decide

private theorem internalC_nat_eq :
    ∀ (r : Fin 22),
      (AspisV2Pool.solmath_fields.poseidon2.INTERNAL.val.getD r.val 0#u32).val =
        V2.Sound.IOP.Payment.partialConstants[r.val]?.getD 0 := by
  unfold AspisV2Pool.solmath_fields.poseidon2.INTERNAL V2.Sound.IOP.Payment.partialConstants
  decide

theorem initialC_eq_extRc24 (r : Nat) (hr : r < 4) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.initialC r i.val = extRc24 r i := by
  unfold AspisV2Pool.solmath_fields.Correct.initialC extRc24
  rw [initialC_nat_eq ⟨r, hr⟩ i]

theorem finalC_eq_extRc24 (r : Nat) (hr : r < 4) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.finalC r i.val = extRc24 (4 + r) i := by
  unfold AspisV2Pool.solmath_fields.Correct.finalC extRc24
  rw [finalC_nat_eq ⟨r, hr⟩ i]

theorem internalC_eq_intRc24 (r : Nat) (hr : r < 22) :
    AspisV2Pool.solmath_fields.Correct.internalC r = intRc24 r := by
  unfold AspisV2Pool.solmath_fields.Correct.internalC intRc24
  rw [internalC_nat_eq ⟨r, hr⟩]

/-! ## 2. Linear layers and single rounds -/

theorem blockN_eq_mixed (z : ℕ → M24) (w : State24) (hz : ∀ i : Fin 24, z i.val = w i) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.blockN z i.val =
      (let j := 4 * (i.val / 4)
       let a := w ⟨j, by omega⟩
       let b := w ⟨j + 1, by omega⟩
       let c := w ⟨j + 2, by omega⟩
       let d := w ⟨j + 3, by omega⟩
       match i.val % 4 with
       | 0 => 2 * a + 3 * b + c + d
       | 1 => a + 2 * b + 3 * c + d
       | 2 => a + b + 2 * c + 3 * d
       | _ => 3 * a + b + c + 2 * d) := by
  unfold AspisV2Pool.solmath_fields.Correct.blockN
  dsimp only
  have ha := hz ⟨4 * (i.val / 4), by omega⟩
  have hb := hz ⟨4 * (i.val / 4) + 1, by omega⟩
  have hc := hz ⟨4 * (i.val / 4) + 2, by omega⟩
  have hd := hz ⟨4 * (i.val / 4) + 3, by omega⟩
  dsimp only at ha hb hc hd
  rw [ha, hb, hc, hd]
  have hmod : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : i.val % 4 <;> simp

theorem externalLayer_eq_extLinear24 (z : ℕ → M24) (w : State24)
    (hz : ∀ i : Fin 24, z i.val = w i) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.externalLayer z i.val = extLinear24 w i := by
  let mixed : Fin 24 → M24 := fun k =>
    let j := 4 * (k.val / 4)
    let a := w ⟨j, by omega⟩
    let b := w ⟨j + 1, by omega⟩
    let c := w ⟨j + 2, by omega⟩
    let d := w ⟨j + 3, by omega⟩
    match k.val % 4 with
    | 0 => 2 * a + 3 * b + c + d
    | 1 => a + 2 * b + 3 * c + d
    | 2 => a + b + 2 * c + 3 * d
    | _ => 3 * a + b + c + 2 * d
  have hB : ∀ k : Fin 24, AspisV2Pool.solmath_fields.Correct.blockN z k.val = mixed k :=
    fun k => blockN_eq_mixed z w hz k
  change AspisV2Pool.solmath_fields.Correct.blockN z i.val +
      (AspisV2Pool.solmath_fields.Correct.blockN z (i.val % 4) +
       AspisV2Pool.solmath_fields.Correct.blockN z (i.val % 4 + 4) +
       AspisV2Pool.solmath_fields.Correct.blockN z (i.val % 4 + 8) +
       AspisV2Pool.solmath_fields.Correct.blockN z (i.val % 4 + 12) +
       AspisV2Pool.solmath_fields.Correct.blockN z (i.val % 4 + 16) +
       AspisV2Pool.solmath_fields.Correct.blockN z (i.val % 4 + 20)) =
    mixed i + ∑ g : Fin 6, mixed ⟨4 * g.val + i.val % 4, by omega⟩
  rw [Fin.sum_univ_six]
  have e0 : (⟨4 * (0 : Fin 6).val + i.val % 4, by omega⟩ : Fin 24) = ⟨i.val % 4, by omega⟩ :=
    Fin.ext (by simp)
  have e1 : (⟨4 * (1 : Fin 6).val + i.val % 4, by omega⟩ : Fin 24) = ⟨i.val % 4 + 4, by omega⟩ :=
    Fin.ext (by show 4 * 1 + i.val % 4 = i.val % 4 + 4; omega)
  have e2 : (⟨4 * (2 : Fin 6).val + i.val % 4, by omega⟩ : Fin 24) = ⟨i.val % 4 + 8, by omega⟩ :=
    Fin.ext (by show 4 * 2 + i.val % 4 = i.val % 4 + 8; omega)
  have e3 : (⟨4 * (3 : Fin 6).val + i.val % 4, by omega⟩ : Fin 24) = ⟨i.val % 4 + 12, by omega⟩ :=
    Fin.ext (by show 4 * 3 + i.val % 4 = i.val % 4 + 12; omega)
  have e4 : (⟨4 * (4 : Fin 6).val + i.val % 4, by omega⟩ : Fin 24) = ⟨i.val % 4 + 16, by omega⟩ :=
    Fin.ext (by show 4 * 4 + i.val % 4 = i.val % 4 + 16; omega)
  have e5 : (⟨4 * (5 : Fin 6).val + i.val % 4, by omega⟩ : Fin 24) = ⟨i.val % 4 + 20, by omega⟩ :=
    Fin.ext (by show 4 * 5 + i.val % 4 = i.val % 4 + 20; omega)
  rw [e0, e1, e2, e3, e4, e5,
      hB i, hB ⟨i.val % 4, by omega⟩, hB ⟨i.val % 4 + 4, by omega⟩,
      hB ⟨i.val % 4 + 8, by omega⟩, hB ⟨i.val % 4 + 12, by omega⟩,
      hB ⟨i.val % 4 + 16, by omega⟩, hB ⟨i.val % 4 + 20, by omega⟩]

theorem internalLayer_eq_intLinear24 (z : ℕ → M24) (w : State24)
    (hz : ∀ i : Fin 24, z i.val = w i) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.internalLayer z i.val = intLinear24 w i := by
  unfold AspisV2Pool.solmath_fields.Correct.internalLayer intLinear24
  have hSum : ∑ j ∈ Finset.range 24, z j = ∑ j : Fin 24, w j := by
    rw [← Fin.sum_univ_eq_sum_range z 24]
    exact Finset.sum_congr rfl fun j _ => hz j
  rw [hSum]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    have h0 : z 0 = w ⟨0, by decide⟩ := hz ⟨0, by decide⟩
    rw [h0]
    ring
  · simp only [hi, ↓reduceIte]
    rw [hz i]

theorem fullRound_eq_fullRound24 (rc1 : ℕ → M24) (rc2 : Fin 24 → M24)
    (hrc : ∀ i : Fin 24, rc1 i.val = rc2 i)
    (z : ℕ → M24) (w : State24) (hz : ∀ i : Fin 24, z i.val = w i) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.fullRound rc1 z i.val = fullRound24 rc2 w i := by
  unfold AspisV2Pool.solmath_fields.Correct.fullRound fullRound24
  exact externalLayer_eq_extLinear24 _ _ (fun j => by rw [hz j, hrc j]) i

theorem partialRound_eq_internalRound24 (rc1 rc2 : M24) (hrc : rc1 = rc2)
    (z : ℕ → M24) (w : State24) (hz : ∀ i : Fin 24, z i.val = w i) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.partialRound rc1 z i.val = internalRound24 rc2 w i := by
  unfold AspisV2Pool.solmath_fields.Correct.partialRound internalRound24
  refine internalLayer_eq_intLinear24 _ _ (fun j => ?_) i
  by_cases hj : j.val = 0
  · have hj0 : j = ⟨0, by decide⟩ := Fin.ext hj
    subst hj0
    simp only [↓reduceIte, hrc, hz ⟨0, by decide⟩]
  · simp only [hj, ↓reduceIte, hz j]

/-! ## 3. Round-loop equalities and full permutation equivalence -/

private theorem applyFullRounds24_succ_right (start n : Nat) (w : State24) :
    applyFullRounds24 start (n + 1) w =
      fullRound24 (extRc24 (start + n)) (applyFullRounds24 start n w) := by
  induction n generalizing start w with
  | zero => simp [applyFullRounds24]
  | succ n ih =>
    change applyFullRounds24 (start + 1) (n + 1) (fullRound24 (extRc24 start) w) =
      fullRound24 (extRc24 (start + (n + 1)))
        (applyFullRounds24 (start + 1) n (fullRound24 (extRc24 start) w))
    rw [ih (start + 1) (fullRound24 (extRc24 start) w)]
    rw [show start + 1 + n = start + (n + 1) by omega]

private theorem applyInternalRounds24_succ_right (start n : Nat) (w : State24) :
    applyInternalRounds24 start (n + 1) w =
      internalRound24 (intRc24 (start + n)) (applyInternalRounds24 start n w) := by
  induction n generalizing start w with
  | zero => simp [applyInternalRounds24]
  | succ n ih =>
    change applyInternalRounds24 (start + 1) (n + 1) (internalRound24 (intRc24 start) w) =
      internalRound24 (intRc24 (start + (n + 1)))
        (applyInternalRounds24 (start + 1) n (internalRound24 (intRc24 start) w))
    rw [ih (start + 1) (internalRound24 (intRc24 start) w)]
    rw [show start + 1 + n = start + (n + 1) by omega]

theorem rounds_initial_eq (n : Nat) (hn : n ≤ 4) (z : ℕ → M24) (w : State24)
    (hz : ∀ i : Fin 24, z i.val = w i) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.rounds (fun r => AspisV2Pool.solmath_fields.Correct.fullRound (initialC r)) n z i.val =
      applyFullRounds24 0 n w i := by
  induction n generalizing i with
  | zero => exact hz i
  | succ n ih =>
    simp only [AspisV2Pool.solmath_fields.Correct.rounds]
    rw [applyFullRounds24_succ_right, Nat.zero_add]
    exact fullRound_eq_fullRound24 (initialC n) (extRc24 n) (initialC_eq_extRc24 n (by omega))
      _ _ (fun j => ih (by omega) j) i

theorem rounds_internal_eq (n : Nat) (hn : n ≤ 22) (z : ℕ → M24) (w : State24)
    (hz : ∀ i : Fin 24, z i.val = w i) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.rounds (fun r => AspisV2Pool.solmath_fields.Correct.partialRound (internalC r)) n z i.val =
      applyInternalRounds24 0 n w i := by
  induction n generalizing i with
  | zero => exact hz i
  | succ n ih =>
    simp only [AspisV2Pool.solmath_fields.Correct.rounds]
    rw [applyInternalRounds24_succ_right, Nat.zero_add]
    exact partialRound_eq_internalRound24 (internalC n) (intRc24 n) (internalC_eq_intRc24 n (by omega))
      _ _ (fun j => ih (by omega) j) i

theorem rounds_final_eq (n : Nat) (hn : n ≤ 4) (z : ℕ → M24) (w : State24)
    (hz : ∀ i : Fin 24, z i.val = w i) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.rounds (fun r => AspisV2Pool.solmath_fields.Correct.fullRound (finalC r)) n z i.val =
      applyFullRounds24 4 n w i := by
  induction n generalizing i with
  | zero => exact hz i
  | succ n ih =>
    simp only [AspisV2Pool.solmath_fields.Correct.rounds]
    rw [applyFullRounds24_succ_right]
    exact fullRound_eq_fullRound24 (finalC n) (extRc24 (4 + n)) (finalC_eq_extRc24 n (by omega))
      _ _ (fun j => ih (by omega) j) i

/-- **Exact equivalence between `solmath-fields` and the Aspis Pool Poseidon2-24 specification.**
For every 24-lane state over `ZMod (2^31 - 1)` and every lane `i : Fin 24`,
`AspisV2Pool.solmath_fields.Correct.permutation` equals the Aspis Pool 30-round reference `permute24`. -/
theorem solmath_permutation_eq_permute24 (z : ℕ → M24) (i : Fin 24) :
    AspisV2Pool.solmath_fields.Correct.permutation z i.val = permute24 (fun j : Fin 24 => z j.val) i := by
  unfold AspisV2Pool.solmath_fields.Correct.permutation permute24
  refine rounds_final_eq 4 (le_refl 4) _ _ (fun j => ?_) i
  refine rounds_internal_eq 22 (le_refl 22) _ _ (fun k => ?_) j
  refine rounds_initial_eq 4 (le_refl 4) _ _ (fun l => ?_) k
  exact externalLayer_eq_extLinear24 z (fun m : Fin 24 => z m.val) (fun _ => rfl) l

#print axioms solmath_permutation_eq_permute24

end V2.PoolSwap.PoseidonEquivPool
