import AspisRefusalGuard3G35
import AspisRefusalPackedGenericG36
import AspisRefusalPackedLUCoreG36
import AspisRefusalGuard3LU0G36
import AspisRefusalGuard3LU1G36
import AspisRefusalGuard3LU2G36
import AspisRefusalGuard3LU3G36
import AspisRefusalGuard3LU4G36
import AspisRefusalGuard3LU5G36
import AspisRefusalGuard3LU6G36
import AspisRefusalGuard3LU7G36
import AspisRefusalGuard3EvalA0G36
import AspisRefusalGuard3EvalA1G36

/-!
# G36 Guard 4 Closure: Unconditional Concrete Point Witness `hGuard3Wit`

Proves `PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback guard3A0))`
in the Lean 4 kernel (zero `native_decide`, zero `sorry`, default `maxHeartbeats` and `maxRecDepth`),
combining:
1. Packed-Nat evaluation verification (`AspisRefusalGuard3S0..S4G36`, `RWG36`, `EvalA0G36`, `EvalA1G36`)
   certifying that `guard3ARows0 ++ guard3ARows1` matches `coverageColumn (recOfAlpha fallback guard3A0)`
   at all `1272 × 1272` entries.
2. Packed-Nat unpivoted LU verification (`AspisRefusalGuard3UG36`, `LU0..LU7G36`) via
   `scheduledChart_of_packed_LU`.
3. Immediate discharge of `hGuard3Wit` in `AspisG35.Final.real_perAttempt_refusal_bound_of_guard3Wit_and_g4d`,
   yielding `failFrac (Refused fallback badPole) ≤ 97/1000 + pG4d` unconditionally on `earlySearch`.
-/

set_option autoImplicit false

namespace AspisG36.Guard3

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel
open AspisG33.Generic
open AspisG34.Generic AspisG34.Pin3 AspisG34.G4a
open AspisG35.QRingGeneric
open AspisG35.Raw112
open AspisG35.Final
open AspisG36.PackedCore
open AspisG36.PackedGeneric
open AspisG36.Guard3Cert
open AspisG36.Guard3EvalCore
open AspisG36.Guard3EvalCert

attribute [local instance] Classical.propDecidable

/-! ## 1. Concrete witness `guard3A0` and `Q4` casting helpers -/

def guard3A0 : Fin 10 → QM31 := fun r => qNatToQM31 (a0Nat r.val)

private theorem natCast_modP (u : ℕ) : ((u % AspisG36.PackedCore.P : ℕ) : M31) = (u : M31) := by
  change ((u % FieldInstance54.P : ℕ) : ZMod FieldInstance54.P) = (u : ZMod FieldInstance54.P)
  exact ZMod.natCast_mod u FieldInstance54.P

private theorem addP_cast' (a b : ℕ) : ((addP a b : ℕ) : M31) = (a : M31) + (b : M31) := by
  unfold addP; rw [natCast_modP, Nat.cast_add]

private theorem subP_cast' (a b : ℕ) : ((subP a b : ℕ) : M31) = (a : M31) - (b : M31) := by
  unfold subP
  rw [natCast_modP, Nat.cast_add]
  have hle : b % AspisG36.PackedCore.P ≤ AspisG36.PackedCore.P :=
    Nat.le_of_lt (Nat.mod_lt b (by decide))
  rw [Nat.cast_sub hle, natCast_modP]
  have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
  rw [hP0, zero_sub, sub_eq_add_neg]

private theorem mulP_cast' (a b : ℕ) : ((mulP a b : ℕ) : M31) = (a : M31) * (b : M31) := by
  unfold mulP; rw [natCast_modP, Nat.cast_mul]

private theorem negP_cast' (a : ℕ) : ((negP a : ℕ) : M31) = -(a : M31) := by
  unfold negP
  rw [natCast_modP]
  have hle : a % AspisG36.PackedCore.P ≤ AspisG36.PackedCore.P :=
    Nat.le_of_lt (Nat.mod_lt a (by decide))
  rw [Nat.cast_sub hle, natCast_modP]
  have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
  rw [hP0, zero_sub]

private theorem powP_cast' (base : ℕ) : ∀ e : ℕ, ((powP base e : ℕ) : M31) = (base : M31) ^ e
  | 0 => by simp [powP]
  | e + 1 => by simp [powP, mulP_cast', powP_cast' base e, pow_succ]

/-! ## 1b. Range-joining and fast single-pass LU soundness helpers -/

private theorem allRangeAux_of_forall : ∀ (fuel : ℕ) (p : ℕ → Bool) (lo len : ℕ),
    len ≤ 2 ^ fuel → (∀ i, lo ≤ i → i < lo + len → p i = true) → allRangeAux (fuel + 1) p lo len = true
  | _, _, _, 0, _, _ => rfl
  | _, p, lo, 1, _, hp => hp lo (Nat.le_refl _) (by omega)
  | 0, _, _, n + 2, hlen, _ => by simp at hlen
  | fuel + 1, p, lo, n + 2, hlen, hp => by
      simp only [allRangeAux, Bool.and_eq_true]
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      have hhalf1 : (n + 2) / 2 ≤ 2 ^ fuel := by omega
      have hhalf2 : n + 2 - (n + 2) / 2 ≤ 2 ^ fuel := by omega
      constructor
      · exact allRangeAux_of_forall fuel p lo ((n + 2) / 2) hhalf1 (fun i h1 h2 => hp i h1 (by omega))
      · exact allRangeAux_of_forall fuel p (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) hhalf2
          (fun i h1 h2 => hp i (by omega) (by omega))

private theorem allRange_of_forall (p : ℕ → Bool) (lo len : ℕ) (hlen : len ≤ 32768)
    (hp : ∀ i, lo ≤ i → i < lo + len → p i = true) : allRange p lo len = true :=
  allRangeAux_of_forall 15 p lo len (by change len ≤ 32768; exact hlen) hp

private theorem allRange_zero_and_eq {p : ℕ → Bool} {b c : ℕ} (h : b + c ≤ 32768) :
    (allRange p 0 b && allRange p b c) = allRange p 0 (b + c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine allRange_of_forall p 0 (b + c) h fun i _ hi => ?_
    by_cases hlt : i < b
    · exact allRange_spec h1 i (Nat.zero_le _) (by omega)
    · exact allRange_spec h2 i (by omega) (by omega)
  · intro hall
    exact ⟨allRange_of_forall p 0 b (by omega) (fun i h1 h2 => allRange_spec hall i h1 (by omega)),
           allRange_of_forall p b c (by omega) (fun i h1 h2 => allRange_spec hall i (by omega) (by omega))⟩

private theorem allRange_zero_and_right {p : ℕ → Bool} {q : Bool} {b c : ℕ} (h : b + c ≤ 32768) :
    ((q && allRange p 0 b) && allRange p b c) = (q && allRange p 0 (b + c)) := by
  rw [Bool.and_assoc, allRange_zero_and_eq h]

private def lPackToBTree (len lPack : ℕ) : BTree ℕ :=
  .leaf ((List.range len).map (fun k => lSlot lPack k))

private theorem lSlot_eq_mod (x k : ℕ) : lSlot x k = (x / 2 ^ (32 * k)) % 2 ^ 32 := by
  unfold lSlot
  rw [Nat.shiftRight_eq_div_pow]
  have hmask : (4294967295 : ℕ) = 2 ^ 32 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

private theorem lSlot_zero (k : ℕ) : lSlot 0 k = 0 := by
  simp [lSlot_eq_mod]

private theorem lSlot_mod_low (x m j : ℕ) (hj : j < m) :
    lSlot (x % 2 ^ (32 * m)) j = lSlot x j := by
  rw [lSlot_eq_mod, lSlot_eq_mod]
  have hdiv : 2 ^ (32 * j + 32) ∣ 2 ^ (32 * m) := by
    apply Nat.pow_dvd_pow; omega
  have h1 : (x % 2 ^ (32 * m)) % (2 ^ (32 * j) * 2 ^ 32) = x % (2 ^ (32 * j) * 2 ^ 32) := by
    rw [← Nat.pow_add]; exact Nat.mod_mod_of_dvd x hdiv
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h1]

private theorem lSlot_div_high (x m j : ℕ) :
    lSlot (x / 2 ^ (32 * m)) j = lSlot x (m + j) := by
  rw [lSlot_eq_mod, lSlot_eq_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2; ring

private theorem sub_div_mul_eq_mod (x m : ℕ) : x - (x / m) * m = x % m := by
  have h := Nat.div_add_mod x m
  rw [Nat.mul_comm] at h; omega

private theorem checkLPackAux_spec (uShifted : BTree ℕ) :
    ∀ (fuel k len x : ℕ) (ok : Bool) (s : ℕ),
      x < 2 ^ (32 * len) →
      checkLPackAux uShifted fuel k len x = (ok, s) →
      ok = true →
      (∀ j < len, lSlot x j < 2147483648) ∧
      s = ∑ j : Fin len, lSlot x j.val * (uShifted.getD 0 (k + j.val) <<< (80 * (k + j.val)))
  | 0, _, _, _, _, _, _, h, hok => by
      simp [checkLPackAux] at h; rcases h with ⟨rfl, _⟩; cases hok
  | _ + 1, _, 0, _, _, _, _, h, _ => by
      simp [checkLPackAux] at h; rcases h with ⟨_, rfl⟩
      exact ⟨fun j hj => by omega, by simp⟩
  | _ + 1, k, 1, x, ok, s, hx, h, hok => by
      simp only [checkLPackAux] at h
      have hslot0 : lSlot x 0 = x := by
        rw [lSlot_eq_mod]; simp only [Nat.mul_zero, pow_zero, Nat.div_one]
        exact Nat.mod_eq_of_lt (by simpa using hx)
      by_cases hx0 : x = 0
      · subst hx0
        simp at h; rcases h with ⟨_, rfl⟩
        exact ⟨fun j hj => by rw [lSlot_zero]; decide, by simp [lSlot_zero]⟩
      · have hx0b : (x == 0) = false := beq_false_of_ne hx0
        rw [hx0b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : x < 2147483648
        · rw [if_pos hlt] at h
          simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          refine ⟨fun j hj => ?_, ?_⟩
          · have hj0 : j = 0 := by omega
            subst hj0; simpa [hslot0] using hlt
          · simp [hslot0]
        · rw [if_neg hlt] at h
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; cases hok
  | fuel + 1, k, len + 2, x, ok, s, hx, h, hok => by
      simp only [checkLPackAux] at h
      by_cases hx0 : x = 0
      · subst hx0
        simp at h; rcases h with ⟨_, rfl⟩
        exact ⟨fun j hj => by rw [lSlot_zero]; decide, by simp [lSlot_zero]⟩
      · have hx0b : (x == 0) = false := beq_false_of_ne hx0
        rw [hx0b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        set half := (len + 2) / 2
        set hi := x >>> (32 * half)
        set lo := x - (hi <<< (32 * half))
        have hhi_eq : hi = x / 2 ^ (32 * half) := by
          simp only [hi, Nat.shiftRight_eq_div_pow]
        have hlo_eq : lo = x % 2 ^ (32 * half) := by
          simp only [lo, Nat.shiftLeft_eq, hhi_eq]
          exact sub_div_mul_eq_mod x (2 ^ (32 * half))
        have hhi_lt : hi < 2 ^ (32 * (len + 2 - half)) := by
          rw [hhi_eq, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by positivity))]
          rw [← Nat.pow_add]
          have hexp : 32 * (len + 2 - half) + 32 * half = 32 * (len + 2) := by omega
          rw [hexp]; exact hx
        have hlo_lt : lo < 2 ^ (32 * half) := by
          rw [hlo_eq]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
        cases hL : checkLPackAux uShifted fuel k half lo with
        | mk okL sL =>
          rw [hL] at h
          cases okL with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩; cases hok
          | true =>
            simp only [↓reduceIte] at h
            cases hR : checkLPackAux uShifted fuel (k + half) (len + 2 - half) hi with
            | mk okR sR =>
              rw [hR] at h
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ihL := checkLPackAux_spec uShifted fuel k half lo true sL hlo_lt hL rfl
              have ihR := checkLPackAux_spec uShifted fuel (k + half) (len + 2 - half) hi okR sR hhi_lt hR hok
              refine ⟨fun j hj => ?_, ?_⟩
              · by_cases hjm : j < half
                · have := ihL.1 j hjm
                  rwa [hlo_eq, lSlot_mod_low x half j hjm] at this
                · have hjm' : j - half < len + 2 - half := by omega
                  have := ihR.1 (j - half) hjm'
                  rw [hhi_eq, lSlot_div_high x half (j - half)] at this
                  have heq : half + (j - half) = j := by omega
                  rwa [heq] at this
              · rw [ihL.2, ihR.2]
                have hsplit : len + 2 = half + (len + 2 - half) := by omega
                have hcast :
                    (∑ j : Fin (len + 2),
                      lSlot x j.val * (uShifted.getD 0 (k + j.val) <<< (80 * (k + j.val)))) =
                    (∑ j : Fin (half + (len + 2 - half)),
                      lSlot x j.val * (uShifted.getD 0 (k + j.val) <<< (80 * (k + j.val)))) := by
                  refine Fintype.sum_equiv (finCongr hsplit) _ _ fun j => by simp
                rw [hcast, Fin.sum_univ_add]
                congr 1
                · refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [Fin.val_castAdd]
                  rw [hlo_eq, lSlot_mod_low x half j.val j.isLt]
                · refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [Fin.val_natAdd]
                  rw [hhi_eq, lSlot_div_high x half j.val, Nat.add_assoc]

private theorem lPackToBTree_getD (len lPack k : ℕ) (hk : k < len) :
    (lPackToBTree len lPack).getD 0 k = lSlot lPack k := by
  simp only [lPackToBTree, BTree.getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]

private theorem checkLURowPack32_imp_checkLURow {n hi48 i : ℕ} (hi : i + 1 ≤ 32768)
    (uShifted : BTree ℕ) (lPack aP qP : ℕ)
    (h : checkLURowPack32 n hi48 uShifted i lPack aP qP = true) :
    checkLURow n hi48 uShifted i (lPackToBTree (i + 1) lPack) aP qP = true := by
  unfold checkLURowPack32 at h
  by_cases htop : (lPack >>> (32 * i) == 1) = true
  · rw [if_pos htop] at h
    have hdiv1 : lPack / 2 ^ (32 * i) = 1 := by
      have := beq_iff_eq.mp htop
      rwa [Nat.shiftRight_eq_div_pow] at this
    have hlPack_lt : lPack < 2 ^ (32 * (i + 1)) := by
      have hlt2 : lPack < 2 * 2 ^ (32 * i) := by
        have hdm := Nat.div_add_mod lPack (2 ^ (32 * i))
        rw [hdiv1, Nat.mul_one] at hdm
        have hmod := Nat.mod_lt lPack (Nat.pos_of_ne_zero (by positivity : 2 ^ (32 * i) ≠ 0))
        omega
      have h2le : 2 * 2 ^ (32 * i) ≤ 2 ^ (32 * (i + 1)) := by
        calc 2 * 2 ^ (32 * i) = 2 ^ (32 * i + 1) := by rw [pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (32 * (i + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdiag : lSlot lPack i = 1 := by
      rw [lSlot_eq_mod, hdiv1]; decide
    cases haux : checkLPackAux uShifted 12 0 (i + 1) lPack with
    | mk ok s =>
      rw [haux] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hok, hq1⟩, hq2⟩, hs_eq⟩
      have ⟨hbd, hsum⟩ := checkLPackAux_spec uShifted 12 0 (i + 1) lPack ok s hlPack_lt haux hok
      unfold checkLURow
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨?_, ?_⟩, hq1⟩, hq2⟩, ?_⟩
      · rw [lPackToBTree_getD (i + 1) lPack i (by omega), hdiag]; rfl
      · refine allRange_of_forall _ 0 (i + 1) hi fun k _ hk => ?_
        rw [lPackToBTree_getD (i + 1) lPack k (by omega)]
        exact decide_eq_true (hbd k (by omega))
      · have hsr : sumRange (fun k =>
            let v := (lPackToBTree (i + 1) lPack).getD 0 k
            if v == 0 then 0 else v * (uShifted.getD 0 k <<< (80 * k))) 0 (i + 1) = s := by
          rw [sumRange_eq_fin _ 0 (i + 1) (by omega), hsum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Nat.zero_add]
          rw [lPackToBTree_getD (i + 1) lPack j.val j.isLt]
          by_cases hv : lSlot lPack j.val = 0
          · simp [hv]
          · have hvb : (lSlot lPack j.val == 0) = false := beq_false_of_ne hv
            simp [hvb]
        rw [hsr]; exact hs_eq
  · rw [if_neg htop] at h; cases h

private theorem maskAllLit_eq : maskAllLit = maskAllVal := by
  simpa [beq_iff_eq] using maskAllLit_ok

private theorem inactBaseLit_eq (l : ℕ) (hl : l < 4) :
    inactBaseLitTbl.getD l 0 = inactBasePack l := by
  have h := allRange_spec inactBaseLit_ok l (Nat.zero_le _) hl
  simpa [beq_iff_eq] using h

private theorem maskLaneLit_eq (idx : ℕ) (hidx : idx < 12) :
    maskLaneLitTree.getD 0 idx = selectMaskFast 1272 (maskPred (.lane idx)) := by
  have h := allRange_spec maskLaneLit_ok idx (Nat.zero_le _) hidx
  simpa [beq_iff_eq] using h

private theorem maskLaneBit0Lit_eq (k : ℕ) (hk : k < 120) :
    maskLaneBit0LitTree.getD 0 k = selectMaskFast 1272 (maskPred (.laneBit0 (k / 10) (k % 10))) := by
  have hall : allRange maskLB0Pred 0 120 = true := by
    have h := maskLaneBit0Lit_ok
    unfold maskLaneBit0Lit_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
    exact h
  have h := allRange_spec hall k (Nat.zero_le _) hk
  simpa [maskLB0Pred, beq_iff_eq] using h

private theorem maskLaneBit1Lit_eq (k : ℕ) (hk : k < 120) :
    maskLaneBit1LitTree.getD 0 k = selectMaskFast 1272 (maskPred (.laneBit1 (k / 10) (k % 10))) := by
  have hall : allRange maskLB1Pred 0 120 = true := by
    have h := maskLaneBit1Lit_ok
    unfold maskLaneBit1Lit_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
    exact h
  have h := allRange_spec hall k (Nat.zero_le _) hk
  simpa [maskLB1Pred, beq_iff_eq] using h

private theorem lane28Lit_eq (c4 l : ℕ) (h217 : 217 ≤ c4) (h270 : c4 ≤ 270) (hl : l < 4) :
    lane28LitTree.getD 0 ((c4 - 217) * 4 + l) = lane28Pack c4 l := by
  have hall : allRange lane28LitPred 0 216 = true := by
    have h := lane28Lit_ok
    unfold lane28Lit_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
    exact h
  have h := allRange_spec hall ((c4 - 217) * 4 + l) (Nat.zero_le _) (by omega)
  simp only [lane28LitPred, beq_iff_eq] at h
  have hdiv : ((c4 - 217) * 4 + l) / 4 = c4 - 217 := by omega
  have hmod : ((c4 - 217) * 4 + l) % 4 = l := by omega
  rw [hdiv, hmod, show 217 + (c4 - 217) = c4 by omega] at h
  exact h

private theorem getD_map_range (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem maskValFast_eq (m : MaskId) (hm : match m with
    | .lane idx => idx < 12
    | .laneBit0 idx r => idx < 12 ∧ r < 10
    | .laneBit1 idx r => idx < 12 ∧ r < 10
    | _ => True) : maskValFast m = maskVal m := by
  cases m with
  | all => exact maskAllLit_eq
  | t0 | t1 | bit1 _ | bit0 _ | t0Bit1 _ | t1Bit1 _ => rfl
  | lane idx =>
      simp only [maskValFast, maskVal, maskLaneTbl]
      rw [maskLaneLit_eq idx hm, getD_map_range 12 _ idx hm]
  | laneBit0 idx r =>
      rcases hm with ⟨hidx, hr⟩
      simp only [maskValFast, maskVal, maskLaneBit0Tbl]
      have hlt : idx * 10 + r < 120 := by omega
      rw [maskLaneBit0Lit_eq (idx * 10 + r) hlt, getD_map_range 120 _ (idx * 10 + r) hlt]
  | laneBit1 idx r =>
      rcases hm with ⟨hidx, hr⟩
      simp only [maskValFast, maskVal, maskLaneBit1Tbl]
      have hlt : idx * 10 + r < 120 := by omega
      rw [maskLaneBit1Lit_eq (idx * 10 + r) hlt, getD_map_range 120 _ (idx * 10 + r) hlt]

private theorem maskedDotIdFast_eq (ts : List (ℕ × ℕ × MaskId))
    (hts : ∀ t ∈ ts, match t.2.2 with
      | .lane idx => idx < 12
      | .laneBit0 idx r => idx < 12 ∧ r < 10
      | .laneBit1 idx r => idx < 12 ∧ r < 10
      | _ => True) :
    ∀ acc : ℕ, maskedDotIdFast ts acc = maskedDotId ts acc := by
  induction ts with
  | nil => intro acc; rfl
  | cons hd tl ih =>
      intro acc
      rcases hd with ⟨c, x, m⟩
      simp only [maskedDotIdFast, maskedDotId]
      have hm := maskValFast_eq m (hts (c, x, m) (List.mem_cons_self ..))
      rw [hm]
      split_ifs <;> exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht)) _

private theorem chooseFastAux_eq (n : ℕ) :
    ∀ (rem i acc : ℕ), acc = Nat.choose n i → chooseFastAux n rem i acc = Nat.choose n (i + rem)
  | 0, i, acc, h => by simpa [chooseFastAux] using h
  | rem + 1, i, acc, h => by
      subst h
      unfold chooseFastAux
      have hstep : Nat.choose n i * (n - i) / (i + 1) = Nat.choose n (i + 1) := by
        have hmul := Nat.choose_succ_right_eq n i
        rw [Nat.mul_comm (Nat.choose n (i + 1)) (i + 1)] at hmul
        rw [← hmul, Nat.mul_div_right _ (Nat.succ_pos i)]
      rw [hstep, chooseFastAux_eq n rem (i + 1) (Nat.choose n (i + 1)) rfl]
      congr 1; omega

private theorem chooseNat_eq_choose' : ∀ n k : ℕ, chooseNat n k = Nat.choose n k
  | _, 0 => by simp [chooseNat]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
      simp only [chooseNat, Nat.choose_succ_succ, chooseNat_eq_choose' n k, chooseNat_eq_choose' n (k + 1)]

private theorem chooseFast_eq_chooseNat (n k : ℕ) : chooseFast n k = chooseNat n k := by
  rw [chooseNat_eq_choose']
  unfold chooseFast
  by_cases h : n < k
  · rw [ite_eq_left h, Nat.choose_eq_zero_of_lt h]
  · rw [ite_eq_right h, chooseFastAux_eq n k 0 1 (Nat.choose_zero_right n).symm, Nat.zero_add]

private theorem maskedDotId_shift (ts : List (ℕ × ℕ × MaskId)) :
    ∀ acc : ℕ, maskedDotId ts acc = acc + maskedDotId ts 0 := by
  induction ts with
  | nil => intro acc; simp [maskedDotId]
  | cons hd tl ih =>
      intro acc
      rcases hd with ⟨c, x, m⟩
      simp only [maskedDotId]
      split_ifs
      · exact ih acc
      · rw [ih, ih (0 + _), Nat.zero_add, Nat.add_assoc]

private theorem maskedDotId_append (xs ys : List (ℕ × ℕ × MaskId)) (acc : ℕ) :
    maskedDotId (xs ++ ys) acc = maskedDotId ys (maskedDotId xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, x, m⟩
      simp only [List.cons_append, maskedDotId]
      split_ifs <;> exact ih _

private theorem maskedDotId_flatMap {α : Type} (f : α → List (ℕ × ℕ × MaskId)) :
    ∀ (xs : List α), maskedDotId (xs.flatMap f) 0 = (xs.map fun a => maskedDotId (f a) 0).sum
  | [] => rfl
  | a :: tl => by
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [maskedDotId_append, maskedDotId_shift, maskedDotId_flatMap f tl]

private theorem list_sum_map_range (f : ℕ → ℕ) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ i : Fin n, f i.val
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        list_sum_map_range f n, Fin.sum_univ_castSucc]
      rfl

private theorem qm31_ext_limb {x y : QM31} (h : ∀ l : Fin 4, limb x l = limb y l) : x = y := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [limb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp_all

private theorem q4One_cast : qNatToQM31 q4One = 1 := rfl
private theorem q4Zero_cast : qNatToQM31 q4Zero = 0 := rfl

private theorem q4Add_cast (x y : Q4) :
    qNatToQM31 (q4Add x y) = qNatToQM31 x + qNatToQM31 y :=
  qNat_add_cast x y

private theorem q4Sub_cast (x y : Q4) :
    qNatToQM31 (q4Sub x y) = qNatToQM31 x - qNatToQM31 y :=
  qNat_sub_cast x y

private theorem q4Neg_cast (x : Q4) :
    qNatToQM31 (q4Neg x) = -qNatToQM31 x := by
  apply qm31_ext_limb; intro l
  fin_cases l <;> simp [qNatToQM31, q4Neg, limb, negP_cast']

private theorem q4Scale_cast (c : ℕ) (x : Q4) :
    qNatToQM31 (q4Scale c x) = (c : QM31) * qNatToQM31 x := by
  apply qm31_ext_limb; intro l
  have hc : (c : QM31) = qNatToQM31 (c, 0, 0, 0) := by
    apply qm31_ext_limb; intro k
    fin_cases k <;> simp [qNatToQM31, limb]
  rw [hc, ← qNat_mul_cast]
  fin_cases l <;> simp [qNatToQM31, q4Scale, mulP_cast', addP_cast', subP_cast', limb]

private theorem q4Mul_cast (x y : Q4) :
    qNatToQM31 (q4Mul x y) = qNatToQM31 x * qNatToQM31 y :=
  qNat_mul_cast x y

private theorem q4Pow_cast (x : Q4) : ∀ e : ℕ, qNatToQM31 (q4Pow x e) = qNatToQM31 x ^ e
  | 0 => by simp [q4Pow, q4One_cast]
  | e + 1 => by simp [q4Pow, q4Mul_cast, q4Pow_cast x e, pow_succ]

private theorem q4Limb_cast (x : Q4) (l : Fin 4) :
    ((q4Limb x l.val : ℕ) : M31) = limb (qNatToQM31 x) l := by
  fin_cases l <;> rfl

private theorem q4MulFast_eq (x y : Q4) : q4MulFast x y = q4Mul x y := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩; rfl

private def q4LtP (x : Q4) : Prop :=
  x.1 < AspisG36.PackedCore.P ∧ x.2.1 < AspisG36.PackedCore.P ∧
  x.2.2.1 < AspisG36.PackedCore.P ∧ x.2.2.2 < AspisG36.PackedCore.P

private theorem q4One_ltP : q4LtP q4One := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private theorem q4Mul_ltP (x y : Q4) : q4LtP (q4Mul x y) :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
   Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem q4Pow_ltP (x : Q4) : ∀ n : ℕ, q4LtP (q4Pow x n)
  | 0 => q4One_ltP
  | n + 1 => q4Mul_ltP _ _

private theorem q4PowBinAux_ltP : ∀ (fuel : ℕ) (x : Q4) (n : ℕ), q4LtP (q4PowBinAux fuel x n)
  | 0, _, _ => q4One_ltP
  | _ + 1, _, 0 => q4One_ltP
  | _ + 1, x, 1 => by simp only [q4PowBinAux, q4MulFast_eq]; exact q4Mul_ltP _ _
  | fuel + 1, x, n + 2 => by
      simp only [q4PowBinAux, q4MulFast_eq]
      split_ifs <;> exact q4Mul_ltP _ _

private theorem q4PowBinAux_cast :
    ∀ (fuel : ℕ) (x : Q4) (n : ℕ), n < 2 ^ fuel →
      qNatToQM31 (q4PowBinAux fuel x n) = qNatToQM31 x ^ n
  | 0, x, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0; simp [q4PowBinAux, q4One_cast]
  | _ + 1, x, 0, _ => by simp [q4PowBinAux, q4One_cast]
  | _ + 1, x, 1, _ => by simp [q4PowBinAux, q4MulFast_eq, q4Mul_cast, q4One_cast]
  | fuel + 1, x, n + 2, hn => by
      have hhalf : (n + 2) / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have ih := q4PowBinAux_cast fuel x ((n + 2) / 2) hhalf
      simp only [q4PowBinAux, q4MulFast_eq]
      split_ifs with he
      · have hmod : (n + 2) % 2 = 0 := by simpa using he
        rw [q4Mul_cast, ih, ← pow_add]
        congr 1; omega
      · have hmod : (n + 2) % 2 = 1 := by
          have hne : (n + 2) % 2 ≠ 0 := by simpa using he
          omega
        rw [q4Mul_cast, q4Mul_cast, ih, ← pow_add, ← pow_succ]
        congr 1; omega

private theorem q4_eq_of_cast_eq {x y : Q4} (hx : q4LtP x) (hy : q4LtP y)
    (h : qNatToQM31 x = qNatToQM31 y) : x = y := by
  have hlimb : ∀ l : Fin 4, q4Limb x l.val = q4Limb y l.val := fun l => by
    have hcast : ((q4Limb x l.val : ℕ) : M31) = ((q4Limb y l.val : ℕ) : M31) := by
      rw [q4Limb_cast, q4Limb_cast, h]
    have hx' : q4Limb x l.val < FieldInstance54.P := by
      fin_cases l <;> simp [q4Limb] <;> [exact hx.1; exact hx.2.1; exact hx.2.2.1; exact hx.2.2.2]
    have hy' : q4Limb y l.val < FieldInstance54.P := by
      fin_cases l <;> simp [q4Limb] <;> [exact hy.1; exact hy.2.1; exact hy.2.2.1; exact hy.2.2.2]
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at hval
    exact hval
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  have h0 := hlimb 0; have h1 := hlimb 1; have h2 := hlimb 2; have h3 := hlimb 3
  simp [q4Limb] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

private theorem q4PowFast_eq_q4Pow (x : Q4) (n : ℕ) (hn : n < 64) :
    q4PowFast x n = q4Pow x n := by
  apply q4_eq_of_cast_eq (q4PowBinAux_ltP 6 x n) (q4Pow_ltP x n)
  rw [q4PowBinAux_cast 6 x n (by omega), q4Pow_cast]

private theorem pref0Fast_eq_pref0Nat : ∀ rnd : ℕ, pref0Fast rnd = pref0Nat rnd
  | 0 => rfl
  | rnd + 1 => by simp only [pref0Fast, pref0Nat, q4MulFast_eq, pref0Fast_eq_pref0Nat rnd]

private theorem s0ValFast_eq_s0ValNat (is27 : Bool) (rnd m : ℕ) (hm : m < 64) :
    s0ValFast is27 rnd m = s0ValNat is27 rnd m := by
  simp only [s0ValFast, s0ValNat, q4MulFast_eq, pref0Fast_eq_pref0Nat, q4PowFast_eq_q4Pow _ m hm]

private theorem asmRowSumFast_eq (sGet : ℕ → ℕ → ℕ → ℕ) (inactBaseTbl : List ℕ)
    (c4 l : ℕ) (hc4 : 1 ≤ c4) (hc4_hi : c4 ≤ 270) (hl : l < 4)
    (hinact : ∀ j < 4, inactBaseTbl.getD j 0 = inactBasePack j) :
    asmRowSumFast sGet inactBaseTbl c4 l = maskedDotId (asmRowTerms sGet inactBaseTbl c4 l) 0 := by
  unfold asmRowSumFast asmRowTerms
  dsimp only
  set rnd := (c4 - 1) / 27
  set k := (c4 - 1) % 27 + 1
  have hrnd10 : rnd < 10 := by dsimp [rnd]; omega
  rw [maskedDotId_append, maskedDotId_shift]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h217 : 217 ≤ c4
    · simp only [h217, ↓reduceIte, maskedDotId, maskVal]
      rw [lane28Lit_eq c4 l h217 hc4_hi hl, maskAllLit_eq]
      simp
    · simp [h217, maskedDotId]
  · rw [sumRange_eq_fin _ 0 11 (by decide), maskedDotId_flatMap, list_sum_map_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.zero_add]
    have he64 : expNat (covLaneOfIdx i.val) < 64 := by
      have hi : i.val < 11 := i.isLt
      fin_cases i <;> decide
    have hlane_eq : asmLaneTermsFast sGet inactBaseTbl rnd k l i.val =
        (let ln := covLaneOfIdx i.val; let e := expNat ln; let is27 := ln == 27; let w := semWeightNat ln rnd
         let t1 : List (ℕ × ℕ × MaskId) := if k ≤ e then [(mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k), sGet rnd (e - k) l, MaskId.laneBit0 i.val rnd)] else []
         let t2 : List (ℕ × ℕ × MaskId) := if k - 1 ≤ e then
           let ckm := mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))
           [(ckm, sGet rnd (e - (k - 1)) l, MaskId.laneBit1 i.val rnd), (negP ckm, sGet rnd (e - (k - 1)) l, MaskId.laneBit0 i.val rnd)]
         else []
         let t3 : List (ℕ × ℕ × MaskId) := if is27 && k == 1 then [(1, sGet rnd 0 l, MaskId.laneBit1 i.val rnd), (AspisG36.PackedCore.P - 1, sGet rnd 0 l, MaskId.laneBit0 i.val rnd)] else []
         let r0a := if k ≤ e then q4Scale (mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k)) (s0ValNat is27 rnd (e - k)) else q4Zero
         let r0b := if k - 1 ≤ e then q4Sub r0a (q4Scale (mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))) (s0ValNat is27 rnd (e - (k - 1)))) else r0a
         let r0 := if is27 && k == 1 then q4Sub r0b (s0ValNat is27 rnd 0) else r0b
         let negR0 := q4Neg r0
         let t4 : List (ℕ × ℕ × MaskId) := if negR0 == q4Zero then [] else
           [(qMulCoeff negR0 l 0, inactBaseTbl.getD 0 0, MaskId.lane i.val),
            (qMulCoeff negR0 l 1, inactBaseTbl.getD 1 0, MaskId.lane i.val),
            (qMulCoeff negR0 l 2, inactBaseTbl.getD 2 0, MaskId.lane i.val),
            (qMulCoeff negR0 l 3, inactBaseTbl.getD 3 0, MaskId.lane i.val)]
         t1 ++ t2 ++ t3 ++ t4) := by
      unfold asmLaneTermsFast
      have hi0 : inactBaseLitTbl.getD 0 0 = inactBaseTbl.getD 0 0 := (inactBaseLit_eq 0 (by decide)).trans (hinact 0 (by decide)).symm
      have hi1 : inactBaseLitTbl.getD 1 0 = inactBaseTbl.getD 1 0 := (inactBaseLit_eq 1 (by decide)).trans (hinact 1 (by decide)).symm
      have hi2 : inactBaseLitTbl.getD 2 0 = inactBaseTbl.getD 2 0 := (inactBaseLit_eq 2 (by decide)).trans (hinact 2 (by decide)).symm
      have hi3 : inactBaseLitTbl.getD 3 0 = inactBaseTbl.getD 3 0 := (inactBaseLit_eq 3 (by decide)).trans (hinact 3 (by decide)).symm
      simp only [chooseFast_eq_chooseNat, hi0, hi1, hi2, hi3,
        s0ValFast_eq_s0ValNat _ _ (expNat (covLaneOfIdx i.val) - k) (by omega),
        s0ValFast_eq_s0ValNat _ _ (expNat (covLaneOfIdx i.val) - (k - 1)) (by omega),
        s0ValFast_eq_s0ValNat _ _ 0 (by omega)]
    rw [maskedDotIdFast_eq]
    · rw [hlane_eq]
    · intro t ht; unfold asmLaneTermsFast at ht
      simp only [List.mem_append] at ht
      rcases ht with ((ht1 | ht2) | ht3) | ht4
      · split at ht1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1; subst ht1; exact ⟨by omega, hrnd10⟩
        · cases ht1
      · split at ht2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2; rcases ht2 with rfl | rfl <;> exact ⟨by omega, hrnd10⟩
        · cases ht2
      · split at ht3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3; rcases ht3 with rfl | rfl <;> exact ⟨by omega, hrnd10⟩
        · cases ht3
      · generalize hb : (_ == q4Zero) = b at ht4
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht4
          rcases ht4 with rfl | rfl | rfl | rfl <;> exact show i.val < 12 by omega
        · simp only [↓reduceIte] at ht4; cases ht4

private theorem checkAsmRowFast_imp (hi32 hi48 : ℕ) (sGet : ℕ → ℕ → ℕ → ℕ) (inactBaseTbl : List ℕ)
    (c4 l y q : ℕ) (hc4 : 1 ≤ c4) (hc4_hi : c4 ≤ 270) (hl : l < 4)
    (hinact : ∀ j < 4, inactBaseTbl.getD j 0 = inactBasePack j)
    (h : checkAsmRowFast hi32 hi48 sGet inactBaseTbl c4 l y q = true) :
    checkMaskedEq hi32 hi48 (asmRowTerms sGet inactBaseTbl c4 l) y q = true := by
  unfold checkAsmRowFast at h
  unfold checkMaskedEq
  rwa [asmRowSumFast_eq sGet inactBaseTbl c4 l hc4 hc4_hi hl hinact] at h

private theorem q4ProdAux_ltP : ∀ (fuel : ℕ) (f : ℕ → Q4) (lo len : ℕ), q4LtP (q4ProdAux fuel f lo len)
  | 0, _, _, _ => q4One_ltP
  | _ + 1, _, _, 0 => q4One_ltP
  | _ + 1, f, lo, 1 => by simp only [q4ProdAux, q4MulFast_eq]; exact q4Mul_ltP _ _
  | fuel + 1, f, lo, n + 2 => by simp only [q4ProdAux, q4MulFast_eq]; exact q4Mul_ltP _ _

private theorem q4ProdAux_cast :
    ∀ (fuel : ℕ) (f : ℕ → Q4) (lo len : ℕ), len ≤ 2 ^ fuel →
      qNatToQM31 (q4ProdAux (fuel + 1) f lo len) = ∏ j : Fin len, qNatToQM31 (f (lo + j.val))
  | _, _, _, 0, _ => by simp [q4ProdAux, q4One_cast]
  | _, f, lo, 1, _ => by simp [q4ProdAux, q4MulFast_eq, q4Mul_cast, q4One_cast]
  | 0, _, _, n + 2, hlen => by simp at hlen
  | fuel + 1, f, lo, n + 2, hlen => by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : (n + 2) / 2 ≤ 2 ^ fuel := by omega
      have h2 : n + 2 - (n + 2) / 2 ≤ 2 ^ fuel := by omega
      simp only [q4ProdAux, q4MulFast_eq, q4Mul_cast]
      rw [q4ProdAux_cast fuel f lo ((n + 2) / 2) h1,
          q4ProdAux_cast fuel f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) h2]
      have hadd : (n + 2) / 2 + (n + 2 - (n + 2) / 2) = n + 2 := by omega
      conv_rhs => rw [← hadd, Fin.prod_univ_add]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ => rfl)
        (Finset.prod_congr rfl fun j _ => by simp only [Fin.val_natAdd, Nat.add_assoc])

private theorem succCarryFast_cast (k : ℕ) (hk : k ≤ 16) :
    qNatToQM31 (succCarryFast k) = qNatToQM31 (succCarryNat k) := by
  unfold succCarryFast
  rw [q4ProdAux_cast 4 _ 0 k (by omega)]
  simp only [Nat.zero_add]
  induction k with
  | zero => simp [succCarryNat, q4One_cast]
  | succ k ih =>
      simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      simp only [succCarryNat, q4Mul_cast, mul_comm]

private theorem rw0ValFast_eq_rw0ValNat (kind : ℕ) : rw0ValFast kind = rw0ValNat kind := by
  have hpt : ∀ (k c : ℕ), c < 10 → qNatToQM31 (rwPtFast k c) = qNatToQM31 (rwPtNat k c) := by
    intro k c hc
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero =>
          unfold rwPtFast rwPtNat succPtFast succPtNat
          simp only [q4Sub_cast, q4Add_cast, q4MulFast_eq, q4Mul_cast, succCarryFast_cast (9 - c) (by omega)]
        | succ _ => rfl
  have hfold_cast : ∀ (f : ℕ → Q4) (xs : List ℕ) (acc : Q4),
      qNatToQM31 (xs.foldl (fun a j => q4Mul a (f j)) acc) =
        qNatToQM31 acc * (xs.map fun j => qNatToQM31 (f j)).prod := by
    intro f xs; induction xs with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, q4Mul_cast, mul_assoc]
  have hfold_ltP : ∀ (f : ℕ → Q4) (xs : List ℕ) (acc : Q4),
      q4LtP acc → q4LtP (xs.foldl (fun a j => q4Mul a (f j)) acc) := by
    intro f xs; induction xs with
    | nil => intro acc h; exact h
    | cons hd tl ih => intro acc _; exact ih _ (q4Mul_ltP _ _)
  have hlist_prod : ∀ (g : ℕ → QM31) (n : ℕ), ((List.range n).map g).prod = ∏ j : Fin n, g j.val := by
    intro g n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        ih, Fin.prod_univ_castSucc]; rfl
  have h123 : ∀ k : ℕ,
      q4ProdAux 5 (fun j => q4Sub q4One (rwPtFast k j)) 0 10 =
        (List.range 10).foldl (fun acc j => q4Mul acc (q4Sub q4One (rwPtNat k j))) q4One := by
    intro k
    apply q4_eq_of_cast_eq (q4ProdAux_ltP 5 _ 0 10) (hfold_ltP _ _ q4One q4One_ltP)
    rw [q4ProdAux_cast 4 _ 0 10 (by decide), hfold_cast, q4One_cast, one_mul, hlist_prod]
    refine Finset.prod_congr rfl fun j _ => by simp only [Nat.zero_add, q4Sub_cast, hpt k j.val j.isLt]
  have hmatch : ∀ (f g : ℕ → Q4), (∀ k, f k = g k) →
      (match kind with | 1 | 2 | 3 => f kind | _ => q4One) =
      (match kind with | 1 | 2 | 3 => g kind | _ => q4One) := by
    intro f g hfg
    cases kind with
    | zero => rfl
    | succ k => cases k with
      | zero => exact hfg 1
      | succ k => cases k with
        | zero => exact hfg 2
        | succ k => cases k with
          | zero => exact hfg 3
          | succ _ => rfl
  exact hmatch
    (fun k => q4ProdAux 5 (fun j => q4Sub q4One (rwPtFast k j)) 0 10)
    (fun k => (List.range 10).foldl (fun acc j => q4Mul acc (q4Sub q4One (rwPtNat k j))) q4One)
    h123

private theorem rwRowTermsFast_eq (rFinal : ℕ → ℕ → ℕ) (inactTowerTbl : List ℕ) (coord : ℕ) :
    rwRowTermsFast rFinal inactTowerTbl coord = rwRowTerms rFinal inactTowerTbl coord := by
  unfold rwRowTermsFast rwRowTerms
  dsimp only
  rw [rw0ValFast_eq_rw0ValNat]

private theorem checkMaskedEqFast_imp (hi32 hi48 : ℕ) (ts : List (ℕ × ℕ × MaskId)) (y q : ℕ)
    (hts : ∀ t ∈ ts, match t.2.2 with
      | .lane idx => idx < 12
      | .laneBit0 idx r => idx < 12 ∧ r < 10
      | .laneBit1 idx r => idx < 12 ∧ r < 10
      | _ => True)
    (h : checkMaskedEqFast hi32 hi48 ts y q = true) :
    checkMaskedEq hi32 hi48 ts y q = true := by
  unfold checkMaskedEqFast at h
  unfold checkMaskedEq
  rwa [maskedDotIdFast_eq ts hts 0] at h

private theorem towerNat_cast (b : Fin 4) : qNatToQM31 (towerNat b.val) = tower b := by
  fin_cases b <;> rfl

private theorem semTowerNat_cast (lane : ℕ) : qNatToQM31 (semTowerNat lane) = semanticTower lane := by
  unfold semTowerNat semanticTower
  by_cases h : lane = 27
  · simp [h]; rfl
  · simp only [beq_iff_eq, h, ↓reduceIte]
    exact towerNat_cast ⟨(lane - 16) % 4, by omega⟩

private theorem chooseNat_eq (n k : ℕ) : chooseNat n k = Nat.choose n k :=
  chooseNat_eq_choose' n k

private theorem isInactNat_iff_mem :
    ∀ r : Fin 1024, isInactNat r.val = true ↔ r ∈ R0P.copyInactiveRows := by
  intro r
  have h : allRange (fun k =>
      if hk : k < 1024 then isInactNat k == decide (¬ R0P.CopyActiveRow ⟨k, hk⟩)
      else true) 0 1024 = true := by decide
  have h1 := allRange_spec h r.val (Nat.zero_le _) (by simpa using r.isLt)
  rw [dif_pos r.isLt, beq_iff_eq] at h1
  rw [h1, decide_eq_true_eq, R0P.copyInactiveRows, Finset.mem_filter]
  exact ⟨fun hr => ⟨Finset.mem_univ _, hr⟩, fun hr => hr.2⟩

private theorem tauNat_eq (j : Fin 1024) : tauNat j.val = tau j.val := by
  unfold tauNat tau
  rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

private theorem invTau56_check :
    ∀ r : Fin 1024,
      match invTau56 r.val with
      | some d => d < 56 ∧ tauNat d = r.val ∧ ∀ d' : Fin 56, tauNat d'.val = r.val → d'.val = d
      | none => ∀ d' : Fin 56, tauNat d'.val ≠ r.val := by
  intro r
  have h : allRange (fun k =>
      match invTau56 k with
      | some d => decide (d < 56) && (tauNat d == k) && allRange (fun d' => !(tauNat d' == k) || (d' == d)) 0 56
      | none => allRange (fun d' => !(tauNat d' == k)) 0 56) 0 1024 = true := by decide
  have h1 := allRange_spec h r.val (Nat.zero_le _) (by simpa using r.isLt)
  cases hopt : invTau56 r.val with
  | some d =>
    rw [hopt] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    refine ⟨h1.1.1, h1.1.2, fun d' hd' => ?_⟩
    have h2 := allRange_spec h1.2 d'.val (Nat.zero_le _) d'.isLt
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h2
    exact h2.resolve_left (not_not.mpr hd')
  | none =>
    rw [hopt] at h1
    intro d' hd'
    have h2 := allRange_spec h1 d'.val (Nat.zero_le _) d'.isLt
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hd'

private theorem covTree_eq_coverage (j : Fin 1272) :
    covTree.getD 0 j.val = PTOP.GuardModel.Tables.coverage.getD j.val 0 := by
  have hdrop : ∀ (xs : List ℕ) (n k : ℕ), (xs.drop n).getD k 0 = xs.getD (n + k) 0 := by
    intro xs n k
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]
  by_cases h0 : j.val < 320
  · have h := allRange_spec covChunk0_ok j.val (Nat.zero_le _) (by simpa using h0)
    simpa [covRem0, beq_iff_eq] using h
  · by_cases h1 : j.val < 640
    · have h := allRange_spec covChunk1_ok (j.val - 320) (Nat.zero_le _) (by omega)
      simp only [beq_iff_eq, covRem1, covRem0, hdrop] at h
      simpa [show 320 + (j.val - 320) = j.val by omega] using h
    · by_cases h2 : j.val < 960
      · have h := allRange_spec covChunk2_ok (j.val - 640) (Nat.zero_le _) (by omega)
        simp only [beq_iff_eq, covRem2, covRem1, covRem0, hdrop] at h
        simpa [show 320 + (320 + (j.val - 640)) = j.val by omega,
               show 640 + (j.val - 640) = j.val by omega] using h
      · have h := allRange_spec covChunk3_ok (j.val - 960) (Nat.zero_le _) (by omega)
        simp only [beq_iff_eq, covRem3, covRem2, covRem1, covRem0, hdrop] at h
        simpa [show 320 + (320 + (320 + (j.val - 960))) = j.val by omega,
               show 960 + (j.val - 960) = j.val by omega] using h

private theorem covLane_mem_covLanes : ∀ j : Fin 1272, covLane j.val ∈ covLanes := by
  intro j
  have h : allRange (fun k => decide (covLane k ∈ covLanes)) 0 1272 = true := by decide
  exact of_decide_eq_true (allRange_spec h j.val (Nat.zero_le _) (by simpa using j.isLt))

private theorem covLane_lt_28_idx (j : Fin 1272) (h : covLane j.val ≠ 28) :
    ∃ idx : Fin 11, covLaneOfIdx idx.val = covLane j.val := by
  have hm := covLane_mem_covLanes j
  simp only [covLanes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h27 | h28
  · exact ⟨⟨0, by omega⟩, by simp [covLaneOfIdx, covLanes, h16]⟩
  · exact ⟨⟨1, by omega⟩, by simp [covLaneOfIdx, covLanes, h17]⟩
  · exact ⟨⟨2, by omega⟩, by simp [covLaneOfIdx, covLanes, h18]⟩
  · exact ⟨⟨3, by omega⟩, by simp [covLaneOfIdx, covLanes, h19]⟩
  · exact ⟨⟨4, by omega⟩, by simp [covLaneOfIdx, covLanes, h20]⟩
  · exact ⟨⟨5, by omega⟩, by simp [covLaneOfIdx, covLanes, h21]⟩
  · exact ⟨⟨6, by omega⟩, by simp [covLaneOfIdx, covLanes, h22]⟩
  · exact ⟨⟨7, by omega⟩, by simp [covLaneOfIdx, covLanes, h23]⟩
  · exact ⟨⟨8, by omega⟩, by simp [covLaneOfIdx, covLanes, h24]⟩
  · exact ⟨⟨9, by omega⟩, by simp [covLaneOfIdx, covLanes, h25]⟩
  · exact ⟨⟨10, by omega⟩, by simp [covLaneOfIdx, covLanes, h27]⟩
  · exact absurd h28 h

private theorem covLaneOfIdx_inj {a b : Fin 12} (h : covLaneOfIdx a.val = covLaneOfIdx b.val) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [covLaneOfIdx, covLanes]

private theorem covLane_offset_eq (j : Fin 1272) (idx : Fin 12) (h : covLane j.val = covLaneOfIdx idx.val) :
    1084 + 16 * (if covLane j.val < 26 then covLane j.val - 16 else covLane j.val - 17) =
      1084 + 16 * idx.val := by
  rw [h]
  fin_cases idx <;> decide

/-! ## 2. `MaskId` and `maskedDotId` soundness -/

def validMaskId : MaskId → Prop
  | .all => True
  | .t0 => True
  | .t1 => True
  | .bit1 r => r < 10
  | .bit0 r => r < 10
  | .t0Bit1 jp => jp < 10
  | .t1Bit1 jp => jp < 10
  | .lane idx => idx < 12
  | .laneBit0 idx r => idx < 12 ∧ r < 10
  | .laneBit1 idx r => idx < 12 ∧ r < 10

private theorem maskVal_eq_selectMaskFast (m : MaskId) (hm : validMaskId m) :
    maskVal m = selectMaskFast 1272 (maskPred m) := by
  cases m with
  | all | t0 | t1 => rfl
  | bit1 r =>
    simp only [maskVal, maskBit1Tbl]
    rw [List.getD_eq_getElem _ _ (by simp; exact hm), List.getElem_map, List.getElem_range]
  | bit0 r =>
    simp only [maskVal, maskBit0Tbl]
    rw [List.getD_eq_getElem _ _ (by simp; exact hm), List.getElem_map, List.getElem_range]
  | t0Bit1 jp =>
    simp only [maskVal, maskT0Bit1Tbl]
    rw [List.getD_eq_getElem _ _ (by simp; exact hm), List.getElem_map, List.getElem_range]
  | t1Bit1 jp =>
    simp only [maskVal, maskT1Bit1Tbl]
    rw [List.getD_eq_getElem _ _ (by simp; exact hm), List.getElem_map, List.getElem_range]
  | lane idx =>
    simp only [maskVal, maskLaneTbl]
    rw [List.getD_eq_getElem _ _ (by simp; exact hm), List.getElem_map, List.getElem_range]
  | laneBit0 idx r =>
    rcases hm with ⟨h1, h2⟩
    simp only [maskVal, maskLaneBit0Tbl]
    have hlt : idx * 10 + r < 120 := by omega
    rw [List.getD_eq_getElem _ _ (by simp; exact hlt), List.getElem_map, List.getElem_range]
    have hd : (idx * 10 + r) / 10 = idx := by omega
    have hr : (idx * 10 + r) % 10 = r := by omega
    rw [hd, hr]
  | laneBit1 idx r =>
    rcases hm with ⟨h1, h2⟩
    simp only [maskVal, maskLaneBit1Tbl]
    have hlt : idx * 10 + r < 120 := by omega
    rw [List.getD_eq_getElem _ _ (by simp; exact hlt), List.getElem_map, List.getElem_range]
    have hd : (idx * 10 + r) / 10 = idx := by omega
    have hr : (idx * 10 + r) % 10 = r := by omega
    rw [hd, hr]

private theorem maskedDotId_eq_maskedDot :
    ∀ (ts : List (ℕ × ℕ × MaskId)) (acc : ℕ),
      maskedDotId ts acc = maskedDot (ts.map fun (c, x, m) => (c, x, maskVal m)) acc
  | [], acc => rfl
  | (c, x, m) :: rest, acc => by
      simp only [maskedDotId, List.map_cons, maskedDot]
      by_cases hc : c = 0
      · subst hc; simp [maskedDotId_eq_maskedDot rest acc]
      · simp only [beq_iff_eq, hc, ↓reduceIte]
        exact maskedDotId_eq_maskedDot rest _

private theorem checkMaskedEq_sound
    (ts : List (ℕ × ℕ × MaskId)) (y q : ℕ)
    (hlen : ts.length ≤ 2048)
    (hc : ∀ t ∈ ts, t.1 < 2 ^ 31)
    (hX : ∀ t ∈ ts, checkSlotBounds32 guard3Hi32 t.2.1 = true)
    (hM : ∀ t ∈ ts, validMaskId t.2.2)
    (hok : checkMaskedEq guard3Hi32 guard3Hi48 ts y q = true) :
    checkSlotBounds32 guard3Hi32 y = true ∧
    ∀ j : Fin 1272,
      ∑ r : Fin ts.length,
        (((ts.get r).1 : ℕ) : M31) *
          (if maskPred (ts.get r).2.2 j.val then ((slot (ts.get r).2.1 j.val : ℕ) : M31) else 0) =
        ((slot y j.val : ℕ) : M31) := by
  unfold checkMaskedEq at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨hY, hQ⟩, heq⟩
  refine ⟨hY, ?_⟩
  let ts' := ts.map fun (c, x, m) => (c, x, maskVal m)
  let ps := ts.map fun (_, _, m) => maskPred m
  have hY' : y >>> (80 * 1272) = 0 ∧ y &&& hiMaskFast 1272 32 = 0 := by
    unfold checkSlotBounds32 guard3Hi32 at hY
    simpa [Bool.and_eq_true, beq_iff_eq] using hY
  have hQ' : q >>> (80 * 1272) = 0 ∧ q &&& hiMaskFast 1272 48 = 0 := by
    unfold checkSlotBounds48 guard3Hi48 at hQ
    simpa [Bool.and_eq_true, beq_iff_eq] using hQ
  have heq' : maskedDot ts' 0 = y + AspisG36.PackedCore.P * q := by
    rw [← maskedDotId_eq_maskedDot]; exact heq
  have hstep := packed_maskedDot_mod_P (n := 1272) (by decide) ts' ps
    (by simp [ts', ps]) (by simpa [ts'] using hlen)
    (fun r => by
      have hmem : ts[r.val]'(by simpa [ts'] using r.isLt) ∈ ts := List.getElem_mem _
      simpa [ts'] using hc _ hmem)
    (fun r => by
      have hmem : ts[r.val]'(by simpa [ts'] using r.isLt) ∈ ts := List.getElem_mem _
      have hb := hX _ hmem
      unfold checkSlotBounds32 guard3Hi32 at hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      simpa [ts'] using hb.1)
    (fun r => by
      have hmem : ts[r.val]'(by simpa [ts'] using r.isLt) ∈ ts := List.getElem_mem _
      have hb := hX _ hmem
      unfold checkSlotBounds32 guard3Hi32 at hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      simpa [ts'] using hb.2)
    (fun r => by
      have hmem : ts[r.val]'(by simpa [ts'] using r.isLt) ∈ ts := List.getElem_mem _
      simpa [ts', ps] using maskVal_eq_selectMaskFast _ (hM _ hmem))
    y q hY'.1 hY'.2 hQ'.1 hQ'.2 heq'
  intro j
  have hj := hstep j
  have hlen_ts' : ts'.length = ts.length := by simp [ts']
  rw [← hj]
  refine Finset.sum_bij (fun (r : Fin ts.length) _ => (⟨r.val, hlen_ts'.symm ▸ r.isLt⟩ : Fin ts'.length))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun b _ => ⟨⟨b.val, hlen_ts' ▸ b.isLt⟩, Finset.mem_univ _, rfl⟩)
    (fun r _ => by simp [ts', ps])

/-! ## 3. Packed 4-limb `QM31` vector helpers (`qSlot`, `bitMulTerms`, `powStepTerms`) -/

def qSlot (xs : List ℕ) (j : Fin 1272) : QM31 :=
  qNatToQM31 (slot (xs.getD 0 0) j.val, slot (xs.getD 1 0) j.val,
              slot (xs.getD 2 0) j.val, slot (xs.getD 3 0) j.val)

private theorem limb_qSlot (xs : List ℕ) (j : Fin 1272) (l : Fin 4) :
    limb (qSlot xs j) l = ((slot (xs.getD l.val 0) j.val : ℕ) : M31) := by
  fin_cases l <;> rfl

private theorem bitMulTerms_sound (z1 z0 : Q4) (r : ℕ) (hr : r < 10)
    (prev nxt q : List ℕ)
    (hprev : ∀ lp : Fin 4, checkSlotBounds32 guard3Hi32 (prev.getD lp.val 0) = true)
    (hok : ∀ l : Fin 4,
      checkMaskedEq guard3Hi32 guard3Hi48 (bitMulTerms z1 z0 r prev l.val)
        (nxt.getD l.val 0) (q.getD l.val 0) = true) :
    (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (nxt.getD l.val 0) = true) ∧
    ∀ j : Fin 1272,
      qSlot nxt j = (if bitNat (covRow j.val) r then qNatToQM31 z1 else qNatToQM31 z0) * qSlot prev j := by
  have hP_lt : AspisG36.PackedCore.P < 2 ^ 31 := by decide
  have hres : ∀ l : Fin 4,
      checkSlotBounds32 guard3Hi32 (nxt.getD l.val 0) = true ∧
      ∀ j : Fin 1272,
        limb (qSlot nxt j) l =
          limb ((if bitNat (covRow j.val) r then qNatToQM31 z1 else qNatToQM31 z0) * qSlot prev j) l := by
    intro l
    have hs := checkMaskedEq_sound (bitMulTerms z1 z0 r prev l.val) (nxt.getD l.val 0) (q.getD l.val 0)
      (by simp [bitMulTerms])
      (fun t ht => by
        simp only [bitMulTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (qMulCoeff_lt_P _ _ _).trans hP_lt)
      (fun t ht => by
        simp only [bitMulTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hprev 0
        · exact hprev 1
        · exact hprev 2
        · exact hprev 3
        · exact hprev 0
        · exact hprev 1
        · exact hprev 2
        · exact hprev 3)
      (fun t ht => by
        simp only [bitMulTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hr)
      (hok l)
    refine ⟨hs.1, fun j => ?_⟩
    have hj := hs.2 j
    rw [limb_qSlot, ← hj]
    have hlist_sum : ∀ (xs : List (ℕ × ℕ × MaskId)),
        (∑ r : Fin xs.length,
          (((xs.get r).1 : ℕ) : M31) *
            (if maskPred (xs.get r).2.2 j.val then ((slot (xs.get r).2.1 j.val : ℕ) : M31) else 0)) =
        (xs.map fun t => ((t.1 : ℕ) : M31) *
          (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum := by
      intro xs
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rw [hlist_sum]
    simp only [bitMulTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, maskPred]
    by_cases hb : bitNat (covRow j.val) r = true
    · simp only [hb, ↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_zero, add_zero]
      have hm := qMulCoeff_sum_eq z1 (qSlot prev j) l
      rw [Fin.sum_univ_four] at hm
      simp only [limb_qSlot, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        show (3 : Fin 4).val = 3 from rfl] at hm
      rw [← hm]; ring
    · have hbf : bitNat (covRow j.val) r = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, mul_zero, add_zero, zero_add]
      have hm := qMulCoeff_sum_eq z0 (qSlot prev j) l
      rw [Fin.sum_univ_four] at hm
      simp only [limb_qSlot, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        show (3 : Fin 4).val = 3 from rfl] at hm
      rw [← hm]; ring
  exact ⟨fun l => (hres l).1, fun j => qm31_ext_limb fun l => (hres l).2 j⟩

private theorem alphaSumNat_cast (fallback : QM31 × QM31) (is27 : Bool) :
    ∀ rnd : ℕ, rnd ≤ 10 →
      qNatToQM31 (alphaSumNat is27 rnd) =
        ∑ j : Fin 10, if j.val < rnd then
          (recOfAlpha fallback guard3A0).alpha j * semanticWeight (if is27 then 27 else 16) j.val
        else 0
  | 0, _ => by simp [alphaSumNat, q4Zero_cast]
  | rnd + 1, hr => by
      simp only [alphaSumNat, q4Add_cast, q4Scale_cast, alphaSumNat_cast fallback is27 rnd (by omega)]
      have hsplit : ∀ j : Fin 10,
          (if j.val < rnd + 1 then
            (recOfAlpha fallback guard3A0).alpha j * semanticWeight (if is27 then 27 else 16) j.val else 0) =
          (if j.val < rnd then
            (recOfAlpha fallback guard3A0).alpha j * semanticWeight (if is27 then 27 else 16) j.val else 0) +
          (if j.val = rnd then
            (recOfAlpha fallback guard3A0).alpha j * semanticWeight (if is27 then 27 else 16) j.val else 0) := by
        intro j; split_ifs <;> first | omega | simp
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨rnd, by omega⟩]
      · simp only [↓reduceIte]
        have ha : (recOfAlpha fallback guard3A0).alpha ⟨rnd, by omega⟩ = guard3A0 ⟨rnd, by omega⟩ :=
          issuedOf_alpha fallback (x0Alpha guard3A0) ⟨rnd, by omega⟩
        rw [ha, guard3A0, mul_comm]
        congr 1
        cases is27 <;> simp [semWeightNat, semanticWeight]
      · intro b _ hb
        have hne : b.val ≠ rnd := fun heq => hb (Fin.ext heq)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem semanticLinear_split (fallback : QM31 × QM31) (lane row rnd : ℕ) (hr : rnd < 10) :
    semanticLinear (recOfAlpha fallback guard3A0) lane row rnd =
      qNatToQM31 (alphaSumNat (lane == 27) rnd) +
      ∑ jp ∈ Finset.univ.filter (fun j : Fin 10 => rnd < j.val),
        if bit row jp.val then (semWeightNat lane jp.val : QM31) else 0 := by
  unfold semanticLinear
  have h1 := alphaSumNat_cast fallback (lane == 27) rnd (by omega)
  have hsw : ∀ j : ℕ, semanticWeight (if (lane == 27) then 27 else 16) j = semanticWeight lane j := by
    intro j; by_cases hl : lane = 27 <;> simp [hl, semanticWeight]
  simp_rw [hsw] at h1
  rw [h1, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : j.val < rnd
  · have hnot : ¬ (rnd < j.val) := by omega
    simp [hlt, hnot]
  · by_cases hgt : rnd < j.val
    · simp only [hlt, ↓reduceIte, hgt, true_and, zero_add]
      by_cases hb : bit row j.val = true
      · simp only [hb, ↓reduceIte]; by_cases hl : lane = 27 <;> simp [hl, semanticWeight, semWeightNat]
      · simp [hb]
    · simp [hlt, hgt]

private theorem powStepTerms_sound (fallback : QM31 × QM31) (rnd : ℕ) (hr : rnd < 10)
    (prev nxt q : List ℕ)
    (hprev : ∀ lp : Fin 4, checkSlotBounds32 guard3Hi32 (prev.getD lp.val 0) = true)
    (h28 : ∀ j : Fin 1272, covLane j.val = 28 → qSlot prev j = 0)
    (hok : ∀ l : Fin 4,
      checkMaskedEq guard3Hi32 guard3Hi48 (powStepTerms rnd prev l.val)
        (nxt.getD l.val 0) (q.getD l.val 0) = true) :
    (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (nxt.getD l.val 0) = true) ∧
    (∀ j : Fin 1272, covLane j.val = 28 → qSlot nxt j = 0) ∧
    ∀ j : Fin 1272, covLane j.val ≠ 28 →
      qSlot nxt j = semanticLinear (recOfAlpha fallback guard3A0) (covLane j.val) (covRow j.val) rnd * qSlot prev j := by
  have hP_lt : AspisG36.PackedCore.P < 2 ^ 31 := by decide
  have hres : ∀ l : Fin 4,
      checkSlotBounds32 guard3Hi32 (nxt.getD l.val 0) = true ∧
      ∀ j : Fin 1272,
        limb (qSlot nxt j) l =
          if covLane j.val = 28 then 0
          else limb (semanticLinear (recOfAlpha fallback guard3A0) (covLane j.val) (covRow j.val) rnd * qSlot prev j) l := by
    intro l
    have hsw_lt : ∀ lane jp : ℕ, jp < 10 → semWeightNat lane jp < 2 ^ 31 := by
      intro lane jp hjp; unfold semWeightNat; split_ifs <;> omega
    have hs := checkMaskedEq_sound (powStepTerms rnd prev l.val) (nxt.getD l.val 0) (q.getD l.val 0)
      (by
        unfold powStepTerms; simp only [List.length_append, List.length_cons, List.length_nil]
        have hdrop : ((List.range 10).drop (rnd + 1)).length ≤ 10 := by simp; omega
        have hfm : (((List.range 10).drop (rnd + 1)).flatMap fun jp =>
            [(semWeightNat 16 jp, prev.getD l.val 0, MaskId.t0Bit1 jp),
             (semWeightNat 27 jp, prev.getD l.val 0, MaskId.t1Bit1 jp)]).length ≤ 20 := by
          rw [List.length_flatMap]
          have : ((((List.range 10).drop (rnd + 1)).map fun _ => 2).sum) =
              2 * ((List.range 10).drop (rnd + 1)).length := by
            induction ((List.range 10).drop (rnd + 1)) with
            | nil => simp
            | cons _ tl ih => simp [ih]; omega
          simpa using this.le.trans (by omega)
        omega)
      (fun t ht => by
        unfold powStepTerms at ht
        rw [List.mem_append] at ht
        rcases ht with hbase | htail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
          rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact (qMulCoeff_lt_P _ _ _).trans hP_lt
        · rw [List.mem_flatMap] at htail
          rcases htail with ⟨jp, hjp, hmem⟩
          have hjp10 : jp < 10 := by
            have := List.mem_of_mem_drop hjp; simpa using this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> exact hsw_lt _ jp hjp10)
      (fun t ht => by
        unfold powStepTerms at ht
        rw [List.mem_append] at ht
        rcases ht with hbase | htail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
          rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hprev 0
          · exact hprev 1
          · exact hprev 2
          · exact hprev 3
          · exact hprev 0
          · exact hprev 1
          · exact hprev 2
          · exact hprev 3
        · rw [List.mem_flatMap] at htail
          rcases htail with ⟨_, _, hmem⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> exact hprev l)
      (fun t ht => by
        unfold powStepTerms at ht
        rw [List.mem_append] at ht
        rcases ht with hbase | htail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
          rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
        · rw [List.mem_flatMap] at htail
          rcases htail with ⟨jp, hjp, hmem⟩
          have hjp10 : jp < 10 := by
            have := List.mem_of_mem_drop hjp; simpa using this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> exact hjp10)
      (hok l)
    refine ⟨hs.1, fun j => ?_⟩
    have hj := hs.2 j
    rw [limb_qSlot, ← hj]
    -- Convert Fin-indexed sum over `baseTerms ++ tailTerms` into List.sum of mapped elements
    have hlist_sum : ∀ (xs : List (ℕ × ℕ × MaskId)),
        (∑ r : Fin xs.length,
          (((xs.get r).1 : ℕ) : M31) *
            (if maskPred (xs.get r).2.2 j.val then ((slot (xs.get r).2.1 j.val : ℕ) : M31) else 0)) =
        (xs.map fun t => ((t.1 : ℕ) : M31) *
          (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum := by
      intro xs
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rw [hlist_sum]
    unfold powStepTerms
    rw [List.map_append, List.sum_append]
    by_cases hln28 : covLane j.val = 28
    · rw [if_pos hln28]
      have h1 : (([
          (qMulCoeff (alphaSumNat false rnd) l.val 0, prev.getD 0 0, MaskId.t0),
          (qMulCoeff (alphaSumNat false rnd) l.val 1, prev.getD 1 0, MaskId.t0),
          (qMulCoeff (alphaSumNat false rnd) l.val 2, prev.getD 2 0, MaskId.t0),
          (qMulCoeff (alphaSumNat false rnd) l.val 3, prev.getD 3 0, MaskId.t0),
          (qMulCoeff (alphaSumNat true rnd) l.val 0, prev.getD 0 0, MaskId.t1),
          (qMulCoeff (alphaSumNat true rnd) l.val 1, prev.getD 1 0, MaskId.t1),
          (qMulCoeff (alphaSumNat true rnd) l.val 2, prev.getD 2 0, MaskId.t1),
          (qMulCoeff (alphaSumNat true rnd) l.val 3, prev.getD 3 0, MaskId.t1)] : List (ℕ × ℕ × MaskId)).map
          fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum = 0 := by
        simp [maskPred, hln28]
      have h2 : ((((List.range 10).drop (rnd + 1)).flatMap fun jp =>
          [(semWeightNat 16 jp, prev.getD l.val 0, MaskId.t0Bit1 jp),
           (semWeightNat 27 jp, prev.getD l.val 0, MaskId.t1Bit1 jp)]).map
          fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx; rcases hx with ⟨t, ht, rfl⟩
        rw [List.mem_flatMap] at ht; rcases ht with ⟨jp, _, hm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> simp [maskPred, hln28]
      rw [h1, h2, add_zero]
    · rw [if_neg hln28, semanticLinear_split fallback (covLane j.val) (covRow j.val) rnd hr, add_mul]
      have hlimb_add : ∀ a b : QM31, limb (a + b) l = limb a l + limb b l := by
        intro a b; fin_cases l <;> rfl
      rw [hlimb_add]
      have hbase_eq : (([
          (qMulCoeff (alphaSumNat false rnd) l.val 0, prev.getD 0 0, MaskId.t0),
          (qMulCoeff (alphaSumNat false rnd) l.val 1, prev.getD 1 0, MaskId.t0),
          (qMulCoeff (alphaSumNat false rnd) l.val 2, prev.getD 2 0, MaskId.t0),
          (qMulCoeff (alphaSumNat false rnd) l.val 3, prev.getD 3 0, MaskId.t0),
          (qMulCoeff (alphaSumNat true rnd) l.val 0, prev.getD 0 0, MaskId.t1),
          (qMulCoeff (alphaSumNat true rnd) l.val 1, prev.getD 1 0, MaskId.t1),
          (qMulCoeff (alphaSumNat true rnd) l.val 2, prev.getD 2 0, MaskId.t1),
          (qMulCoeff (alphaSumNat true rnd) l.val 3, prev.getD 3 0, MaskId.t1)] : List (ℕ × ℕ × MaskId)).map
          fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum =
          limb (qNatToQM31 (alphaSumNat (covLane j.val == 27) rnd) * qSlot prev j) l := by
        by_cases h27 : covLane j.val = 27
        · have h27t : (covLane j.val == 27) = true := beq_iff_eq.mpr h27
          have hb27 : (covLane j.val != 27) = false := by simp [h27]
          simp only [maskPred, h27t, hb27, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            mul_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            zero_add, add_zero]
          have hm := qMulCoeff_sum_eq (alphaSumNat true rnd) (qSlot prev j) l
          rw [Fin.sum_univ_four] at hm
          simp only [limb_qSlot, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
            show (3 : Fin 4).val = 3 from rfl] at hm
          rw [← hm]; ring
        · have h27f : (covLane j.val == 27) = false := beq_false_of_ne h27
          have hb27 : (covLane j.val != 27) = true := bne_iff_ne.mpr h27
          have hb28 : (covLane j.val != 28) = true := bne_iff_ne.mpr hln28
          simp only [maskPred, h27f, hb27, hb28, Bool.and_self, ↓reduceIte, Bool.false_eq_true,
            mul_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hm := qMulCoeff_sum_eq (alphaSumNat false rnd) (qSlot prev j) l
          rw [Fin.sum_univ_four] at hm
          simp only [limb_qSlot, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
            show (3 : Fin 4).val = 3 from rfl] at hm
          rw [← hm]; ring
      have htail_eq : ((((List.range 10).drop (rnd + 1)).flatMap fun jp =>
          [(semWeightNat 16 jp, prev.getD l.val 0, MaskId.t0Bit1 jp),
           (semWeightNat 27 jp, prev.getD l.val 0, MaskId.t1Bit1 jp)]).map
          fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum =
          limb ((∑ jp ∈ Finset.univ.filter (fun k : Fin 10 => rnd < k.val),
            if bit (covRow j.val) jp.val then (semWeightNat (covLane j.val) jp.val : QM31) else 0) *
            qSlot prev j) l := by
        have hlimb_nat_mul : ∀ (c : ℕ) (w : QM31), limb ((c : QM31) * w) l = (c : M31) * limb w l := by
          intro c w
          have hc : (c : QM31) = qNatToQM31 (c, 0, 0, 0) := by
            apply qm31_ext_limb; intro k; fin_cases k <;> simp [qNatToQM31, limb]
          rw [hc, ← qMulCoeff_sum_eq, Fin.sum_univ_four]
          fin_cases l <;> simp [qMulCoeff, AspisG36.PackedCore.P, natCast_modP]
        have hlimb_sum : ∀ (s : Finset (Fin 10)) (f : Fin 10 → QM31),
            limb (∑ x ∈ s, f x) l = ∑ x ∈ s, limb (f x) l := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => fin_cases l <;> rfl
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hlimb_add, ih]
        rw [Finset.sum_mul, hlimb_sum]
        have hdrop_eq : (List.range 10).drop (rnd + 1) =
            ((List.finRange 10).filter (fun k : Fin 10 => rnd < k.val)).map Fin.val := by
          have : rnd < 10 := hr
          interval_cases rnd <;> decide
        rw [hdrop_eq, List.flatMap_map, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
        have hsum_fin : ∀ (f : Fin 10 → M31),
            ((List.finRange 10).filter (fun k : Fin 10 => rnd < k.val) |>.map f).sum =
            ∑ jp ∈ Finset.univ.filter (fun k : Fin 10 => rnd < k.val), f jp := by
          intro f
          rw [Finset.sum_filter, ← List.sum_ofFn]
          have h1 : ∀ (xs : List (Fin 10)),
              ((xs.filter (fun k : Fin 10 => rnd < k.val)).map f).sum =
              (xs.map fun k => if rnd < k.val then f k else 0).sum := by
            intro xs; induction xs with
            | nil => simp
            | cons a tl ih =>
              simp only [List.filter_cons, List.map_cons, List.sum_cons]
              by_cases h : rnd < a.val
              · simp [h, ih]
              · simp [h, ih]
          rw [h1, List.ofFn_eq_map]
        rw [hsum_fin]
        refine Finset.sum_congr rfl fun jp _ => ?_
        dsimp only [Function.comp]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, maskPred]
        by_cases h27 : covLane j.val = 27
        · simp only [h27, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.true_and, mul_zero, zero_add]
          by_cases hb : bit (covRow j.val) jp.val = true
          · have hb' : bitNat (covRow j.val) jp.val = true := hb
            rw [if_pos hb', if_pos hb, hlimb_nat_mul, limb_qSlot]
          · have hb' : bitNat (covRow j.val) jp.val = false := Bool.eq_false_iff.mpr hb
            rw [if_neg (by simp [hb']), if_neg hb, zero_mul, mul_zero]; fin_cases l <;> rfl
        · have h27f : (covLane j.val == 27) = false := beq_false_of_ne h27
          have hb27 : (covLane j.val != 27) = true := bne_iff_ne.mpr h27
          have hb28 : (covLane j.val != 28) = true := bne_iff_ne.mpr hln28
          simp only [h27f, hb27, hb28, Bool.and_self, Bool.true_and, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
          have hsw16 : semWeightNat 16 jp.val = semWeightNat (covLane j.val) jp.val := by
            simp [semWeightNat, h27]
          rw [hsw16]
          by_cases hb : bit (covRow j.val) jp.val = true
          · have hb' : bitNat (covRow j.val) jp.val = true := hb
            rw [if_pos hb', if_pos hb, hlimb_nat_mul, limb_qSlot]
          · have hb' : bitNat (covRow j.val) jp.val = false := Bool.eq_false_iff.mpr hb
            rw [if_neg (by simp [hb']), if_neg hb, zero_mul, mul_zero]; fin_cases l <;> rfl
      rw [hbase_eq, htail_eq]
  refine ⟨fun l => (hres l).1, fun j h28j => qm31_ext_limb fun l => ?_, fun j hne => qm31_ext_limb fun l => ?_⟩
  · rw [(hres l).2 j, if_pos h28j]; fin_cases l <;> rfl
  · rw [(hres l).2 j, if_neg hne]

/-! ## 4. Connecting `guard3SRnd0..9` and `guard3RFinal` to `semantics` and `rawWeight` -/

private theorem basePack_eval (j : Fin 1272) :
    qSlot guard3BaseTbl j =
      if covLane j.val = 28 then 0 else semanticTower (covLane j.val) * tower ⟨covBeta j.val, by unfold covBeta; omega⟩ := by
  have hlt : ∀ l : Fin 4, ∀ k : Fin 1272, baseLimb k.val l.val < 2 ^ 80 := by
    intro l k; unfold baseLimb
    split_ifs
    · positivity
    · unfold q4Limb q4Mul addP subP mulP; fin_cases l <;> exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
  apply qm31_ext_limb; intro l
  rw [limb_qSlot]
  have hget : guard3BaseTbl.getD l.val 0 = basePack l.val := by fin_cases l <;> rfl
  rw [hget, basePack, slot_packRange_zero (by decide) _ (hlt l) j]
  unfold baseLimb
  by_cases h28 : covLane j.val = 28
  · simp [h28]; fin_cases l <;> rfl
  · simp only [beq_iff_eq, h28, ↓reduceIte, q4Limb_cast, q4Mul_cast, semTowerNat_cast]
    rw [towerNat_cast ⟨covBeta j.val, by unfold covBeta; omega⟩]

private theorem inactBasePack_eval (j : Fin 1272) :
    qSlot guard3InactBaseTbl j =
      if isInactNat (covRow j.val) = true ∧ covLane j.val ≠ 28 then
        semanticTower (covLane j.val) * tower ⟨covBeta j.val, by unfold covBeta; omega⟩
      else 0 := by
  have hlt : ∀ l : Fin 4, ∀ k : Fin 1272, inactBaseLimb k.val l.val < 2 ^ 80 := by
    intro l k; unfold inactBaseLimb baseLimb
    split_ifs
    · positivity
    · unfold q4Limb q4Mul addP subP mulP; fin_cases l <;> exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
    · positivity
  apply qm31_ext_limb; intro l
  rw [limb_qSlot]
  have hget : guard3InactBaseTbl.getD l.val 0 = inactBasePack l.val := by fin_cases l <;> rfl
  rw [hget, inactBasePack, slot_packRange_zero (by decide) _ (hlt l) j]
  unfold inactBaseLimb baseLimb
  by_cases hi : isInactNat (covRow j.val) = true
  · by_cases h28 : covLane j.val = 28
    · simp [hi, h28]; fin_cases l <;> rfl
    · simp only [hi, ↓reduceIte, beq_iff_eq, h28, ne_eq, not_false_eq_true, and_self,
        q4Limb_cast, q4Mul_cast, semTowerNat_cast]
      rw [towerNat_cast ⟨covBeta j.val, by unfold covBeta; omega⟩]
  · simp [hi]; fin_cases l <;> rfl

private theorem towerBasePack_eval (j : Fin 1272) :
    qSlot guard3TowerBaseTbl j = tower ⟨covBeta j.val, by unfold covBeta; omega⟩ := by
  have hlt : ∀ l : Fin 4, ∀ k : Fin 1272, towerBaseLimb k.val l.val < 2 ^ 80 := by
    intro l k; unfold towerBaseLimb towerNat q4Limb
    have hb : covBeta k.val < 4 := by unfold covBeta; omega
    interval_cases (covBeta k.val) <;> fin_cases l <;> decide
  apply qm31_ext_limb; intro l
  rw [limb_qSlot]
  have hget : guard3TowerBaseTbl.getD l.val 0 = towerBasePack l.val := by fin_cases l <;> rfl
  rw [hget, towerBasePack, slot_packRange_zero (by decide) _ (hlt l) j]
  unfold towerBaseLimb
  rw [q4Limb_cast, towerNat_cast ⟨covBeta j.val, by unfold covBeta; omega⟩]

private theorem inactTowerPack_eval (j : Fin 1272) :
    qSlot guard3InactTowerTbl j =
      if isInactNat (covRow j.val) = true then tower ⟨covBeta j.val, by unfold covBeta; omega⟩ else 0 := by
  have hlt : ∀ l : Fin 4, ∀ k : Fin 1272, inactTowerLimb k.val l.val < 2 ^ 80 := by
    intro l k; unfold inactTowerLimb towerBaseLimb towerNat q4Limb
    split_ifs
    · have hb : covBeta k.val < 4 := by unfold covBeta; omega
      interval_cases (covBeta k.val) <;> fin_cases l <;> decide
    · positivity
  apply qm31_ext_limb; intro l
  rw [limb_qSlot]
  have hget : guard3InactTowerTbl.getD l.val 0 = inactTowerPack l.val := by fin_cases l <;> rfl
  rw [hget, inactTowerPack, slot_packRange_zero (by decide) _ (hlt l) j]
  unfold inactTowerLimb towerBaseLimb
  by_cases hi : isInactNat (covRow j.val) = true
  · simp only [hi, ↓reduceIte, q4Limb_cast, towerNat_cast ⟨covBeta j.val, by unfold covBeta; omega⟩]
  · simp [hi]; fin_cases l <;> rfl

private theorem fin10_prod_lt_succ {M : Type*} [CommMonoid M] (f : Fin 10 → M) (rnd : ℕ) (hr : rnd < 10) :
    (∏ j : Fin 10, if j.val < rnd + 1 then f j else 1) =
      f ⟨rnd, hr⟩ * (∏ j : Fin 10, if j.val < rnd then f j else 1) := by
  have hsplit : ∀ j : Fin 10,
      (if j.val < rnd + 1 then f j else 1) =
        (if j.val = rnd then f j else 1) * (if j.val < rnd then f j else 1) := by
    intro j; split_ifs <;> first | omega | simp
  rw [Finset.prod_congr rfl (fun j _ => hsplit j), Finset.prod_mul_distrib]
  refine congrArg (· * _) ?_
  rw [Finset.prod_eq_single ⟨rnd, hr⟩]
  · simp only [↓reduceIte]
  · intro b _ hb
    have hne : b.val ≠ rnd := fun heq => hb (Fin.ext heq)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem semanticPrefix_succ (fallback : QM31 × QM31) (row rnd : ℕ) (hr : rnd < 10) :
    semanticPrefix (recOfAlpha fallback guard3A0) row (rnd + 1) =
      (if bit row rnd then guard3A0 ⟨rnd, hr⟩ else 1 - guard3A0 ⟨rnd, hr⟩) *
        semanticPrefix (recOfAlpha fallback guard3A0) row rnd := by
  unfold semanticPrefix
  rw [fin10_prod_lt_succ (fun j : Fin 10 =>
    if bit row j.val then (recOfAlpha fallback guard3A0).alpha j
    else 1 - (recOfAlpha fallback guard3A0).alpha j) rnd hr]
  have ha : (recOfAlpha fallback guard3A0).alpha ⟨rnd, hr⟩ = guard3A0 ⟨rnd, hr⟩ :=
    issuedOf_alpha fallback (x0Alpha guard3A0) ⟨rnd, hr⟩
  rw [ha]

private theorem pref0Nat_cast (fallback : QM31 × QM31) :
    ∀ rnd : ℕ, rnd ≤ 10 → qNatToQM31 (pref0Nat rnd) = semanticPrefix (recOfAlpha fallback guard3A0) 0 rnd
  | 0, _ => by simp [pref0Nat, q4One_cast, semanticPrefix]
  | rnd + 1, hr => by
      rw [pref0Nat, q4Mul_cast, pref0Nat_cast fallback rnd (by omega), q4Sub_cast, q4One_cast,
          semanticPrefix_succ fallback 0 rnd (by omega)]
      have hb0 : bit 0 rnd = false := by simp [bit]
      simp [hb0, guard3A0, mul_comm]

private theorem s0ValNat_cast (fallback : QM31 × QM31) (is27 : Bool) (rnd m : ℕ) (hr : rnd < 10) :
    qNatToQM31 (s0ValNat is27 rnd m) =
      semanticPrefix (recOfAlpha fallback guard3A0) 0 rnd *
        semanticLinear (recOfAlpha fallback guard3A0) (if is27 then 27 else 16) 0 rnd ^ m := by
  unfold s0ValNat
  rw [q4Mul_cast, pref0Nat_cast fallback rnd (by omega), q4Pow_cast]
  congr 2
  rw [semanticLinear_split fallback _ 0 rnd hr]
  have hsum0 : (∑ jp ∈ Finset.univ.filter (fun j : Fin 10 => rnd < j.val),
      if bit 0 jp.val then (semWeightNat (if is27 then 27 else 16) jp.val : QM31) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro jp _; simp [bit]
  rw [hsum0, add_zero]
  cases is27 <;> rfl

/-- Unified lookup across all 10 rounds `guard3SRnd0..9`. -/
def sRndTbl : ℕ → BTree ℕ
  | 0 => guard3SRnd0 | 1 => guard3SRnd1 | 2 => guard3SRnd2 | 3 => guard3SRnd3 | 4 => guard3SRnd4
  | 5 => guard3SRnd5 | 6 => guard3SRnd6 | 7 => guard3SRnd7 | 8 => guard3SRnd8 | _ => guard3SRnd9

def sSlice (rnd m : ℕ) : List ℕ :=
  [(sRndTbl rnd).getD 0 (4 * m), (sRndTbl rnd).getD 0 (4 * m + 1),
   (sRndTbl rnd).getD 0 (4 * m + 2), (sRndTbl rnd).getD 0 (4 * m + 3)]

private theorem sSlice_getD (rnd m : ℕ) (l : Fin 4) :
    (sSlice rnd m).getD l.val 0 = (sRndTbl rnd).getD 0 (4 * m + l.val) := by
  fin_cases l <;> rfl

private theorem sRnd_checks :
    (∀ l : Fin 4, guard3SRnd0.getD 0 l.val = guard3BaseTbl.getD l.val 0) ∧
    (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (guard3BaseTbl.getD l.val 0) = true) ∧
    (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (guard3InactBaseTbl.getD l.val 0) = true) ∧
    (∀ (r : Fin 9) (l : Fin 4),
      checkMaskedEq guard3Hi32 guard3Hi48
        (bitMulTerms (a0Nat r.val) (q4Sub q4One (a0Nat r.val)) r.val (sSlice r.val 0) l.val)
        ((sRndTbl (r.val + 1)).getD 0 l.val)
        (([guard3QPref1, guard3QPref2, guard3QPref3, guard3QPref4, guard3QPref5,
           guard3QPref6, guard3QPref7, guard3QPref8, guard3QPref9].getD r.val []).getD l.val 0) = true) ∧
    (∀ (r : Fin 10) (m : Fin 26) (l : Fin 4),
      checkMaskedEq guard3Hi32 guard3Hi48
        (powStepTerms r.val (sSlice r.val m.val) l.val)
        ((sRndTbl r.val).getD 0 (4 * (m.val + 1) + l.val))
        (([guard3QPowRnd0, guard3QPowRnd1, guard3QPowRnd2, guard3QPowRnd3, guard3QPowRnd4,
           guard3QPowRnd5, guard3QPowRnd6, guard3QPowRnd7, guard3QPowRnd8, guard3QPowRnd9].getD r.val (.leaf [])).getD 0 (4 * m.val + l.val)) = true) := by
  have h0 := guard3S0_ok
  have h1 := guard3S1_ok
  have h2 := guard3S2_ok
  have h3 := guard3S3_ok
  have h4 := guard3S4_ok
  unfold AspisG36.Guard3EvalCert.checkS0 at h0
  unfold AspisG36.Guard3EvalCert.checkS1 at h1
  unfold AspisG36.Guard3EvalCert.checkS2 at h2
  unfold AspisG36.Guard3EvalCert.checkS3 at h3
  unfold AspisG36.Guard3EvalCert.checkS4 at h4
  simp (disch := decide) only [allRange_zero_and_eq, allRange_zero_and_right, Nat.reduceAdd] at h0 h1 h2 h3 h4
  simp only [Bool.and_eq_true, and_true] at h0 h1 h2 h3 h4
  refine ⟨fun l => by simpa [beq_iff_eq] using allRange_spec h0.1.1.1.1.1 l.val (Nat.zero_le _) (by simpa using l.isLt),
          fun l => allRange_spec h0.1.1.1.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt),
          fun l => allRange_spec h0.1.1.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt),
          fun r l => by
            fin_cases r
            · exact allRange_spec h0.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec h1.1.1.1 l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec h1.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec h2.1.1.1 l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec h2.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec h3.1.1.1 l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec h3.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec h4.1.1.1 l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec h4.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt),
          fun r m l => by
            fin_cases r
            · exact allRange_spec (allRange_spec h0.1.1.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h0.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h1.1.1.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h1.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h2.1.1.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h2.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h3.1.1.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h3.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h4.1.1.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)
            · exact allRange_spec (allRange_spec h4.2 m.val (Nat.zero_le _) (by simpa using m.isLt)) l.val (Nat.zero_le _) (by simpa using l.isLt)⟩

private theorem sSlice_zero_eval (fallback : QM31 × QM31) :
    ∀ (rnd : ℕ) (hr : rnd < 10),
      (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 ((sSlice rnd 0).getD l.val 0) = true) ∧
      ∀ j : Fin 1272,
        qSlot (sSlice rnd 0) j =
          if covLane j.val = 28 then 0
          else semanticPrefix (recOfAlpha fallback guard3A0) (covRow j.val) rnd *
            semanticTower (covLane j.val) * tower ⟨covBeta j.val, by unfold covBeta; omega⟩
  | 0, _ => by
      rcases sRnd_checks with ⟨h0eq, hbaseB, _, _, _⟩
      have hget : ∀ l : Fin 4, (sSlice 0 0).getD l.val 0 = guard3BaseTbl.getD l.val 0 := fun l => by
        rw [sSlice_getD]; simpa [sRndTbl] using h0eq l
      refine ⟨fun l => by rw [hget l]; exact hbaseB l, fun j => ?_⟩
      have hq : qSlot (sSlice 0 0) j = qSlot guard3BaseTbl j :=
        qm31_ext_limb fun l => by rw [limb_qSlot, limb_qSlot, hget l]
      rw [hq, basePack_eval]
      simp [semanticPrefix]
  | rnd + 1, hr => by
      rcases sSlice_zero_eval fallback rnd (by omega) with ⟨hprevB, hprevEq⟩
      rcases sRnd_checks with ⟨_, _, _, hpref, _⟩
      have hstep := bitMulTerms_sound (a0Nat rnd) (q4Sub q4One (a0Nat rnd)) rnd (by omega)
        (sSlice rnd 0) (sSlice (rnd + 1) 0)
        ([guard3QPref1, guard3QPref2, guard3QPref3, guard3QPref4, guard3QPref5,
          guard3QPref6, guard3QPref7, guard3QPref8, guard3QPref9].getD rnd [])
        hprevB (fun l => by
          have hp := hpref ⟨rnd, by omega⟩ l
          have hnext : (sSlice (rnd + 1) 0).getD l.val 0 = (sRndTbl (rnd + 1)).getD 0 l.val := by
            rw [sSlice_getD]; simp
          rw [hnext]; exact hp)
      refine ⟨hstep.1, fun j => ?_⟩
      rw [hstep.2 j, hprevEq j, q4Sub_cast, q4One_cast, semanticPrefix_succ fallback (covRow j.val) rnd (by omega)]
      by_cases h28 : covLane j.val = 28
      · simp [h28]
      · simp only [h28, ↓reduceIte, guard3A0]
        have hb : bitNat (covRow j.val) rnd = bit (covRow j.val) rnd := rfl
        rw [hb]; split_ifs <;> ring

private theorem sSlice_eval (fallback : QM31 × QM31) (rnd : ℕ) (hr : rnd < 10) :
    ∀ (m : ℕ) (hm : m < 27),
      (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 ((sSlice rnd m).getD l.val 0) = true) ∧
      ∀ j : Fin 1272,
        qSlot (sSlice rnd m) j =
          if covLane j.val = 28 then 0
          else semanticPrefix (recOfAlpha fallback guard3A0) (covRow j.val) rnd *
            semanticTower (covLane j.val) * tower ⟨covBeta j.val, by unfold covBeta; omega⟩ *
            semanticLinear (recOfAlpha fallback guard3A0) (covLane j.val) (covRow j.val) rnd ^ m
  | 0, _ => by
      rcases sSlice_zero_eval fallback rnd hr with ⟨hB, hE⟩
      exact ⟨hB, fun j => by rw [hE j]; split_ifs <;> simp⟩
  | m + 1, hm => by
      rcases sSlice_eval fallback rnd hr m (by omega) with ⟨hprevB, hprevEq⟩
      rcases sRnd_checks with ⟨_, _, _, _, hpow⟩
      let qTbl := [guard3QPowRnd0, guard3QPowRnd1, guard3QPowRnd2, guard3QPowRnd3, guard3QPowRnd4,
        guard3QPowRnd5, guard3QPowRnd6, guard3QPowRnd7, guard3QPowRnd8, guard3QPowRnd9].getD rnd (.leaf [])
      have hstep := powStepTerms_sound fallback rnd hr
        (sSlice rnd m) (sSlice rnd (m + 1))
        [qTbl.getD 0 (4 * m), qTbl.getD 0 (4 * m + 1), qTbl.getD 0 (4 * m + 2), qTbl.getD 0 (4 * m + 3)]
        hprevB (fun j h28 => by rw [hprevEq j, if_pos h28])
        (fun l => by
          have hp := hpow ⟨rnd, hr⟩ ⟨m, by omega⟩ l
          have hnext : (sSlice rnd (m + 1)).getD l.val 0 = (sRndTbl rnd).getD 0 (4 * (m + 1) + l.val) :=
            sSlice_getD rnd (m + 1) l
          have hq : ([qTbl.getD 0 (4 * m), qTbl.getD 0 (4 * m + 1), qTbl.getD 0 (4 * m + 2),
              qTbl.getD 0 (4 * m + 3)]).getD l.val 0 = qTbl.getD 0 (4 * m + l.val) := by
            fin_cases l <;> rfl
          rw [hnext, hq]; exact hp)
      refine ⟨hstep.1, fun j => ?_⟩
      by_cases h28 : covLane j.val = 28
      · rw [if_pos h28]; exact hstep.2.1 j h28
      · rw [if_neg h28, hstep.2.2 j h28, hprevEq j, if_neg h28, pow_succ]
        ring

private theorem succCarryNat_cast (fallback : QM31 × QM31) :
    ∀ k : ℕ, qNatToQM31 (succCarryNat k) =
      qEvalM (limbVec48Of (x0Alpha guard3A0)) (qSuccCarry k)
  | 0 => by simp [succCarryNat, qSuccCarry, q4One_cast]
  | k + 1 => by
      simp only [succCarryNat, qSuccCarry, q4Mul_cast, map_mul, succCarryNat_cast fallback k]
      congr 1
      split_ifs with h
      · rw [qEvalM_qAlpha_of_x]; rfl
      · simp [q4Zero_cast]

private theorem rwPtNat_cast (fallback : QM31 × QM31) (kind : ℕ) (c : Fin 10) :
    qNatToQM31 (rwPtNat kind c.val) =
      qEvalM (limbVec48Of (x0Alpha guard3A0))
        (match kind with | 1 => qAlpha c | 2 => qSuccPoint c | _ => qXor12Point c) := by
  match kind with
  | 1 =>
    simp only [rwPtNat]
    rw [qEvalM_qAlpha_of_x]; rfl
  | 2 =>
    simp only [rwPtNat, succPtNat, qSuccPoint, q4Sub_cast, q4Add_cast, q4Mul_cast,
      map_sub, map_add, map_mul, succCarryNat_cast fallback, qEvalM_qAlpha_of_x]
    rfl
  | 0 | 3 | _ + 4 =>
    simp only [rwPtNat, xor12PtNat, qXor12Point]
    by_cases h : c.val = 7 ∨ c.val = 6
    · have hb : (c.val == 7 || c.val == 6) = true := by
        rcases h with h7 | h6
        · simp [h7]
        · simp [h6]
      rw [if_pos hb, if_pos h, q4Sub_cast, q4One_cast, map_sub, map_one, qEvalM_qAlpha_of_x]; rfl
    · have hb : (c.val == 7 || c.val == 6) = false := by
        push_neg at h; simp [h.1, h.2]
      rw [if_neg (by simp [hb]), if_neg h, qEvalM_qAlpha_of_x]; rfl

private theorem rw0ValNat_cast (fallback : QM31 × QM31) (kind : Fin 4) :
    qNatToQM31 (rw0ValNat (kind.val + 1)) =
      rawWeight (recOfAlpha fallback guard3A0) ⟨kind.val + 1, by omega⟩ 0 := by
  have hfold : ∀ (k : ℕ) (ptsQ : Fin 10 → ChalQPoly),
      (∀ c : Fin 10, qNatToQM31 (rwPtNat k c.val) = qEvalM (limbVec48Of (x0Alpha guard3A0)) (ptsQ c)) →
      ∀ (m : ℕ) (hm : m ≤ 10),
        qNatToQM31 ((List.range m).foldl (fun acc j => q4Mul acc (q4Sub q4One (rwPtNat k j))) q4One) =
          ∏ i : Fin m, (1 - qEvalM (limbVec48Of (x0Alpha guard3A0)) (ptsQ ⟨i.val, by omega⟩)) := by
    intro k ptsQ hpts m
    induction m with
    | zero => intro _; simp [q4One_cast]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          q4Mul_cast, q4Sub_cast, q4One_cast, ih (by omega), Fin.prod_univ_castSucc,
          hpts ⟨m, by omega⟩]
      rfl
  have hN : ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) →
      rw0ValNat k = (List.range 10).foldl (fun acc j => q4Mul acc (q4Sub q4One (rwPtNat k j))) q4One := by
    have h : ∀ (f : ℕ → Q4) (m : ℕ), (m = 1 ∨ m = 2 ∨ m = 3) →
        (match m with | 1 | 2 | 3 => f m | _ => q4One) = f m :=
      fun f m hm => by rcases hm with rfl | rfl | rfl <;> rfl
    exact fun k hk => h (fun k => (List.range 10).foldl (fun acc j => q4Mul acc (q4Sub q4One (rwPtNat k j))) q4One) k hk
  fin_cases kind <;> dsimp only
  · change qNatToQM31 (rw0ValNat 1) = rawWeight (issuedOf fallback (x0Alpha guard3A0)) ⟨1, by decide⟩ 0
    rw [rawWeight_eval_1, hN 1 (Or.inl rfl)]
    unfold qEqPoly
    rw [hfold 1 qAlpha (fun c => rwPtNat_cast fallback 1 c) 10 le_rfl, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Nat.zero_testBit]
  · change qNatToQM31 (rw0ValNat 2) = rawWeight (issuedOf fallback (x0Alpha guard3A0)) ⟨2, by decide⟩ 0
    rw [rawWeight_eval_2, hN 2 (Or.inr (Or.inl rfl))]
    unfold qEqPoly
    rw [hfold 2 qSuccPoint (fun c => rwPtNat_cast fallback 2 c) 10 le_rfl, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Nat.zero_testBit]
  · change qNatToQM31 (rw0ValNat 3) = rawWeight (issuedOf fallback (x0Alpha guard3A0)) ⟨3, by decide⟩ 0
    rw [rawWeight_eval_3, hN 3 (Or.inr (Or.inr rfl))]
    unfold qEqPoly
    rw [hfold 3 qXor12Point (fun c => rwPtNat_cast fallback 3 c) 10 le_rfl, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Nat.zero_testBit]
  · change qNatToQM31 (rw0ValNat 4) = rawWeight (issuedOf fallback (x0Alpha guard3A0)) ⟨4, by decide⟩ 0
    have htau0 : tau (0 : Fin 1024).val = (0 : Fin 1024).val := by rw [← tauNat_eq]; rfl
    rw [rawWeight_eval_4 fallback (x0Alpha guard3A0) 0 0 htau0]
    simp [rw0ValNat, qExtraPoly, q4One_cast]

private theorem rwFinal_eval (fallback : QM31 × QM31) :
    (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (guard3InactTowerTbl.getD l.val 0) = true) ∧
    (∀ (kind : Fin 4) (l : Fin 4), checkSlotBounds32 guard3Hi32 (guard3RFinal (kind.val + 1) l.val) = true) ∧
    ∀ (kind : Fin 4) (j : Fin 1272),
      qSlot ((List.range 4).map fun l => guard3RFinal (kind.val + 1) l) j =
        rawWeight (recOfAlpha fallback guard3A0) ⟨kind.val + 1, by omega⟩
          ⟨covRow j.val, by unfold covRow; omega⟩ * tower ⟨covBeta j.val, by unfold covBeta; omega⟩ := by
  have hrw := guard3RW_ok
  unfold AspisG36.Guard3EvalCert.checkRW at hrw
  simp (disch := decide) only [allRange_zero_and_eq, allRange_zero_and_right, Nat.reduceAdd] at hrw
  simp only [Bool.and_eq_true, and_true] at hrw
  have hTB : ∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (guard3TowerBaseTbl.getD l.val 0) = true := fun l =>
    allRange_spec hrw.1.1.1.1.1.1.1.1 l.val (Nat.zero_le _) (by simpa using l.isLt)
  have hIT : ∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (guard3InactTowerTbl.getD l.val 0) = true := fun l =>
    allRange_spec hrw.1.1.1.1.1.1.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt)
  have hR4B : ∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (guard3R4Tbl.getD l.val 0) = true := fun l =>
    allRange_spec hrw.1.1.1.1.1.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt)
  -- Helper induction for kinds 1, 2, 3
  have hKind123 : ∀ (k : ℕ) (rk qrk : BTree ℕ) (ptsQ : Fin 10 → ChalQPoly),
      (∀ c : Fin 10, qNatToQM31 (rwPtNat k c.val) = qEvalM (limbVec48Of (x0Alpha guard3A0)) (ptsQ c)) →
      (∀ l : Fin 4, rk.getD 0 l.val = guard3TowerBaseTbl.getD l.val 0) →
      (∀ (step : Fin 10) (l : Fin 4),
        checkMaskedEq guard3Hi32 guard3Hi48
          (bitMulTerms (rwPtNat k step.val) (q4Sub q4One (rwPtNat k step.val)) step.val
            [rk.getD 0 (4 * step.val), rk.getD 0 (4 * step.val + 1),
             rk.getD 0 (4 * step.val + 2), rk.getD 0 (4 * step.val + 3)] l.val)
          (rk.getD 0 (4 * (step.val + 1) + l.val)) (qrk.getD 0 (4 * step.val + l.val)) = true) →
      (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (rk.getD 0 (40 + l.val)) = true) ∧
      ∀ j : Fin 1272,
        qSlot ((List.range 4).map fun l => rk.getD 0 (40 + l)) j =
          qEvalM (limbVec48Of (x0Alpha guard3A0)) (qEqPoly (covRow j.val) ptsQ) *
            tower ⟨covBeta j.val, by unfold covBeta; omega⟩ := by
    intro k rk qrk ptsQ hpts h0 hsteps
    let rSl : ℕ → List ℕ := fun s =>
      [rk.getD 0 (4 * s), rk.getD 0 (4 * s + 1), rk.getD 0 (4 * s + 2), rk.getD 0 (4 * s + 3)]
    have hrSl_getD : ∀ (s : ℕ) (l : Fin 4), (rSl s).getD l.val 0 = rk.getD 0 (4 * s + l.val) := by
      intro s l; fin_cases l <;> rfl
    have hind : ∀ (s : ℕ) (hs : s ≤ 10),
        (∀ l : Fin 4, checkSlotBounds32 guard3Hi32 ((rSl s).getD l.val 0) = true) ∧
        ∀ j : Fin 1272,
          qSlot (rSl s) j =
            (∏ i : Fin s, if (covRow j.val).testBit (9 - i.val) then
              qEvalM (limbVec48Of (x0Alpha guard3A0)) (ptsQ ⟨i.val, by omega⟩)
            else 1 - qEvalM (limbVec48Of (x0Alpha guard3A0)) (ptsQ ⟨i.val, by omega⟩)) *
            tower ⟨covBeta j.val, by unfold covBeta; omega⟩ := by
      intro s
      induction s with
      | zero =>
        intro _
        have hget : ∀ l : Fin 4, (rSl 0).getD l.val 0 = guard3TowerBaseTbl.getD l.val 0 := fun l => by
          rw [hrSl_getD 0 l]; simpa using h0 l
        refine ⟨fun l => by rw [hget l]; exact hTB l, fun j => ?_⟩
        have hq : qSlot (rSl 0) j = qSlot guard3TowerBaseTbl j :=
          qm31_ext_limb fun l => by rw [limb_qSlot, limb_qSlot, hget l]
        rw [hq, towerBasePack_eval]; simp
      | succ s ih =>
        intro hs
        rcases ih (by omega) with ⟨hprevB, hprevEq⟩
        let qSl := [qrk.getD 0 (4 * s), qrk.getD 0 (4 * s + 1), qrk.getD 0 (4 * s + 2), qrk.getD 0 (4 * s + 3)]
        have hstep := bitMulTerms_sound (rwPtNat k s) (q4Sub q4One (rwPtNat k s)) s (by omega)
          (rSl s) (rSl (s + 1)) qSl hprevB (fun l => by
            rw [hrSl_getD (s + 1) l]
            have hq : qSl.getD l.val 0 = qrk.getD 0 (4 * s + l.val) := by fin_cases l <;> rfl
            rw [hq]; exact hsteps ⟨s, by omega⟩ l)
        refine ⟨hstep.1, fun j => ?_⟩
        rw [hstep.2 j, hprevEq j, q4Sub_cast, q4One_cast, hpts ⟨s, by omega⟩, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hb : bitNat (covRow j.val) s = (covRow j.val).testBit (9 - s) := rfl
        rw [hb]; split_ifs <;> ring
    rcases hind 10 le_rfl with ⟨h10B, h10Eq⟩
    refine ⟨fun l => by rw [← hrSl_getD 10 l]; exact h10B l, fun j => ?_⟩
    have hq : qSlot ((List.range 4).map fun l => rk.getD 0 (40 + l)) j = qSlot (rSl 10) j :=
      qm31_ext_limb fun l => by
        rw [limb_qSlot, limb_qSlot, hrSl_getD 10 l]
        fin_cases l <;> rfl
    rw [hq, h10Eq j]
    refine congrArg (· * tower _) ?_
    unfold qEqPoly; rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h1 := hKind123 1 guard3RK1 guard3QRK1 qAlpha (fun c => rwPtNat_cast fallback 1 c)
    (fun l => by simpa [beq_iff_eq] using allRange_spec hrw.1.1.1.1.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt))
    (fun s l => by
      have hs := allRange_spec hrw.1.1.1.1.2 s.val (Nat.zero_le _) (by simpa using s.isLt)
      unfold guard3RWStepPred1 at hs
      exact allRange_spec hs l.val (Nat.zero_le _) (by simpa using l.isLt))
  have h2 := hKind123 2 guard3RK2 guard3QRK2 qSuccPoint (fun c => rwPtNat_cast fallback 2 c)
    (fun l => by simpa [beq_iff_eq] using allRange_spec hrw.1.1.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt))
    (fun s l => by
      have hs := allRange_spec hrw.1.1.2 s.val (Nat.zero_le _) (by simpa using s.isLt)
      unfold guard3RWStepPred2 at hs
      exact allRange_spec hs l.val (Nat.zero_le _) (by simpa using l.isLt))
  have h3 := hKind123 3 guard3RK3 guard3QRK3 qXor12Point (fun c => rwPtNat_cast fallback 3 c)
    (fun l => by simpa [beq_iff_eq] using allRange_spec hrw.1.2 l.val (Nat.zero_le _) (by simpa using l.isLt))
    (fun s l => by
      have hs := allRange_spec hrw.2 s.val (Nat.zero_le _) (by simpa using s.isLt)
      unfold guard3RWStepPred3 at hs
      exact allRange_spec hs l.val (Nat.zero_le _) (by simpa using l.isLt))
  refine ⟨hIT, fun kind l => ?_, fun kind j => ?_⟩
  · fin_cases kind <;> dsimp only
    · exact h1.1 l
    · exact h2.1 l
    · exact h3.1 l
    · exact hR4B l
  · have hrec : recOfAlpha fallback guard3A0 = issuedOf fallback (x0Alpha guard3A0) := rfl
    rw [hrec]
    fin_cases kind <;> dsimp only
    · have h1f : (⟨0 + 1, by omega⟩ : Fin 7) = ⟨1, by decide⟩ := rfl
      rw [h1f, rawWeight_eval_1]; exact h1.2 j
    · have h2f : (⟨1 + 1, by omega⟩ : Fin 7) = ⟨2, by decide⟩ := rfl
      rw [h2f, rawWeight_eval_2]; exact h2.2 j
    · have h3f : (⟨2 + 1, by omega⟩ : Fin 7) = ⟨3, by decide⟩ := rfl
      rw [h3f, rawWeight_eval_3]; exact h3.2 j
    · have h4f : (⟨3 + 1, by omega⟩ : Fin 7) = ⟨4, by decide⟩ := rfl
      rw [h4f]
      have hlt : ∀ l : Fin 4, ∀ k : Fin 1272, extraLimb k.val l.val < 2 ^ 80 := by
        intro l k; unfold extraLimb
        cases invTau56 (covRow k.val) with
        | none => positivity
        | some d =>
          unfold q4Limb q4Mul addP subP mulP
          fin_cases l <;> exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
      apply qm31_ext_limb; intro l
      rw [limb_qSlot]
      have hget : (((List.range 4).map fun l => guard3RFinal 4 l).getD l.val 0) = extraPack l.val := by
        fin_cases l <;> rfl
      rw [hget, extraPack, slot_packRange_zero (by decide) _ (hlt l) j]
      set rowF : Fin 1024 := ⟨covRow j.val, by unfold covRow; omega⟩
      have hinv := invTau56_check rowF
      unfold extraLimb
      cases hopt : invTau56 rowF.val with
      | some d =>
        rw [hopt] at hinv
        rcases hinv with ⟨hd56, htau_eq, _⟩
        have htau : tau (⟨d, by omega⟩ : Fin 1024).val = rowF.val := by
          rw [← tauNat_eq ⟨d, by omega⟩]; exact htau_eq
        rw [rawWeight_eval_4 fallback (x0Alpha guard3A0) ⟨d, by omega⟩ rowF htau]
        rw [q4Limb_cast, q4Mul_cast, towerNat_cast ⟨covBeta j.val, by unfold covBeta; omega⟩]
        congr 2
        unfold qExtraPoly
        by_cases hd28 : d < 28
        · simp only [hd28, ↓reduceIte, map_pow, q4Pow_cast, qEvalM_qAlpha_of_x]; rfl
        · simp only [hd28, ↓reduceIte, hd56, map_pow, q4Pow_cast, qEvalM_qAlpha_of_x]; rfl
      | none =>
        rw [hopt] at hinv
        -- Since `tau` is a bijection on `Fin 1024`, find `d0 : Fin 1024` with `tau d0 = rowF`, so `d0 ≥ 56`!
        have hex : ∃ d0 : Fin 1024, tau d0.val = rowF.val := by
          -- Explicit base-4 inverse of `perm = [3, 4, 2, 0, 1]` is `[3, 4, 2, 0, 1]` (Wait: inv of [3,4,2,0,1] is [3,4,2,0,1] -> inv[3]=0, inv[4]=1, inv[2]=2, inv[0]=3, inv[1]=4: it IS an involution!)
          let d0 : Fin 1024 := ⟨tauNat rowF.val, by
            have h : allRange (fun k => tauNat k < 1024) 0 1024 = true := by decide
            exact of_decide_eq_true (allRange_spec h rowF.val (Nat.zero_le _) (by simpa using rowF.isLt))⟩
          have hinv2 : tauNat d0.val = rowF.val := by
            have h : allRange (fun k => tauNat (tauNat k) == k) 0 1024 = true := by decide
            simpa [beq_iff_eq] using allRange_spec h rowF.val (Nat.zero_le _) (by simpa using rowF.isLt)
          exact ⟨d0, by rw [← tauNat_eq d0]; exact hinv2⟩
        rcases hex with ⟨d0, hd0⟩
        have hge56 : ¬ d0.val < 56 := by
          intro hlt56
          have := hinv ⟨d0.val, hlt56⟩
          rw [tauNat_eq d0] at this
          exact this hd0
        rw [rawWeight_eval_4 fallback (x0Alpha guard3A0) d0 rowF hd0]
        unfold qExtraPoly
        have hge28 : ¬ d0.val < 28 := by omega
        simp only [hge28, hge56, ↓reduceIte, map_zero, zero_mul, Nat.cast_zero]
        fin_cases l <;> rfl

/-! ## 5. Assembly of `guard3ARow coord` = `coverageColumn (recOfAlpha fallback guard3A0) j coord` -/

def guard3ARow (coord : Fin 1272) : ℕ :=
  if coord.val < 636 then guard3ARows0.getD 0 coord.val
  else guard3ARows1.getD 0 (coord.val - 636)

private theorem guard3ARow_bounds (coord : Fin 1272) :
    guard3ARow coord >>> (80 * 1272) = 0 ∧ guard3ARow coord &&& hiMaskFast 1272 32 = 0 := by
  have hA0 : checkARows 1272 636 guard3Hi32 guard3ARows0 = true := by
    have h := guard3ARows0_ok
    unfold guard3ARows0_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
    exact h
  have hA1 : checkARows 1272 636 guard3Hi32 guard3ARows1 = true := by
    have h := guard3ARows1_ok
    unfold guard3ARows1_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
    exact h
  unfold guard3ARow
  by_cases hc : coord.val < 636
  · rw [if_pos hc]
    exact checkARows_spec guard3ARows0 hA0 coord.val hc
  · rw [if_neg hc]
    exact checkARows_spec guard3ARows1 hA1 (coord.val - 636) (by omega)

private theorem sem0Q4_cast (fallback : QM31 × QM31) (lane : ℕ) (row : Fin 1024) :
    qNatToQM31 (sem0Q4 lane row.val) = semantics (recOfAlpha fallback guard3A0) lane row.val 0 := by
  unfold sem0Q4 semantics
  by_cases h28 : lane = 28
  · simp only [h28, beq_self_eq_true, ↓reduceIte]
    have hinv := invTau56_check row
    cases hopt : invTau56 row.val with
    | some d =>
      rw [hopt] at hinv
      rcases hinv with ⟨hd56, htau_eq, huniq⟩
      rw [Finset.sum_eq_single ⟨d, hd56⟩]
      · have htau : tau d = row.val := by rw [← tauNat_eq ⟨d, by omega⟩]; exact htau_eq
        simp only [htau, ↓reduceIte]
        by_cases hk : d % 28 = 0
        · simp only [hk, beq_self_eq_true, ↓reduceIte]; apply qm31_ext_limb; intro l; fin_cases l <;> simp [qNatToQM31, limb]
        · simp only [beq_iff_eq, hk, ↓reduceIte]; apply qm31_ext_limb; intro l; fin_cases l <;> simp [qNatToQM31, limb]
      · intro b _ hb
        have hne : tau b.val ≠ row.val := by
          intro htau
          have htn : tauNat b.val = row.val := by rw [tauNat_eq ⟨b.val, by omega⟩]; exact htau
          exact hb (Fin.ext (huniq b htn))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | none =>
      rw [hopt] at hinv
      rw [q4Zero_cast]
      symm
      apply Finset.sum_eq_zero; intro b _
      have hne : tau b.val ≠ row.val := by
        rw [← tauNat_eq ⟨b.val, by omega⟩]; exact hinv b
      simp [hne]
  · simp only [beq_iff_eq, h28, ↓reduceIte, q4Scale_cast, semTowerNat_cast]
    congr 1
    have hfold : ∀ (m : ℕ) (hm : m ≤ 10),
        (((List.range m).foldl
          (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0 : ℕ) : M31) =
        ∑ j : Fin m, if bit row.val j.val then (semWeightNat lane j.val : M31) else 0 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        by_cases hb : bitNat row.val m = true
        · have hb' : bit row.val m = true := hb
          rw [if_pos hb, if_pos hb', natCast_modP, Nat.cast_add, ih (by omega)]
        · have hb' : bit row.val m = false := Bool.eq_false_iff.mpr hb
          rw [if_neg hb, if_neg (by simp [hb']), add_zero, ih (by omega)]
    have hm31_to_qm31 : ∀ (n : ℕ), (n : QM31) = qNatToQM31 (n, 0, 0, 0) := fun n => by
      apply qm31_ext_limb; intro l; fin_cases l <;> simp [qNatToQM31, limb]
    have hcast_eq : ∀ (a b : ℕ), ((a : M31) = (b : M31)) → (a : QM31) = (b : QM31) := by
      intro a b hab; rw [hm31_to_qm31 a, hm31_to_qm31 b]; apply qm31_ext_limb; intro l
      fin_cases l <;> simp [qNatToQM31, limb, hab]
    have hpow_eq : ((powP ((List.range 10).foldl
        (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0)
        (expNat lane) : ℕ) : QM31) =
        (∑ j : Fin 10, if bit row.val j.val then semanticWeight lane j.val else 0) ^ exponent lane := by
      have hexp : expNat lane = exponent lane := by unfold expNat exponent; by_cases h27 : lane = 27 <;> simp [h27]
      rw [hexp]
      have hm1 := powP_cast' ((List.range 10).foldl
        (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0)
        (exponent lane)
      rw [hfold 10 le_rfl] at hm1
      have hqm : ∀ (s : ℕ) (f : Fin 10 → ℕ),
          ((s : M31) = ∑ j : Fin 10, (f j : M31)) → (s : QM31) = ∑ j : Fin 10, (f j : QM31) := by
        intro s f hsf
        have h1 : (s : M31) = ((∑ j : Fin 10, f j : ℕ) : M31) := by simpa using hsf
        rw [hcast_eq s (∑ j : Fin 10, f j) h1, Nat.cast_sum]
      have hbase := hqm ((List.range 10).foldl
        (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0)
        (fun j => if bit row.val j.val then semWeightNat lane j.val else 0)
        (by rw [hfold 10 le_rfl]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp)
      have hsw : ∀ j : Fin 10, (if bit row.val j.val then (semWeightNat lane j.val : QM31) else 0) =
          if bit row.val j.val then semanticWeight lane j.val else 0 := by
        intro j; split_ifs
        · unfold semWeightNat semanticWeight; by_cases h27 : lane = 27 <;> simp [h27]
        · rfl
      have hbase' : (((List.range 10).foldl
          (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0 : ℕ) : QM31) =
          ∑ j : Fin 10, if bit row.val j.val then semanticWeight lane j.val else 0 := by
        rw [hbase]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hb <;> [simpa [hb] using hsw j; simp]
      rw [← hbase']
      have hp2 : ((powP ((List.range 10).foldl
          (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0)
          (exponent lane) : ℕ) : M31) =
          ((((List.range 10).foldl
            (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0) ^
            exponent lane : ℕ) : M31) := by
        rw [powP_cast', Nat.cast_pow]
      rw [hcast_eq _ _ hp2, Nat.cast_pow]
    have hmod_qm : ∀ u : ℕ, ((u % AspisG36.PackedCore.P : ℕ) : QM31) = (u : QM31) := fun u =>
      hcast_eq _ _ (natCast_modP u)
    rw [hmod_qm, Nat.cast_add, hpow_eq]
    by_cases h27 : lane = 27 <;> simp [h27]

private theorem lane28Pack_bounds (c4 l : ℕ) :
    checkSlotBounds32 guard3Hi32 (lane28Pack c4 l) = true := by
  have hlt : ∀ j : Fin 1272, lane28Limb c4 j.val l < 2 ^ 32 := by
    intro j; unfold lane28Limb
    split_ifs
    · cases invTau56 (covRow j.val) with
      | none => positivity
      | some d =>
        dsimp only
        split
        · unfold q4Limb q4Scale mulP
          cases l with
          | zero => exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
          | succ l => cases l with
            | zero => exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
            | succ l => cases l with
              | zero => exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
              | succ _ => exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
        · positivity
    · positivity
  have hlt80 : ∀ j : Fin 1272, lane28Limb c4 j.val l < 2 ^ 80 := fun j =>
    (hlt j).trans (by norm_num)
  have htop : lane28Pack c4 l >>> (80 * 1272) = 0 := by
    rw [lane28Pack, packRange_eq_packFin _ 0 1272 (by decide), Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (packFin_lt _ (fun j => by simpa using hlt80 j))
  have hhi : lane28Pack c4 l &&& guard3Hi32 = 0 := by
    rw [guard3Hi32, hiMaskFast_eq (by decide)]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit, lane28Pack, packRange_eq_packFin _ 0 1272 (by decide),
        testBit_packFin _ (fun j => by simpa using hlt80 j)]
    by_cases hk : k / 80 < 1272
    · rw [dif_pos hk]
      have hhi_lt : (2 ^ (80 - 32) - 1) * 2 ^ 32 < 2 ^ 80 := by norm_num
      unfold hiMask
      rw [testBit_packFin _ (fun _ => hhi_lt), dif_pos hk]
      by_cases hmod : k % 80 < 32
      · rw [Nat.mul_comm, Nat.testBit_two_pow_mul, decide_eq_false (by omega), Bool.false_and, Bool.and_false]
      · have hzero : (lane28Limb c4 (0 + k / 80) l).testBit (k % 80) = false := by
          apply Nat.testBit_lt_two_pow
          have h1 := hlt ⟨k / 80, hk⟩
          simpa using h1.trans_le (Nat.pow_le_pow_right (by omega) (show 32 ≤ k % 80 by omega))
        rw [hzero, Bool.false_and]
    · rw [dif_neg hk, Bool.false_and]
  unfold checkSlotBounds32; simp [htop, hhi]

private theorem lane28Pack_eval (fallback : QM31 × QM31) (c4 : Fin 271) (hc4 : 0 < c4.val)
    (l : Fin 4) (j : Fin 1272) :
    ((slot (lane28Pack c4.val l.val) j.val : ℕ) : M31) =
      if covLane j.val = 28 then
        limb (balancedSemantics (recOfAlpha fallback guard3A0) 28
          ⟨covRow j.val, by unfold covRow; omega⟩ c4 *
          tower ⟨covBeta j.val, by unfold covBeta; omega⟩) l
      else 0 := by
  have hlt : ∀ k : Fin 1272, lane28Limb c4.val k.val l.val < 2 ^ 80 := by
    intro k; unfold lane28Limb
    split_ifs
    · cases invTau56 (covRow k.val) with
      | none => positivity
      | some d =>
        dsimp only
        split
        · unfold q4Limb q4Scale mulP; fin_cases l <;> exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
        · positivity
    · positivity
  rw [lane28Pack, slot_packRange_zero (by decide) _ hlt j]
  unfold lane28Limb
  by_cases h28 : covLane j.val = 28
  · rw [if_pos (by simp [h28]), if_pos h28]
    set rowF : Fin 1024 := ⟨covRow j.val, by unfold covRow; omega⟩
    have hsem0 : semantics (recOfAlpha fallback guard3A0) 28 0 c4 = 0 := by
      unfold semantics; simp only [↓reduceIte]
      apply Finset.sum_eq_zero; intro b _
      by_cases ht : tau b.val = 0
      · have hb0 : b.val = 0 := by
          have hinv0 := invTau56_check 0
          have h0 : invTau56 (0 : Fin 1024).val = some 0 := by decide
          rw [h0] at hinv0
          exact hinv0.2.2 b (by rw [tauNat_eq ⟨b.val, by omega⟩]; exact ht)
        simp [ht, hb0, show c4.val ≠ 0 by omega]
      · simp [ht]
    have hbal : balancedSemantics (recOfAlpha fallback guard3A0) 28 rowF c4 =
        semantics (recOfAlpha fallback guard3A0) 28 rowF.val c4 := by
      unfold balancedSemantics; split_ifs <;> simp [hsem0]
    rw [hbal]
    have hinv := invTau56_check rowF
    cases hopt : invTau56 rowF.val with
    | some d =>
      rw [hopt] at hinv
      rcases hinv with ⟨hd56, htau_eq, huniq⟩
      unfold semantics
      rw [if_pos rfl, Finset.sum_eq_single ⟨d, hd56⟩]
      · have htau : tau d = rowF.val := by rw [← tauNat_eq ⟨d, by omega⟩]; exact htau_eq
        simp only [htau, ↓reduceIte, show c4.val ≠ 0 by omega]
        by_cases hcond : 0 < d % 28 ∧ c4.val = 1 + 27 * (8 + d / 28) + d % 28 - 1
        · have hb : (0 < d % 28 && c4.val == 1 + 27 * (8 + d / 28) + d % 28 - 1) = true := by
            simp [hcond.1, hcond.2]
          rw [if_pos hb, if_pos hcond, q4Limb_cast, q4Scale_cast, towerNat_cast ⟨covBeta j.val, by unfold covBeta; omega⟩]
          by_cases hi8 : 8 + d / 28 = 8 <;> simp [hi8]
        · have hb : (0 < d % 28 && c4.val == 1 + 27 * (8 + d / 28) + d % 28 - 1) = false := by
            by_cases h1 : 0 < d % 28
            · have h2 : c4.val ≠ 1 + 27 * (8 + d / 28) + d % 28 - 1 := fun heq => hcond ⟨h1, heq⟩
              simp [h1, h2]
            · simp [h1]
          rw [if_neg (by simp [hb]), if_neg hcond, zero_mul, Nat.cast_zero]; fin_cases l <;> rfl
      · intro b _ hb
        have hne : tau b.val ≠ rowF.val := by
          intro htau; exact hb (Fin.ext (huniq b (by rw [tauNat_eq ⟨b.val, by omega⟩]; exact htau)))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | none =>
      rw [hopt] at hinv
      unfold semantics; rw [if_pos rfl]
      rw [Finset.sum_eq_zero, zero_mul, Nat.cast_zero]
      · fin_cases l <;> rfl
      · intro b _
        have hne : tau b.val ≠ rowF.val := by rw [← tauNat_eq ⟨b.val, by omega⟩]; exact hinv b
        simp [hne]
  · rw [if_neg (by simp [h28]), if_neg h28, Nat.cast_zero]

private theorem semantics_pos_eq (rec : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (lane row : ℕ) (c4 : Fin 271) (rnd k : ℕ)
    (hln28 : lane ≠ 28) (hc4 : c4.val ≠ 0)
    (hrnd : rnd = (c4.val - 1) / 27) (hk : k = (c4.val - 1) % 27 + 1) :
    semantics rec lane row c4 =
      semanticPrefix rec row rnd * semanticTower lane *
        ((if bit row rnd then 0 else polyCoefficient rec lane row rnd k) +
         (if bit row rnd then polyCoefficient rec lane row rnd (k - 1)
          else -polyCoefficient rec lane row rnd (k - 1))) := by
  subst hrnd; subst hk; unfold semantics; rw [ite_eq_right hln28, ite_eq_right hc4]

private theorem limb_add' (a b : QM31) (l : Fin 4) : limb (a + b) l = limb a l + limb b l := by
  fin_cases l <;> rfl

private theorem limb_sub' (a b : QM31) (l : Fin 4) : limb (a - b) l = limb a l - limb b l := by
  fin_cases l <;> rfl

private theorem limb_neg' (a : QM31) (l : Fin 4) : limb (-a) l = -limb a l := by
  fin_cases l <;> rfl

private theorem limb_zero' (l : Fin 4) : limb (0 : QM31) l = 0 := by
  fin_cases l <;> rfl

private theorem limb_nat' (c : ℕ) (w : QM31) (l : Fin 4) : limb ((c : QM31) * w) l = (c : M31) * limb w l := by
  have hc : (c : QM31) = qNatToQM31 (c, 0, 0, 0) := by
    apply qm31_ext_limb; intro k; fin_cases k <;> simp [qNatToQM31, limb]
  rw [hc, ← qMulCoeff_sum_eq, Fin.sum_univ_four]
  fin_cases l <;> simp [qMulCoeff, AspisG36.PackedCore.P]

private theorem sGet05_eq_sSlice (rnd m l : ℕ) (hr : rnd ≤ 5) (hl : l < 4) :
    sGet05 rnd m l = (sSlice rnd m).getD l 0 := by
  rw [sSlice_getD rnd m ⟨l, hl⟩]
  interval_cases rnd <;> rfl

private theorem sGet59_eq_sSlice (rnd m l : ℕ) (hr1 : 5 ≤ rnd) (hr2 : rnd < 10) (hl : l < 4) :
    sGet59 rnd m l = (sSlice rnd m).getD l 0 := by
  rw [sSlice_getD rnd m ⟨l, hl⟩]
  interval_cases rnd <;> rfl

private theorem guard3ARow_eval_c0 (fallback : QM31 × QM31) (coord j : Fin 1272)
    (hlt4 : coord.val < 4) :
    ((slot (guard3ARow coord) j.val : ℕ) : M31) =
      coverageColumn (recOfAlpha fallback guard3A0) j coord := by
  have hcell : coverageCell j = (covLane j.val, ⟨covRow j.val, by unfold covRow; omega⟩,
      ⟨covBeta j.val, by unfold covBeta; omega⟩) := by
    unfold coverageCell covLane covRow covBeta covEntry
    have hc := covTree_eq_coverage j
    refine Prod.ext (by simp [hc]) (Prod.ext (Fin.ext (by simp [hc])) (Fin.ext (by simp [hc])))
  unfold coverageColumn; rw [hcell]; dsimp only
  set ln := covLane j.val
  set rowF : Fin 1024 := ⟨covRow j.val, by unfold covRow; omega⟩
  set betaF : Fin 4 := ⟨covBeta j.val, by unfold covBeta; omega⟩
  have hinact_iff : inactive (recOfAlpha fallback guard3A0) rowF ↔ isInactNat rowF.val = true := by
    rw [show recOfAlpha fallback guard3A0 = issuedOf fallback (x0Alpha guard3A0) from rfl,
      issuedOf_inactive_iff fallback (x0Alpha guard3A0) rowF, isInactNat_iff_mem rowF]
  have hlt1084 : coord.val < 1084 := by omega
  rw [dif_pos hlt1084]
  have he0 := guard3EvalA0_c0_ok
  have hrow_eq : guard3ARow coord = covC0Pack coord.val := by
    unfold guard3ARow; rw [ite_eq_left (by omega)]
    simpa [beq_iff_eq] using allRange_spec he0 coord.val (Nat.zero_le _) (by simpa using hlt4)
  have hlt80 : ∀ k : Fin 1272, covC0Limb k.val coord.val < 2 ^ 80 := by
    intro k; unfold covC0Limb q4Limb q4Mul addP subP mulP
    have : coord.val = 0 ∨ coord.val = 1 ∨ coord.val = 2 ∨ coord.val = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> exact (Nat.mod_lt _ (by decide)).trans (by norm_num)
  rw [hrow_eq, covC0Pack, slot_packRange_zero (by decide) _ hlt80 j]
  have hc4 : (⟨coord.val / 4, by omega⟩ : Fin 271) = 0 := Fin.ext (by dsimp; omega)
  have hmod4 : (⟨coord.val % 4, by omega⟩ : Fin 4) = ⟨coord.val, hlt4⟩ := Fin.ext (by dsimp; omega)
  rw [hc4, hmod4]
  unfold covC0Limb balancedSemantics
  rw [q4Limb_cast _ ⟨coord.val, hlt4⟩, q4Mul_cast, towerNat_cast betaF]
  by_cases hi : isInactNat rowF.val = true
  · rw [ite_eq_left hi, ite_eq_left (hinact_iff.mpr hi), Pi.sub_apply, q4Sub_cast, sem0Q4_cast fallback ln rowF,
      show sem0Q4 (covLane j.val) 0 = sem0Q4 ln (0 : Fin 1024).val from rfl, sem0Q4_cast fallback ln 0,
      Fin.val_zero]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi (hinact_iff.mp h)), sem0Q4_cast fallback ln rowF]

private theorem asmRowTerms_bounds (sGet : ℕ → ℕ → ℕ → ℕ) (c4 : Fin 271) (lF : Fin 4)
    (hc4_pos : 0 < c4.val)
    (hsB : ∀ m : ℕ, m < 27 → checkSlotBounds32 guard3Hi32 (sGet ((c4.val - 1) / 27) m lF.val) = true)
    (hInactB : ∀ l : Fin 4, checkSlotBounds32 guard3Hi32 (guard3InactBaseTbl.getD l.val 0) = true) :
    (asmRowTerms sGet guard3InactBaseTbl c4.val lF.val).length ≤ 2048 ∧
    (∀ t ∈ asmRowTerms sGet guard3InactBaseTbl c4.val lF.val, t.1 < 2 ^ 31) ∧
    (∀ t ∈ asmRowTerms sGet guard3InactBaseTbl c4.val lF.val, checkSlotBounds32 guard3Hi32 t.2.1 = true) ∧
    (∀ t ∈ asmRowTerms sGet guard3InactBaseTbl c4.val lF.val, validMaskId t.2.2) := by
  have hP_lt : AspisG36.PackedCore.P < 2 ^ 31 := by decide
  set rnd := (c4.val - 1) / 27
  set k := (c4.val - 1) % 27 + 1
  have hrnd10 : rnd < 10 := by dsimp [rnd]; omega
  unfold asmRowTerms
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    have h1 : (if 217 ≤ c4.val then [(1, lane28Pack c4.val lF.val, MaskId.all)] else []).length ≤ 1 := by
      split_ifs <;> simp
    have h2 : ∀ lnIdx ∈ List.range 11,
        (let ln := covLaneOfIdx lnIdx; let e := expNat ln; let is27 := ln == 27; let w := semWeightNat ln rnd
         let t1 : List (ℕ × ℕ × MaskId) := if k ≤ e then [(mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k), sGet rnd (e - k) lF.val, .laneBit0 lnIdx rnd)] else []
         let t2 : List (ℕ × ℕ × MaskId) := if k - 1 ≤ e then [(mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1)), sGet rnd (e - (k - 1)) lF.val, .laneBit1 lnIdx rnd), (negP (mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))), sGet rnd (e - (k - 1)) lF.val, .laneBit0 lnIdx rnd)] else []
         let t3 : List (ℕ × ℕ × MaskId) := if is27 && k == 1 then [(1, sGet rnd 0 lF.val, .laneBit1 lnIdx rnd), (AspisG36.PackedCore.P - 1, sGet rnd 0 lF.val, .laneBit0 lnIdx rnd)] else []
         let r0a := if k ≤ e then q4Scale (mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k)) (s0ValNat is27 rnd (e - k)) else q4Zero
         let r0b := if k - 1 ≤ e then q4Sub r0a (q4Scale (mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))) (s0ValNat is27 rnd (e - (k - 1)))) else r0a
         let r0 := if is27 && k == 1 then q4Sub r0b (s0ValNat is27 rnd 0) else r0b
         let negR0 := q4Neg r0
         let t4 : List (ℕ × ℕ × MaskId) := if negR0 == q4Zero then [] else
           [(qMulCoeff negR0 lF.val 0, guard3InactBaseTbl.getD 0 0, .lane lnIdx),
            (qMulCoeff negR0 lF.val 1, guard3InactBaseTbl.getD 1 0, .lane lnIdx),
            (qMulCoeff negR0 lF.val 2, guard3InactBaseTbl.getD 2 0, .lane lnIdx),
            (qMulCoeff negR0 lF.val 3, guard3InactBaseTbl.getD 3 0, .lane lnIdx)]
         (t1 ++ t2 ++ t3 ++ t4).length) ≤ 9 := by
      intro _ _; simp only [List.length_append]
      have hite_le : ∀ {p : Prop} [Decidable p] {xs ys : List (ℕ × ℕ × MaskId)} {m : ℕ},
          xs.length ≤ m → ys.length ≤ m → (if p then xs else ys).length ≤ m := by
        intro p _ xs ys m hx hy; split_ifs <;> assumption
      exact Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add (hite_le (m := 1) (by simp) (by simp)) (hite_le (m := 2) (by simp) (by simp)))
          (hite_le (m := 2) (by simp) (by simp)))
        (hite_le (m := 4) (by simp) (by simp))
    have hfm_gen : ∀ (xs : List ℕ) (g : ℕ → List (ℕ × ℕ × MaskId)),
        (∀ x ∈ xs, (g x).length ≤ 9) → (xs.flatMap g).length ≤ xs.length * 9 := by
      intro xs g hg
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have ha := hg a (List.mem_cons_self ..)
        have htl := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))
        omega
    have hfm := hfm_gen (List.range 11) _ h2
    simp only [List.length_range] at hfm
    exact (Nat.add_le_add h1 hfm).trans (by decide)
  · intro t ht
    rw [List.mem_append] at ht
    rcases ht with h28 | hfm
    · split_ifs at h28
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h28; subst h28; dsimp only; decide
      · cases h28
    · rw [List.mem_flatMap] at hfm; rcases hfm with ⟨lnIdx, _, htmem⟩
      simp only [List.mem_append] at htmem
      rcases htmem with ((ht1 | ht2) | ht3) | ht4
      · split_ifs at ht1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1; subst ht1; dsimp only [mulP]
          exact (Nat.mod_lt _ (by decide)).trans hP_lt
        · cases ht1
      · split_ifs at ht2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2
          rcases ht2 with rfl | rfl <;> exact (Nat.mod_lt _ (by decide)).trans hP_lt
        · cases ht2
      · split_ifs at ht3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
          rcases ht3 with rfl | rfl <;> (dsimp only; decide)
        · cases ht3
      · generalize hb : (_ == q4Zero) = b at ht4
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht4
          rcases ht4 with rfl | rfl | rfl | rfl <;> exact (qMulCoeff_lt_P _ _ _).trans hP_lt
        · simp only [↓reduceIte] at ht4; cases ht4
  · intro t ht
    rw [List.mem_append] at ht
    rcases ht with h28 | hfm
    · split_ifs at h28
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h28; subst h28; exact lane28Pack_bounds _ _
      · cases h28
    · rw [List.mem_flatMap] at hfm; rcases hfm with ⟨lnIdx, hlnIdx, htmem⟩
      have hln11 : lnIdx < 11 := by simpa using hlnIdx
      have he26 : expNat (covLaneOfIdx lnIdx) ≤ 26 := by
        interval_cases lnIdx <;> decide
      simp only [List.mem_append] at htmem
      rcases htmem with ((ht1 | ht2) | ht3) | ht4
      · split_ifs at ht1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1; subst ht1; exact hsB _ (by omega)
        · cases ht1
      · split_ifs at ht2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2
          rcases ht2 with rfl | rfl <;> exact hsB _ (by omega)
        · cases ht2
      · split_ifs at ht3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
          rcases ht3 with rfl | rfl <;> exact hsB 0 (by omega)
        · cases ht3
      · generalize hb : (_ == q4Zero) = b at ht4
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht4
          rcases ht4 with rfl | rfl | rfl | rfl
          · exact hInactB 0
          · exact hInactB 1
          · exact hInactB 2
          · exact hInactB 3
        · simp only [↓reduceIte] at ht4; cases ht4
  · intro t ht
    rw [List.mem_append] at ht
    rcases ht with h28 | hfm
    · split_ifs at h28
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h28; subst h28; trivial
      · cases h28
    · rw [List.mem_flatMap] at hfm; rcases hfm with ⟨lnIdx, hlnIdx, htmem⟩
      have hln11 : lnIdx < 11 := by simpa using hlnIdx
      simp only [List.mem_append] at htmem
      rcases htmem with ((ht1 | ht2) | ht3) | ht4
      · split_ifs at ht1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1; subst ht1; exact ⟨by omega, hrnd10⟩
        · cases ht1
      · split_ifs at ht2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2
          rcases ht2 with rfl | rfl <;> exact ⟨by omega, hrnd10⟩
        · cases ht2
      · split_ifs at ht3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
          rcases ht3 with rfl | rfl <;> exact ⟨by omega, hrnd10⟩
        · cases ht3
      · generalize hb : (_ == q4Zero) = b at ht4
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht4
          rcases ht4 with rfl | rfl | rfl | rfl <;> exact show lnIdx < 12 by omega
        · simp only [↓reduceIte] at ht4; cases ht4

private theorem asmRowTerms_lane_zero (sGet : ℕ → ℕ → ℕ → ℕ) (rnd k : ℕ) (lF : Fin 4)
    (j : Fin 1272) (lnIdx : ℕ) (hne : covLane j.val ≠ covLaneOfIdx lnIdx) :
    ((let ln := covLaneOfIdx lnIdx; let e := expNat ln; let is27 := ln == 27; let w := semWeightNat ln rnd
      let t1 : List (ℕ × ℕ × MaskId) := if k ≤ e then
        let ck := mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k)
        [(ck, sGet rnd (e - k) lF.val, MaskId.laneBit0 lnIdx rnd)] else []
      let t2 : List (ℕ × ℕ × MaskId) := if k - 1 ≤ e then
        let ckm := mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))
        [(ckm, sGet rnd (e - (k - 1)) lF.val, MaskId.laneBit1 lnIdx rnd),
         (negP ckm, sGet rnd (e - (k - 1)) lF.val, MaskId.laneBit0 lnIdx rnd)] else []
      let t3 : List (ℕ × ℕ × MaskId) := if is27 && k == 1 then
        [(1, sGet rnd 0 lF.val, MaskId.laneBit1 lnIdx rnd),
         (AspisG36.PackedCore.P - 1, sGet rnd 0 lF.val, MaskId.laneBit0 lnIdx rnd)] else []
      let r0a := if k ≤ e then
        let ck := mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k)
        q4Scale ck (s0ValNat is27 rnd (e - k)) else q4Zero
      let r0b := if k - 1 ≤ e then
        let ckm := mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))
        q4Sub r0a (q4Scale ckm (s0ValNat is27 rnd (e - (k - 1)))) else r0a
      let r0 := if is27 && k == 1 then q4Sub r0b (s0ValNat is27 rnd 0) else r0b
      let negR0 := q4Neg r0
      let t4 : List (ℕ × ℕ × MaskId) := if negR0 == q4Zero then [] else
        [(qMulCoeff negR0 lF.val 0, guard3InactBaseTbl.getD 0 0, MaskId.lane lnIdx),
         (qMulCoeff negR0 lF.val 1, guard3InactBaseTbl.getD 1 0, MaskId.lane lnIdx),
         (qMulCoeff negR0 lF.val 2, guard3InactBaseTbl.getD 2 0, MaskId.lane lnIdx),
         (qMulCoeff negR0 lF.val 3, guard3InactBaseTbl.getD 3 0, MaskId.lane lnIdx)]
      t1 ++ t2 ++ t3 ++ t4).map fun t => ((t.1 : ℕ) : M31) *
        (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum = 0 := by
  have hne_b : (covLane j.val == covLaneOfIdx lnIdx) = false := beq_false_of_ne hne
  apply List.sum_eq_zero; intro x hx
  rw [List.mem_map] at hx; rcases hx with ⟨t, htmem, rfl⟩
  simp only [List.mem_append] at htmem
  rcases htmem with ((ht1 | ht2) | ht3) | ht4
  · split_ifs at ht1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1; subst ht1
      simp only [maskPred, hne_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_zero]
    · cases ht1
  · split_ifs at ht2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2
      rcases ht2 with rfl | rfl <;> simp only [maskPred, hne_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_zero]
    · cases ht2
  · split_ifs at ht3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
      rcases ht3 with rfl | rfl <;> simp only [maskPred, hne_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_zero]
    · cases ht3
  · generalize hb : (_ == q4Zero) = b at ht4
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht4
      rcases ht4 with rfl | rfl | rfl | rfl <;> simp only [maskPred, hne_b, Bool.false_eq_true, ↓reduceIte, mul_zero]
    · simp only [↓reduceIte] at ht4; cases ht4

private theorem asmRowTerms_row_part (fallback : QM31 × QM31) (sGet : ℕ → ℕ → ℕ → ℕ)
    (j : Fin 1272) (c4 : Fin 271) (lF : Fin 4) (idx : Fin 11)
    (hidx : covLaneOfIdx idx.val = covLane j.val) (hln28 : covLane j.val ≠ 28)
    (hc4_pos : 0 < c4.val)
    (hsGet : ∀ m l, m < 27 → l < 4 → sGet ((c4.val - 1) / 27) m l = (sSlice ((c4.val - 1) / 27) m).getD l 0) :
    (let ln := covLane j.val; let rnd := (c4.val - 1) / 27; let k := (c4.val - 1) % 27 + 1
     let e := expNat ln; let is27 := ln == 27; let w := semWeightNat ln rnd
     let t1 : List (ℕ × ℕ × MaskId) := if k ≤ e then [(mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k), sGet rnd (e - k) lF.val, .laneBit0 idx.val rnd)] else []
     let t2 : List (ℕ × ℕ × MaskId) := if k - 1 ≤ e then [(mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1)), sGet rnd (e - (k - 1)) lF.val, .laneBit1 idx.val rnd), (negP (mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))), sGet rnd (e - (k - 1)) lF.val, .laneBit0 idx.val rnd)] else []
     let t3 : List (ℕ × ℕ × MaskId) := if is27 && k == 1 then [(1, sGet rnd 0 lF.val, .laneBit1 idx.val rnd), (AspisG36.PackedCore.P - 1, sGet rnd 0 lF.val, .laneBit0 idx.val rnd)] else []
     (t1.map fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum +
     (t2.map fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum +
     (t3.map fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum) =
    limb (semantics (recOfAlpha fallback guard3A0) (covLane j.val) (covRow j.val) c4 *
      tower ⟨covBeta j.val, by unfold covBeta; omega⟩) lF := by
  dsimp only
  set ln := covLane j.val
  set rnd := (c4.val - 1) / 27
  set k := (c4.val - 1) % 27 + 1
  set betaF : Fin 4 := ⟨covBeta j.val, by unfold covBeta; omega⟩
  have hrnd10 : rnd < 10 := by dsimp [rnd]; omega
  have he_eq : expNat ln = exponent ln := by unfold expNat exponent; by_cases h27 : ln = 27 <;> simp [h27]
  have he26 : exponent ln ≤ 26 := by
    have := covLane_mem_covLanes j
    simp only [covLanes, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [ln, h, exponent]
  have hsw_eq : (semWeightNat ln rnd : QM31) = semanticWeight ln rnd := by
    unfold semWeightNat semanticWeight; by_cases h27 : ln = 27 <;> simp [h27]
  have hs_slot : ∀ m : ℕ, m < 27 →
      ((slot (sGet rnd m lF.val) j.val : ℕ) : M31) =
        limb (semanticPrefix (recOfAlpha fallback guard3A0) (covRow j.val) rnd *
          semanticTower ln * tower betaF *
          semanticLinear (recOfAlpha fallback guard3A0) ln (covRow j.val) rnd ^ m) lF := by
    intro m hm
    rw [hsGet m lF.val hm lF.isLt, ← limb_qSlot, (sSlice_eval fallback rnd hrnd10 m hm).2 j, ite_eq_right hln28]
  have hpc : ∀ (kk : ℕ),
      (if kk ≤ exponent ln then
        ((mulP (chooseNat (expNat ln) kk % AspisG36.PackedCore.P) (powP (semWeightNat ln rnd) kk) : ℕ) : M31) *
          ((slot (sGet rnd (expNat ln - kk) lF.val) j.val : ℕ) : M31)
      else 0) +
      (if ln = 27 ∧ kk = 0 then ((slot (sGet rnd 0 lF.val) j.val : ℕ) : M31) else 0) =
      limb (semanticPrefix (recOfAlpha fallback guard3A0) (covRow j.val) rnd * semanticTower ln *
        polyCoefficient (recOfAlpha fallback guard3A0) ln (covRow j.val) rnd kk * tower betaF) lF := by
    intro kk
    unfold polyCoefficient
    rw [mul_add, add_mul, limb_add']
    congr 1
    · by_cases hkk : kk ≤ exponent ln
      · rw [ite_eq_left hkk, ite_eq_left hkk, mulP_cast', natCast_modP, powP_cast', chooseNat_eq, he_eq,
            hs_slot (exponent ln - kk) (by omega), ← Nat.cast_pow, ← Nat.cast_mul, ← limb_nat']
        congr 1; rw [Nat.cast_mul, Nat.cast_pow, hsw_eq]; ring
      · rw [ite_eq_right hkk, ite_eq_right hkk, mul_zero, zero_mul, limb_zero']
    · by_cases h270 : ln = 27 ∧ kk = 0
      · rw [ite_eq_left h270, ite_eq_left h270, hs_slot 0 (by omega)]; simp
      · rw [ite_eq_right h270, ite_eq_right h270, mul_zero, zero_mul, limb_zero']
  have hP1 : ((AspisG36.PackedCore.P - 1 : ℕ) : M31) = -1 := by
    have h1 : ((AspisG36.PackedCore.P - 1 : ℕ) : M31) = ((AspisG36.PackedCore.P : ℕ) : M31) - 1 := by
      rw [Nat.cast_sub (by decide), Nat.cast_one]
    have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
    rw [h1, hP0, zero_sub]
  rw [semantics_pos_eq (recOfAlpha fallback guard3A0) ln (covRow j.val) c4 rnd k hln28 (show c4.val ≠ 0 by omega) rfl rfl]
  have hbit_eq : bitNat (covRow j.val) rnd = bit (covRow j.val) rnd := rfl
  have hmask_ln : (covLane j.val == covLaneOfIdx idx.val) = true := by simp [hidx, ln]
  have h27k1_b : ((ln == 27) && (k == 1)) = decide (ln = 27 ∧ k - 1 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
  cases hb : bit (covRow j.val) rnd
  · conv_rhs => simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mul_add, add_mul, mul_neg, neg_mul, limb_add', limb_neg', ← hpc k, ← hpc (k - 1)]
    have hk_ne0 : ¬ (ln = 27 ∧ k = 0) := by intro ⟨_, hk0⟩; omega
    rw [ite_eq_right hk_ne0, add_zero]
    rw [he_eq, h27k1_b]
    by_cases h1 : k ≤ exponent ln <;> by_cases h2 : k - 1 ≤ exponent ln <;>
      by_cases h3 : ln = 27 ∧ k - 1 = 0
    all_goals
      first
      | (have h3d : decide (ln = 27 ∧ k - 1 = 0) = true := decide_eq_true h3
         rw [ite_eq_left h3]
         simp only [h1, h2, h3d, ↓reduceIte, Bool.false_eq_true,
           List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
           maskPred, hmask_ln, hbit_eq, hb, Bool.not_false, Bool.and_true, Bool.and_false,
           mul_zero, add_zero, zero_add, negP_cast', hP1, neg_mul, Nat.cast_one, one_mul,
           neg_zero, sub_zero, zero_sub]; try ring)
      | (have h3d : decide (ln = 27 ∧ k - 1 = 0) = false := decide_eq_false h3
         rw [ite_eq_right h3]
         simp only [h1, h2, h3d, ↓reduceIte, Bool.false_eq_true,
           List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
           maskPred, hmask_ln, hbit_eq, hb, Bool.not_false, Bool.and_true, Bool.and_false,
           mul_zero, add_zero, zero_add, negP_cast', hP1, neg_mul, Nat.cast_one, one_mul,
           neg_zero, sub_zero, zero_sub]; try ring)
  · conv_rhs => simp only [↓reduceIte, zero_add]
    rw [← hpc (k - 1), he_eq, h27k1_b]
    by_cases h1 : k ≤ exponent ln <;> by_cases h2 : k - 1 ≤ exponent ln <;>
      by_cases h3 : ln = 27 ∧ k - 1 = 0
    all_goals
      first
      | (have h3d : decide (ln = 27 ∧ k - 1 = 0) = true := decide_eq_true h3
         rw [ite_eq_left h3]
         simp only [h1, h2, h3d, ↓reduceIte, Bool.false_eq_true,
           List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
           maskPred, hmask_ln, hbit_eq, hb, Bool.not_true, Bool.and_true, Bool.and_false,
           mul_zero, add_zero, zero_add, Nat.cast_one, one_mul])
      | (have h3d : decide (ln = 27 ∧ k - 1 = 0) = false := decide_eq_false h3
         rw [ite_eq_right h3]
         simp only [h1, h2, h3d, ↓reduceIte, Bool.false_eq_true,
           List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
           maskPred, hmask_ln, hbit_eq, hb, Bool.not_true, Bool.and_true, Bool.and_false,
           mul_zero, add_zero, zero_add, Nat.cast_one, one_mul])

private theorem asmRowTerms_r0_part (fallback : QM31 × QM31) (j : Fin 1272) (c4 : Fin 271)
    (lF : Fin 4) (idx : Fin 11) (hidx : covLaneOfIdx idx.val = covLane j.val)
    (hln28 : covLane j.val ≠ 28) (hc4_pos : 0 < c4.val) :
    (let ln := covLane j.val; let rnd := (c4.val - 1) / 27; let k := (c4.val - 1) % 27 + 1
     let e := expNat ln; let is27 := ln == 27; let w := semWeightNat ln rnd
     let r0a := if k ≤ e then q4Scale (mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k)) (s0ValNat is27 rnd (e - k)) else q4Zero
     let r0b := if k - 1 ≤ e then q4Sub r0a (q4Scale (mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))) (s0ValNat is27 rnd (e - (k - 1)))) else r0a
     let r0 := if is27 && k == 1 then q4Sub r0b (s0ValNat is27 rnd 0) else r0b
     let negR0 := q4Neg r0
     let t4 : List (ℕ × ℕ × MaskId) := if negR0 == q4Zero then [] else
       [(qMulCoeff negR0 lF.val 0, guard3InactBaseTbl.getD 0 0, .lane idx.val),
        (qMulCoeff negR0 lF.val 1, guard3InactBaseTbl.getD 1 0, .lane idx.val),
        (qMulCoeff negR0 lF.val 2, guard3InactBaseTbl.getD 2 0, .lane idx.val),
        (qMulCoeff negR0 lF.val 3, guard3InactBaseTbl.getD 3 0, .lane idx.val)]
     (t4.map fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum) =
    if isInactNat (covRow j.val) = true then
      -limb (semantics (recOfAlpha fallback guard3A0) (covLane j.val) 0 c4 *
        tower ⟨covBeta j.val, by unfold covBeta; omega⟩) lF
    else 0 := by
  dsimp only
  set ln := covLane j.val
  set rnd := (c4.val - 1) / 27
  set k := (c4.val - 1) % 27 + 1
  set betaF : Fin 4 := ⟨covBeta j.val, by unfold covBeta; omega⟩
  have hrnd10 : rnd < 10 := by dsimp [rnd]; omega
  have he_eq : expNat ln = exponent ln := by unfold expNat exponent; by_cases h27 : ln = 27 <;> simp [h27]
  have hsw_eq : (semWeightNat ln rnd : QM31) = semanticWeight ln rnd := by
    unfold semWeightNat semanticWeight; by_cases h27 : ln = 27 <;> simp [h27]
  set e := expNat ln
  set is27 := ln == 27
  set w := semWeightNat ln rnd
  set r0a := if k ≤ e then q4Scale (mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k)) (s0ValNat is27 rnd (e - k)) else q4Zero
  set r0b := if k - 1 ≤ e then q4Sub r0a (q4Scale (mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))) (s0ValNat is27 rnd (e - (k - 1)))) else r0a
  set r0 := if is27 && k == 1 then q4Sub r0b (s0ValNat is27 rnd 0) else r0b
  set negR0 := q4Neg r0
  have hr0_cast : qNatToQM31 r0 * (semanticTower ln * tower betaF) =
      semantics (recOfAlpha fallback guard3A0) ln 0 c4 * tower betaF := by
    have hlin_same : semanticLinear (recOfAlpha fallback guard3A0) (if is27 then 27 else 16) 0 rnd =
        semanticLinear (recOfAlpha fallback guard3A0) ln 0 rnd := by
      unfold semanticLinear; refine Finset.sum_congr rfl fun j' _ => ?_
      have hsw' : semanticWeight (if is27 then 27 else 16) j'.val = semanticWeight ln j'.val := by
        by_cases h27 : ln = 27 <;> simp [is27, h27, semanticWeight]
      simp [hsw']
    have hcast_sc : ∀ kk : ℕ,
        ((mulP (chooseNat (exponent ln) kk % AspisG36.PackedCore.P) (powP w kk) : ℕ) : QM31) =
          (Nat.choose (exponent ln) kk : QM31) * semanticWeight ln rnd ^ kk := by
      intro kk
      have h1 : ((mulP (chooseNat (exponent ln) kk % AspisG36.PackedCore.P) (powP w kk) : ℕ) : M31) =
          (((Nat.choose (exponent ln) kk * w ^ kk : ℕ) : M31)) := by
        rw [mulP_cast', natCast_modP, powP_cast', chooseNat_eq, Nat.cast_mul, Nat.cast_pow]
      have h2 : ∀ a b : ℕ, (a : M31) = (b : M31) → (a : QM31) = (b : QM31) := by
        intro a b hab; apply qm31_ext_limb; intro l'
        fin_cases l' <;> simp [limb, hab]
      rw [h2 _ _ h1, Nat.cast_mul, Nat.cast_pow, hsw_eq]
    have hr0_eq : qNatToQM31 r0 =
        semanticPrefix (recOfAlpha fallback guard3A0) 0 rnd *
          (polyCoefficient (recOfAlpha fallback guard3A0) ln 0 rnd k -
           polyCoefficient (recOfAlpha fallback guard3A0) ln 0 rnd (k - 1)) := by
      simp only [r0, r0b, r0a]
      unfold polyCoefficient
      have hk_ne0 : ¬ (ln = 27 ∧ k = 0) := by intro ⟨_, h0⟩; omega
      rw [ite_eq_right hk_ne0, add_zero]
      have h27k1_b : (is27 && (k == 1)) = decide (ln = 27 ∧ k - 1 = 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [is27, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [h27k1_b]
      by_cases h1 : k ≤ exponent ln <;> by_cases h2 : k - 1 ≤ exponent ln <;>
        by_cases h3 : ln = 27 ∧ k - 1 = 0
      all_goals
        first
        | (have h3d : decide (ln = 27 ∧ k - 1 = 0) = true := decide_eq_true h3
           rw [ite_eq_left h3]
           simp only [he_eq, h1, h2, h3d, ↓reduceIte, Bool.false_eq_true,
             q4Zero_cast, q4Sub_cast, q4Scale_cast, hcast_sc, s0ValNat_cast fallback is27 rnd _ hrnd10, hlin_same]; try ring)
        | (have h3d : decide (ln = 27 ∧ k - 1 = 0) = false := decide_eq_false h3
           rw [ite_eq_right h3]
           simp only [he_eq, h1, h2, h3d, ↓reduceIte, Bool.false_eq_true,
             q4Zero_cast, q4Sub_cast, q4Scale_cast, hcast_sc, s0ValNat_cast fallback is27 rnd _ hrnd10, hlin_same]; try ring)
    rw [hr0_eq, semantics_pos_eq (recOfAlpha fallback guard3A0) ln 0 c4 rnd k hln28 (show c4.val ≠ 0 by omega) rfl rfl]
    have hb0 : bit 0 rnd = false := by simp [bit]
    rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hmask_ln : (covLane j.val == covLaneOfIdx idx.val) = true := by simp [hidx, ln]
  by_cases hneg0 : negR0 == q4Zero
  · rw [ite_eq_left hneg0]
    have hnr0 : qNatToQM31 negR0 = 0 := by rw [beq_iff_eq.mp hneg0, q4Zero_cast]
    have hr0_0 : qNatToQM31 r0 = 0 := by rw [q4Neg_cast] at hnr0; exact neg_eq_zero.mp hnr0
    rw [← hr0_cast, hr0_0, zero_mul, limb_zero']
    split_ifs <;> simp
  · rw [ite_eq_right hneg0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      maskPred, hmask_ln, ↓reduceIte]
    have hm := qMulCoeff_sum_eq negR0 (qSlot guard3InactBaseTbl j) lF
    rw [Fin.sum_univ_four] at hm
    simp only [limb_qSlot, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      show (3 : Fin 4).val = 3 from rfl] at hm
    have hsum_eq :
        ((qMulCoeff negR0 lF.val 0 : ℕ) : M31) * ((slot (guard3InactBaseTbl.getD 0 0) j.val : ℕ) : M31) +
        (((qMulCoeff negR0 lF.val 1 : ℕ) : M31) * ((slot (guard3InactBaseTbl.getD 1 0) j.val : ℕ) : M31) +
        (((qMulCoeff negR0 lF.val 2 : ℕ) : M31) * ((slot (guard3InactBaseTbl.getD 2 0) j.val : ℕ) : M31) +
         ((qMulCoeff negR0 lF.val 3 : ℕ) : M31) * ((slot (guard3InactBaseTbl.getD 3 0) j.val : ℕ) : M31))) =
        limb (qNatToQM31 negR0 * qSlot guard3InactBaseTbl j) lF := by
      rw [← hm]; ring
    rw [hsum_eq, inactBasePack_eval j, q4Neg_cast]
    by_cases hi : isInactNat (covRow j.val) = true
    · rw [ite_eq_left ⟨hi, hln28⟩, ite_eq_left hi, neg_mul, limb_neg', hr0_cast]
    · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi, mul_zero, limb_zero']

private theorem guard3ARow_eval_sem (fallback : QM31 × QM31) (coord j : Fin 1272)
    (hge4 : ¬ coord.val < 4) (hlt1084 : coord.val < 1084) :
    ((slot (guard3ARow coord) j.val : ℕ) : M31) =
      coverageColumn (recOfAlpha fallback guard3A0) j coord := by
  have hcell : coverageCell j = (covLane j.val, ⟨covRow j.val, by unfold covRow; omega⟩,
      ⟨covBeta j.val, by unfold covBeta; omega⟩) := by
    unfold coverageCell covLane covRow covBeta covEntry
    have hc := covTree_eq_coverage j
    refine Prod.ext (by simp [hc]) (Prod.ext (Fin.ext (by simp [hc])) (Fin.ext (by simp [hc])))
  unfold coverageColumn; rw [hcell]; dsimp only
  set ln := covLane j.val
  set rowF : Fin 1024 := ⟨covRow j.val, by unfold covRow; omega⟩
  set betaF : Fin 4 := ⟨covBeta j.val, by unfold covBeta; omega⟩
  have hinact_iff : inactive (recOfAlpha fallback guard3A0) rowF ↔ isInactNat rowF.val = true := by
    rw [show recOfAlpha fallback guard3A0 = issuedOf fallback (x0Alpha guard3A0) from rfl,
      issuedOf_inactive_iff fallback (x0Alpha guard3A0) rowF, isInactNat_iff_mem rowF]
  rw [dif_pos hlt1084]
  set c4 : Fin 271 := ⟨coord.val / 4, by omega⟩
  set lF : Fin 4 := ⟨coord.val % 4, by omega⟩
  set rnd := (c4.val - 1) / 27
  set k := (c4.val - 1) % 27 + 1
  have hc4_pos : 0 < c4.val := by show 0 < coord.val / 4; omega
  have hrnd10 : rnd < 10 := by show (coord.val / 4 - 1) / 27 < 10; omega
  have hchk : ∃ (sGet : ℕ → ℕ → ℕ → ℕ) (q : ℕ),
      (∀ m l, m < 27 → l < 4 → sGet rnd m l = (sSlice rnd m).getD l 0) ∧
      checkMaskedEq guard3Hi32 guard3Hi48 (asmRowTerms sGet guard3InactBaseTbl c4.val lF.val)
        (guard3ARow coord) q = true := by
    by_cases hc636 : coord.val < 636
    · have he0 : allRange guard3EvalA0Pred 0 632 = true := by
        have h := guard3EvalA0_ok
        unfold guard3EvalA0_ok_prop at h
        simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
        exact h
      have h := allRange_spec he0 (coord.val - 4) (Nat.zero_le _) (by omega)
      unfold guard3EvalA0Pred at h
      have heq_c : 4 + (coord.val - 4) = coord.val := by omega
      rw [heq_c] at h
      refine ⟨sGet05, guard3QAsm0.getD 0 (coord.val - 4),
        fun m l _ hl => sGet05_eq_sSlice rnd m l (by show (coord.val / 4 - 1) / 27 ≤ 5; omega) hl, ?_⟩
      unfold guard3ARow; rw [ite_eq_left hc636]
      exact checkAsmRowFast_imp _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
        (fun j hj => getD_map_range 4 inactBasePack j hj) h
    · have he1 : allRange guard3EvalA1SemPred 0 448 = true := by
        have h := guard3EvalA1Sem_ok
        unfold guard3EvalA1Sem_ok_prop at h
        simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
        exact h
      have h := allRange_spec he1 (coord.val - 636) (Nat.zero_le _) (by omega)
      unfold guard3EvalA1SemPred at h
      have heq_c : 636 + (coord.val - 636) = coord.val := by omega
      rw [heq_c] at h
      refine ⟨sGet59, guard3QAsm1.getD 0 (coord.val - 636),
        fun m l _ hl => sGet59_eq_sSlice rnd m l (by show 5 ≤ (coord.val / 4 - 1) / 27; omega) hrnd10 hl, ?_⟩
      unfold guard3ARow; rw [ite_eq_right hc636]
      exact checkAsmRowFast_imp _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
        (fun j hj => getD_map_range 4 inactBasePack j hj) h
  rcases hchk with ⟨sGet, q, hsGet, hok⟩
  rcases sRnd_checks with ⟨_, _, hInactB, _, _⟩
  have hsB : ∀ m : ℕ, m < 27 → checkSlotBounds32 guard3Hi32 (sGet rnd m lF.val) = true := by
    intro m hm
    rw [hsGet m lF.val hm lF.isLt]
    exact (sSlice_eval fallback rnd hrnd10 m hm).1 lF
  have hts_bounds := asmRowTerms_bounds sGet c4 lF hc4_pos hsB hInactB
  have hsound := (checkMaskedEq_sound _ _ _ hts_bounds.1 hts_bounds.2.1 hts_bounds.2.2.1 hts_bounds.2.2.2 hok).2 j
  rw [← hsound]
  have hlist_sum : ∀ (xs : List (ℕ × ℕ × MaskId)),
      (∑ r : Fin xs.length,
        (((xs.get r).1 : ℕ) : M31) *
          (if maskPred (xs.get r).2.2 j.val then ((slot (xs.get r).2.1 j.val : ℕ) : M31) else 0)) =
      (xs.map fun t => ((t.1 : ℕ) : M31) *
        (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum := by
    intro xs; rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp); intro i _ _; simp
  rw [hlist_sum]
  unfold asmRowTerms
  rw [List.map_append, List.sum_append]
  by_cases hln28 : ln = 28
  · rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    have hfm0 : ((List.range 11).map (List.sum ∘ fun lnIdx =>
        (let ln := covLaneOfIdx lnIdx; let e := expNat ln; let is27 := ln == 27; let w := semWeightNat ln rnd
         let t1 : List (ℕ × ℕ × MaskId) := if k ≤ e then
           let ck := mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k)
           [(ck, sGet rnd (e - k) lF.val, MaskId.laneBit0 lnIdx rnd)] else []
         let t2 : List (ℕ × ℕ × MaskId) := if k - 1 ≤ e then
           let ckm := mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))
           [(ckm, sGet rnd (e - (k - 1)) lF.val, MaskId.laneBit1 lnIdx rnd),
            (negP ckm, sGet rnd (e - (k - 1)) lF.val, MaskId.laneBit0 lnIdx rnd)] else []
         let t3 : List (ℕ × ℕ × MaskId) := if is27 && k == 1 then
           [(1, sGet rnd 0 lF.val, MaskId.laneBit1 lnIdx rnd),
            (AspisG36.PackedCore.P - 1, sGet rnd 0 lF.val, MaskId.laneBit0 lnIdx rnd)] else []
         let r0a := if k ≤ e then
           let ck := mulP (chooseNat e k % AspisG36.PackedCore.P) (powP w k)
           q4Scale ck (s0ValNat is27 rnd (e - k)) else q4Zero
         let r0b := if k - 1 ≤ e then
           let ckm := mulP (chooseNat e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))
           q4Sub r0a (q4Scale ckm (s0ValNat is27 rnd (e - (k - 1)))) else r0a
         let r0 := if is27 && k == 1 then q4Sub r0b (s0ValNat is27 rnd 0) else r0b
         let negR0 := q4Neg r0
         let t4 : List (ℕ × ℕ × MaskId) := if negR0 == q4Zero then [] else
           [(qMulCoeff negR0 lF.val 0, guard3InactBaseTbl.getD 0 0, MaskId.lane lnIdx),
            (qMulCoeff negR0 lF.val 1, guard3InactBaseTbl.getD 1 0, MaskId.lane lnIdx),
            (qMulCoeff negR0 lF.val 2, guard3InactBaseTbl.getD 2 0, MaskId.lane lnIdx),
            (qMulCoeff negR0 lF.val 3, guard3InactBaseTbl.getD 3 0, MaskId.lane lnIdx)]
         t1 ++ t2 ++ t3 ++ t4).map fun t => ((t.1 : ℕ) : M31) *
           (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0))).sum = 0 := by
      apply List.sum_eq_zero; intro x hx
      rw [List.mem_map] at hx; rcases hx with ⟨lnIdx, hlnIdx, rfl⟩
      have hln11 : lnIdx < 11 := by simpa using hlnIdx
      have hne28 : covLaneOfIdx lnIdx ≠ 28 := by interval_cases lnIdx <;> decide
      have hne : covLane j.val ≠ covLaneOfIdx lnIdx := by rw [show covLane j.val = 28 from hln28]; exact hne28.symm
      exact asmRowTerms_lane_zero sGet rnd k lF j lnIdx hne
    rw [hfm0, add_zero]
    by_cases h217 : 217 ≤ c4.val
    · rw [ite_eq_left h217]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Nat.cast_one, one_mul, maskPred, ↓reduceIte]
      rw [lane28Pack_eval fallback c4 hc4_pos lF j, ite_eq_left hln28]
      have hln_eq : ln = 28 := hln28
      rw [hln_eq]
    · rw [ite_eq_right h217]; simp only [List.map_nil, List.sum_nil]
      have hzero28 : balancedSemantics (recOfAlpha fallback guard3A0) 28 rowF c4 = 0 := by
        have hsem : ∀ r : ℕ, semantics (recOfAlpha fallback guard3A0) 28 r c4 = 0 := by
          intro r; unfold semantics; rw [ite_eq_left rfl]
          apply Finset.sum_eq_zero; intro b _
          by_cases h1 : tau b.val = r
          · rw [ite_eq_left h1, ite_eq_right (show c4.val ≠ 0 by omega)]
            have hnot : ¬ (0 < b.val % 28 ∧ c4.val = 1 + 27 * (8 + b.val / 28) + b.val % 28 - 1) := by
              rintro ⟨hpos, heq⟩; omega
            rw [ite_eq_right hnot]
          · rw [ite_eq_right h1]
        unfold balancedSemantics; split_ifs <;> simp [hsem]
      have hln_eq : ln = 28 := hln28
      rw [hln_eq, hzero28, zero_mul, limb_zero']
  · have hl28_0 : ((if 217 ≤ c4.val then [(1, lane28Pack c4.val lF.val, MaskId.all)] else []).map
        fun t => ((t.1 : ℕ) : M31) * (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum = 0 := by
      split_ifs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Nat.cast_one, one_mul, maskPred, ↓reduceIte]
        rw [lane28Pack_eval fallback c4 hc4_pos lF j, ite_eq_right hln28]
      · rfl
    rw [hl28_0, zero_add]
    obtain ⟨idx, hidx⟩ := covLane_lt_28_idx j hln28
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    have hsum_single : ∀ (f : ℕ → M31),
        (∀ a : ℕ, a < 11 → a ≠ idx.val → f a = 0) →
        ((List.range 11).map f).sum = f idx.val := by
      intro f hf
      have h1 : ((List.range 11).map f).sum = ∑ a : Fin 11, f a.val := by
        have hfin : ∀ (n : ℕ) (g : ℕ → M31), ((List.range n).map g).sum = ∑ a : Fin n, g a.val := by
          intro n g; induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              ih, Fin.sum_univ_castSucc]; rfl
        exact hfin 11 f
      rw [h1, Finset.sum_eq_single idx]
      · intro b _ hb; exact hf b.val b.isLt (fun h => hb (Fin.ext h))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_single _ (fun a ha hne => by
      have hne_ln : covLane j.val ≠ covLaneOfIdx a := by
        intro heq
        have hinj := covLaneOfIdx_inj (a := ⟨idx.val, by omega⟩) (b := ⟨a, by omega⟩) (hidx.trans heq)
        exact hne (congrArg Fin.val hinj).symm
      exact asmRowTerms_lane_zero sGet rnd k lF j a hne_ln)]
    dsimp only [Function.comp]
    simp only [hidx, List.map_append, List.sum_append]
    rw [asmRowTerms_row_part fallback sGet j c4 lF idx hidx hln28 hc4_pos hsGet,
        asmRowTerms_r0_part fallback j c4 lF idx hidx hln28 hc4_pos]
    unfold balancedSemantics
    by_cases hi : isInactNat rowF.val = true
    · rw [ite_eq_left hi, ite_eq_left (hinact_iff.mpr hi), Pi.sub_apply, sub_mul, limb_sub', sub_eq_add_neg]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (hinact_iff.mp h)), add_zero]

private theorem guard3ARow_eval_rw (fallback : QM31 × QM31) (coord j : Fin 1272)
    (hge1084 : ¬ coord.val < 1084) :
    ((slot (guard3ARow coord) j.val : ℕ) : M31) =
      coverageColumn (recOfAlpha fallback guard3A0) j coord := by
  have hcell : coverageCell j = (covLane j.val, ⟨covRow j.val, by unfold covRow; omega⟩,
      ⟨covBeta j.val, by unfold covBeta; omega⟩) := by
    unfold coverageCell covLane covRow covBeta covEntry
    have hc := covTree_eq_coverage j
    refine Prod.ext (by simp [hc]) (Prod.ext (Fin.ext (by simp [hc])) (Fin.ext (by simp [hc])))
  unfold coverageColumn; rw [hcell]; dsimp only
  set ln := covLane j.val
  set rowF : Fin 1024 := ⟨covRow j.val, by unfold covRow; omega⟩
  set betaF : Fin 4 := ⟨covBeta j.val, by unfold covBeta; omega⟩
  have hinact_iff : inactive (recOfAlpha fallback guard3A0) rowF ↔ isInactNat rowF.val = true := by
    rw [show recOfAlpha fallback guard3A0 = issuedOf fallback (x0Alpha guard3A0) from rfl,
      issuedOf_inactive_iff fallback (x0Alpha guard3A0) rowF, isInactNat_iff_mem rowF]
  have hP_lt : AspisG36.PackedCore.P < 2 ^ 31 := by decide
  rw [dif_neg hge1084]
  set lnIdx := (coord.val - 1084) / 16
  set kind := 1 + ((coord.val - 1084) % 16) / 4
  set lVal := (coord.val - 1084) % 4
  have hlnIdx12 : lnIdx < 12 := by omega
  have hkind_lt : kind - 1 < 4 := by omega
  have hl4 : lVal < 4 := by omega
  have he1 : allRange guard3EvalA1RWPred 0 188 = true := by
    have h := guard3EvalA1RW_ok
    unfold guard3EvalA1RW_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
    exact h
  have hok := allRange_spec he1 (coord.val - 1084) (Nat.zero_le _) (by omega)
  unfold guard3EvalA1RWPred at hok
  have hrow_eq : guard3ARows1.getD 0 (448 + (coord.val - 1084)) = guard3ARow coord := by
    unfold guard3ARow; rw [ite_eq_right (by omega)]; exact congrArg (guard3ARows1.getD 0) (by omega)
  have hc_eq : 1084 + (coord.val - 1084) = coord.val := by omega
  dsimp only at hok
  rw [hc_eq, hrow_eq, rwRowTermsFast_eq] at hok
  have hok : checkMaskedEq guard3Hi32 guard3Hi48
      (rwRowTerms guard3RFinal guard3InactTowerTbl coord.val)
      (guard3ARow coord) (guard3QAsm1.getD 0 (448 + (coord.val - 1084))) = true := by
    refine checkMaskedEqFast_imp _ _ _ _ _ ?_ hok
    intro t ht
    simp only [rwRowTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact hlnIdx12
  rcases rwFinal_eval fallback with ⟨hITB, hRFB, hRFEq⟩
  have hsound := (checkMaskedEq_sound (rwRowTerms guard3RFinal guard3InactTowerTbl coord.val)
    (guard3ARow coord) (guard3QAsm1.getD 0 (448 + (coord.val - 1084)))
    (by simp [rwRowTerms])
    (fun t ht => by
      simp only [rwRowTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; exact (qMulCoeff_lt_P _ _ _).trans hP_lt
      · dsimp only; exact (qMulCoeff_lt_P _ _ _).trans hP_lt
      · dsimp only; exact (qMulCoeff_lt_P _ _ _).trans hP_lt
      · dsimp only; exact (qMulCoeff_lt_P _ _ _).trans hP_lt)
    (fun t ht => by
      simp only [rwRowTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · have hk1 : kind = (kind - 1) + 1 := by omega
        simpa only [← hk1] using hRFB ⟨kind - 1, hkind_lt⟩ ⟨lVal, hl4⟩
      · exact hITB 0
      · exact hITB 1
      · exact hITB 2
      · exact hITB 3)
    (fun t ht => by
      simp only [rwRowTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact hlnIdx12)
    hok).2 j
  rw [← hsound]
  have hlist_sum : ∀ (xs : List (ℕ × ℕ × MaskId)),
      (∑ r : Fin xs.length,
        (((xs.get r).1 : ℕ) : M31) *
          (if maskPred (xs.get r).2.2 j.val then ((slot (xs.get r).2.1 j.val : ℕ) : M31) else 0)) =
      (xs.map fun t => ((t.1 : ℕ) : M31) *
        (if maskPred t.2.2 j.val then ((slot t.2.1 j.val : ℕ) : M31) else 0)).sum := by
    intro xs; rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)
  rw [hlist_sum]
  simp only [rwRowTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, maskPred]
  have hjIdx_ex : ∃ jIdx : Fin 12, covLaneOfIdx jIdx.val = ln := by
    by_cases h28 : ln = 28
    · exact ⟨⟨11, by omega⟩, by simp [covLaneOfIdx, covLanes, h28]⟩
    · obtain ⟨i11, hi11⟩ := covLane_lt_28_idx j h28
      exact ⟨⟨i11.val, by omega⟩, hi11⟩
  rcases hjIdx_ex with ⟨jIdx, hjIdx⟩
  have hoff := covLane_offset_eq j jIdx hjIdx.symm
  by_cases hmatch : ln = covLaneOfIdx lnIdx
  · have heq_idx : jIdx.val = lnIdx :=
      congrArg Fin.val (covLaneOfIdx_inj (a := jIdx) (b := ⟨lnIdx, hlnIdx12⟩) (hjIdx.trans hmatch))
    have hrange : 1084 + 16 * (if ln < 26 then ln - 16 else ln - 17) ≤ coord.val ∧
        coord.val < 1084 + 16 * (if ln < 26 then ln - 16 else ln - 17) + (if ln = 28 then 12 else 16) := by
      rw [hoff, heq_idx]
      by_cases h28 : ln = 28
      · rw [ite_eq_left h28]
        have hln11 : lnIdx = 11 := by
          have hm28 : 28 = covLaneOfIdx lnIdx := h28 ▸ hmatch
          clear * - hm28 hlnIdx12
          interval_cases lnIdx <;> simp [covLaneOfIdx, covLanes] at hm28
          rfl
        omega
      · rw [ite_eq_right h28]; omega
    rw [ite_eq_left hrange]
    have hmb : (covLane j.val == covLaneOfIdx ((coord.val - 1084) / 16)) = true :=
      beq_iff_eq.mpr hmatch
    simp only [hmb, ↓reduceIte, Nat.cast_one, one_mul]
    have hm := qMulCoeff_sum_eq (q4Neg (rw0ValNat kind)) (qSlot guard3InactTowerTbl j) ⟨lVal, hl4⟩
    rw [Fin.sum_univ_four] at hm
    simp only [limb_qSlot, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      show (3 : Fin 4).val = 3 from rfl] at hm
    have hsum_eq :
        ((slot (guard3RFinal kind lVal) j.val : ℕ) : M31) +
        (((qMulCoeff (q4Neg (rw0ValNat kind)) lVal 0 : ℕ) : M31) * ((slot (guard3InactTowerTbl.getD 0 0) j.val : ℕ) : M31) +
        (((qMulCoeff (q4Neg (rw0ValNat kind)) lVal 1 : ℕ) : M31) * ((slot (guard3InactTowerTbl.getD 1 0) j.val : ℕ) : M31) +
        (((qMulCoeff (q4Neg (rw0ValNat kind)) lVal 2 : ℕ) : M31) * ((slot (guard3InactTowerTbl.getD 2 0) j.val : ℕ) : M31) +
         ((qMulCoeff (q4Neg (rw0ValNat kind)) lVal 3 : ℕ) : M31) * ((slot (guard3InactTowerTbl.getD 3 0) j.val : ℕ) : M31)))) =
        ((slot (guard3RFinal kind lVal) j.val : ℕ) : M31) +
        limb (qNatToQM31 (q4Neg (rw0ValNat kind)) * qSlot guard3InactTowerTbl j) ⟨lVal, hl4⟩ := by
      rw [← hm]; ring
    rw [hsum_eq, inactTowerPack_eval j, q4Neg_cast]
    have hk1 : kind = (kind - 1) + 1 := by omega
    have hr1 : ((slot (guard3RFinal kind lVal) j.val : ℕ) : M31) =
        limb (rawWeight (recOfAlpha fallback guard3A0) ⟨kind, by omega⟩ rowF * tower betaF) ⟨lVal, hl4⟩ := by
      have hrf := congrArg (fun z => limb z ⟨lVal, hl4⟩) (hRFEq ⟨kind - 1, hkind_lt⟩ j)
      rw [limb_qSlot] at hrf
      have hget : (((List.range 4).map fun l => guard3RFinal ((kind - 1) + 1) l).getD lVal 0) =
          guard3RFinal kind lVal := by
        rw [← hk1]
        have : lVal = 0 ∨ lVal = 1 ∨ lVal = 2 ∨ lVal = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> rfl
      rw [hget] at hrf
      simpa only [← hk1] using hrf
    have hr0 : qNatToQM31 (rw0ValNat kind) = rawWeight (recOfAlpha fallback guard3A0) ⟨kind, by omega⟩ 0 := by
      simpa only [← hk1] using rw0ValNat_cast fallback ⟨kind - 1, hkind_lt⟩
    have hkind_fin : (⟨1 + (coord.val - (1084 + 16 * (if ln < 26 then ln - 16 else ln - 17))) / 4 % 4, by omega⟩ : Fin 7) =
        ⟨kind, by omega⟩ := by
      apply Fin.ext; dsimp only; rw [hoff, heq_idx]; omega
    have hl_fin : (⟨(coord.val - (1084 + 16 * (if ln < 26 then ln - 16 else ln - 17))) % 4, by omega⟩ : Fin 4) =
        ⟨lVal, hl4⟩ := by
      apply Fin.ext; dsimp only; rw [hoff, heq_idx]; omega
    rw [hr1, hr0, hkind_fin, hl_fin]
    by_cases hi : isInactNat rowF.val = true
    · rw [ite_eq_left hi, ite_eq_left (hinact_iff.mpr hi), sub_mul, limb_sub', neg_mul, limb_neg', sub_eq_add_neg]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (hinact_iff.mp h)), sub_zero, mul_zero, limb_zero', add_zero]
  · have hne_idx : jIdx.val ≠ lnIdx := fun heq => hmatch (hjIdx.symm.trans (by rw [heq]))
    have hnot_range : ¬ (1084 + 16 * (if ln < 26 then ln - 16 else ln - 17) ≤ coord.val ∧
        coord.val < 1084 + 16 * (if ln < 26 then ln - 16 else ln - 17) + (if ln = 28 then 12 else 16)) := by
      rw [hoff]
      by_cases h28 : ln = 28 <;> simp only [h28, ↓reduceIte] <;> omega
    rw [ite_eq_right hnot_range]
    have hmb : (covLane j.val == covLaneOfIdx ((coord.val - 1084) / 16)) = false :=
      beq_false_of_ne hmatch
    simp only [hmb, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]

private theorem guard3ARow_eval (fallback : QM31 × QM31) (coord j : Fin 1272) :
    ((slot (guard3ARow coord) j.val : ℕ) : M31) =
      coverageColumn (recOfAlpha fallback guard3A0) j coord := by
  by_cases hlt4 : coord.val < 4
  · exact guard3ARow_eval_c0 fallback coord j hlt4
  · by_cases hlt1084 : coord.val < 1084
    · exact guard3ARow_eval_sem fallback coord j hlt4 hlt1084
    · exact guard3ARow_eval_rw fallback coord j hlt1084

/-! ## 6. Unconditional Guard 4 Closure (`hGuard3Wit` discharged) -/

private theorem guard3_lu_row (coord : Fin 1272) :
    ∃ (lRow : BTree ℕ) (qP : ℕ),
      checkLURow 1272 (hiMaskFast 1272 48) guard3UShifted
        coord.val lRow (guard3ARow coord) qP = true := by
  have helper : ∀ (lo slice_lo len : ℕ) (aHalf : BTree ℕ) (lq : BTree (ℕ × ℕ)),
      allRange (fun off =>
        let (lPack, qP) := lq.getD (0, 0) off
        checkLURowPack32 1272 guard3Hi48 guard3UShifted (lo + off) lPack (aHalf.getD 0 (slice_lo + off)) qP) 0 len = true →
      lo ≤ coord.val → coord.val < lo + len →
      ∃ (lRow : BTree ℕ) (qP : ℕ),
        checkLURow 1272 (hiMaskFast 1272 48) guard3UShifted
          coord.val lRow (aHalf.getD 0 (slice_lo + (coord.val - lo))) qP = true := by
    intro lo slice_lo len aHalf lq hok hlo hhi
    have hrow := allRange_spec hok (coord.val - lo) (Nat.zero_le _) (by omega)
    have hadd : lo + (coord.val - lo) = coord.val := by omega
    rw [hadd] at hrow
    have hhi48 : guard3Hi48 = hiMaskFast 1272 48 := rfl
    rw [hhi48] at hrow
    exact ⟨_, _, checkLURowPack32_imp_checkLURow (by omega) _ _ _ _ hrow⟩
  unfold guard3ARow
  by_cases h0 : coord.val < 450
  · rw [if_pos (by omega)]
    have hok : allRange guard3LUCheckPred0 0 450 = true := by
      have h := guard3LU0_ok; unfold guard3LU0_ok_prop at h
      simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    simpa using helper 0 0 450 guard3ARows0 guard3LQ0 hok (by omega) h0
  · by_cases h1 : coord.val < 636
    · rw [if_pos h1]
      have hok : allRange guard3LUCheckPred1 0 186 = true := by
        have h := guard3LU1_ok; unfold guard3LU1_ok_prop at h
        simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
      have := helper 450 450 186 guard3ARows0 guard3LQ1 hok (by omega) h1
      simpa [show 450 + (coord.val - 450) = coord.val by omega] using this
    · rw [if_neg h1]
      by_cases h2 : coord.val < 780
      · have hok : allRange guard3LUCheckPred2 0 144 = true := by
          have h := guard3LU2_ok; unfold guard3LU2_ok_prop at h
          simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
        have := helper 636 0 144 guard3ARows1 guard3LQ2 hok (by omega) h2
        simpa [show 0 + (coord.val - 636) = coord.val - 636 by omega] using this
      · by_cases h3 : coord.val < 901
        · have hok : allRange guard3LUCheckPred3 0 121 = true := by
            have h := guard3LU3_ok; unfold guard3LU3_ok_prop at h
            simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
          have := helper 780 144 121 guard3ARows1 guard3LQ3 hok (by omega) h3
          simpa [show 144 + (coord.val - 780) = coord.val - 636 by omega] using this
        · by_cases h4 : coord.val < 1007
          · have hok : allRange guard3LUCheckPred4 0 106 = true := by
              have h := guard3LU4_ok; unfold guard3LU4_ok_prop at h
              simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
            have := helper 901 265 106 guard3ARows1 guard3LQ4 hok (by omega) h4
            simpa [show 265 + (coord.val - 901) = coord.val - 636 by omega] using this
          · by_cases h5 : coord.val < 1102
            · have hok : allRange guard3LUCheckPred5 0 95 = true := by
                have h := guard3LU5_ok; unfold guard3LU5_ok_prop at h
                simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
              have := helper 1007 371 95 guard3ARows1 guard3LQ5 hok (by omega) h5
              simpa [show 371 + (coord.val - 1007) = coord.val - 636 by omega] using this
            · by_cases h6 : coord.val < 1190
              · have hok : allRange guard3LUCheckPred6 0 88 = true := by
                  have h := guard3LU6_ok; unfold guard3LU6_ok_prop at h
                  simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
                have := helper 1102 466 88 guard3ARows1 guard3LQ6 hok (by omega) h6
                simpa [show 466 + (coord.val - 1102) = coord.val - 636 by omega] using this
              · have hok : allRange guard3LUCheckPred7 0 82 = true := by
                  have h := guard3LU7_ok; unfold guard3LU7_ok_prop at h
                  simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
                have := helper 1190 554 82 guard3ARows1 guard3LQ7 hok (by omega) coord.isLt
                simpa [show 554 + (coord.val - 1190) = coord.val - 636 by omega] using this

/-- Unconditional kernel-checked proof of the Guard 4 point witness `hGuard3Wit`. -/
theorem guard3_witness (fallback : QM31 × QM31) :
    PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback guard3A0)) := by
  have hU : checkUShifted 1272 (hiMaskFast 1272 32) guard3UShifted = true := by
    have h := guard3UShifted_ok
    unfold guard3UShifted_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
    exact h
  exact scheduledChart_of_packed_LU (by omega)
    (PTOP.GuardModel.coverageColumn (recOfAlpha fallback guard3A0))
    guard3UShifted hU
    guard3ARow
    (fun i => (guard3ARow_bounds i).1)
    (fun i => (guard3ARow_bounds i).2)
    (guard3ARow_eval fallback)
    guard3_lu_row

/-- Unconditional failure fraction bound for Guard 4 (`earlySearch` / `round_guard3`): `≤ 7 / 1000`. -/
theorem earlySearch_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤
      (7 : NNRat) / 1000 :=
  earlySearch_real_failFrac_of_witness fallback guard3A0 (guard3_witness fallback)

/-- Per-attempt refusal bound with 14 of 15 guards closed unconditionally (`≤ 97 / 1000`),
retaining only `G4d` and `hpole`. -/
theorem real_perAttempt_refusal_bound_of_g4d
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (pG4d : NNRat)
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d) :
    failFrac (Refused fallback badPole) ≤ (97 : NNRat) / 1000 + pG4d :=
  real_perAttempt_refusal_bound_of_guard3Wit_and_g4d fallback badPole hpole
    guard3A0 (guard3_witness fallback) pG4d hG4d

end AspisG36.Guard3
