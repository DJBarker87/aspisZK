import iff.Pin3AlgebraCore

/-!
# Semantic and Final Sumcheck Proofs (`fixture_semantic`, `fixture_final`, `fixture_acceptOrd`)

Completes the remaining two fields of `AcceptOrd` for the frozen V2-PIN-3 withdrawal
(`5406a314` on `model4/queries.bin`):
- `fixture_semantic`: bridges `IOP.Sequential.running` + `Payment.Pin3.terminalAt` to
  `semantic_sumcheck_ok` (`semRunningNat 10 = terminalAtNat`)
- `fixture_final`: bridges `IOP.Sequential.running` + `Cube.evaluate 6` + `folded` +
  `queryOrd` to `final_sumcheck_ok` (`finalRunningNat 6 = gMul finalEvalTNat finalEvalWNat`)
- `fixture_acceptOrd`: assembles all six fields of `AcceptOrd` for `Payment.Pin3.completeAir`.
-/

namespace V2.Refine.Iff.Accepting
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff.Fixture
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

local notation "mEx" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local notation "tM" => Pin3Wire.mapTrace frozenTrace
local notation "xM" => Pin3Wire.swapMagic proofBytes37

/-! ### 1. General fold/sum/selector/Poseidon/payment bridge lemmas -/

private theorem foldl_fAdd_evalF {α : Type} (l : List α) (f : α → FNat) (acc : FNat) :
    evalF (l.foldl (fun a x => fAdd a (f x)) acc) = evalF acc + (l.map (fun x => evalF (f x))).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalF_fAdd]; ring

private theorem foldl_fMul_evalF {α : Type} (l : List α) (f : α → FNat) (acc : FNat) :
    evalF (l.foldl (fun a x => fMul a (f x)) acc) = evalF acc * (l.map (fun x => evalF (f x))).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, evalF_fMul]; ring

private theorem sum_range_map_evalF (n : ℕ) (f : ℕ → FNat) :
    ((List.range n).map (fun i => evalF (f i))).sum = ∑ i : Fin n, evalF (f i.val) := by
  rw [← list_ofFn_eq_map_range, List.sum_ofFn]

private theorem prod_range_map_evalF (n : ℕ) (f : ℕ → FNat) :
    ((List.range n).map (fun i => evalF (f i))).prod = ∏ i : Fin n, evalF (f i.val) := by
  rw [← list_ofFn_eq_map_range, List.prod_ofFn]

private theorem evalF_selAtFNat (xs : List FNat) (r : ℕ) :
    evalF (selAtFNat xs r) =
      Payment.selector (fun i : Fin 10 => evalF (xs.getD i.val fZero)) r := by
  unfold selAtFNat Payment.selector
  rw [foldl_fMul_evalF, evalF_fOne, one_mul]
  have hmap : ((List.range 10).map (fun i =>
      evalF (if r.testBit (9 - i) then xs.getD i fZero else fSub fOne (xs.getD i fZero)))).prod =
      ∏ i : Fin 10, if r.testBit (9 - i.val) then evalF (xs.getD i.val fZero)
        else 1 - evalF (xs.getD i.val fZero) := by
    rw [prod_range_map_evalF]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [evalF_fSub, evalF_fOne]
  exact hmap

private theorem selVecMsb_length (xs : List FNat) : (selVecMsb xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [selVecMsb, List.length_append, List.length_map, ih, List.length_cons, pow_succ]
    omega

private theorem fin_sum_cast {α : Type} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : ℕ → α) :
    (∑ i : Fin m, f i.val) = ∑ j : Fin n, f j.val := by
  subst h; rfl

private theorem fin_prod_cast {α : Type} [CommMonoid α] {m n : ℕ} (h : m = n) (f : ℕ → α) :
    (∏ i : Fin m, f i.val) = ∏ j : Fin n, f j.val := by
  subst h; rfl

private theorem s0List_length : s0List.length = 27 := rfl
private theorem externalFNat_length (z : List FNat) : (externalFNat z).length = 24 := by
  simp [externalFNat]
private theorem extRoundFNat_length (rc z : List FNat) : (extRoundFNat rc z).length = 24 := by
  simp [extRoundFNat, externalFNat]
private theorem intRoundFNat_length (c : FNat) (z : List FNat) (u : FNat) : (intRoundFNat c z u).length = 24 := by
  simp [intRoundFNat]
private theorem poseidonQuadNat_length (locSel : List FNat) (blk : FNat) : (poseidonQuadNat locSel blk).length = 7 := by
  simp [poseidonQuadNat]

private theorem evalF_fSmulM_cast (c : ℕ) (a : FNat) : evalF (fSmulM c a) = (c : F) * evalF a := by
  rw [evalF_fSmulM, map_natCast]

private theorem evalF_fOfM_cast (c : ℕ) : evalF (fOfM c) = (c : F) := by
  rw [evalF_fOfM, map_natCast]

private theorem external_congr (f g : ℕ → F) (h : ∀ t < 24, f t = g t) (i : ℕ) (hi : i < 24) :
    Payment.external f i = Payment.external g i := by
  unfold Payment.external
  have hm (t : ℕ) (ht : t < 24) :
      (match t % 4 with
       | 0 => 2 * f (4 * (t / 4)) + 3 * f (4 * (t / 4) + 1) + f (4 * (t / 4) + 2) + f (4 * (t / 4) + 3)
       | 1 => f (4 * (t / 4)) + 2 * f (4 * (t / 4) + 1) + 3 * f (4 * (t / 4) + 2) + f (4 * (t / 4) + 3)
       | 2 => f (4 * (t / 4)) + f (4 * (t / 4) + 1) + 2 * f (4 * (t / 4) + 2) + 3 * f (4 * (t / 4) + 3)
       | _ => 3 * f (4 * (t / 4)) + f (4 * (t / 4) + 1) + f (4 * (t / 4) + 2) + 2 * f (4 * (t / 4) + 3)) =
      (match t % 4 with
       | 0 => 2 * g (4 * (t / 4)) + 3 * g (4 * (t / 4) + 1) + g (4 * (t / 4) + 2) + g (4 * (t / 4) + 3)
       | 1 => g (4 * (t / 4)) + 2 * g (4 * (t / 4) + 1) + 3 * g (4 * (t / 4) + 2) + g (4 * (t / 4) + 3)
       | 2 => g (4 * (t / 4)) + g (4 * (t / 4) + 1) + 2 * g (4 * (t / 4) + 2) + 3 * g (4 * (t / 4) + 3)
       | _ => 3 * g (4 * (t / 4)) + g (4 * (t / 4) + 1) + g (4 * (t / 4) + 2) + 2 * g (4 * (t / 4) + 3)) := by
    rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  dsimp only
  exact congrArg₂ (· + ·) (hm i hi) (Finset.sum_congr rfl fun g' _ => hm (4 * g'.val + i % 4) (by omega))

private theorem evalF_selVecMsb (xs : List FNat) :
    ∀ k < 2 ^ xs.length,
      evalF ((selVecMsb xs).getD k fZero) =
        ∏ i : Fin xs.length,
          if k.testBit (xs.length - 1 - i.val) then evalF (xs.getD i.val fZero)
          else 1 - evalF (xs.getD i.val fZero) := by
  induction xs with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [selVecMsb, evalF_fOne]
  | cons x xs ih =>
    intro k hk
    simp only [selVecMsb, List.length_cons] at hk ⊢
    set n := xs.length
    have hplen : (selVecMsb xs).length = 2 ^ n := selVecMsb_length xs
    have hbit_top : k.testBit n = decide (2 ^ n ≤ k) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hle : 2 ^ n ≤ k
      · have h2 : k < 2 * 2 ^ n := by simpa [pow_succ, mul_comm] using hk
        have hq : k / 2 ^ n = 1 := by
          have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
          have hge1 : 1 ≤ k / 2 ^ n := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          have hlt2 : k / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
          omega
        simp [hle, hq]
      · have hq : k / 2 ^ n = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hle)
        simp [hle, hq]
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.add_sub_cancel, List.getD_cons_zero]
    rw [hbit_top]
    have htail : (∏ i : Fin n,
        if k.testBit (n - (i.val + 1)) then evalF ((x :: xs).getD (i.val + 1) fZero)
        else 1 - evalF ((x :: xs).getD (i.val + 1) fZero)) =
        ∏ i : Fin n,
        if (k % 2 ^ n).testBit (n - 1 - i.val) then evalF (xs.getD i.val fZero)
        else 1 - evalF (xs.getD i.val fZero) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show n - (i.val + 1) = n - 1 - i.val by omega, List.getD_cons_succ,
        Nat.testBit_mod_two_pow, decide_eq_true (show n - 1 - i.val < n by omega), Bool.true_and]
    rw [htail]
    by_cases hle : 2 ^ n ≤ k
    · have hlt : k - 2 ^ n < 2 ^ n := by
        have : k < 2 * 2 ^ n := by simpa [pow_succ, mul_comm] using hk
        omega
      have hmod : k % 2 ^ n = k - 2 ^ n := by
        have : k = 2 ^ n + (k - 2 ^ n) := by omega
        conv_lhs => rw [this, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt hlt
      simp only [hle, decide_true, ↓reduceIte, hmod]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hplen]; exact hle),
        List.length_map, hplen, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hplen]; exact hlt), Option.map_some, Option.getD_some,
        evalF_fMul, mul_comm]
      congr 1
      have hget := ih (k - 2 ^ n) hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hplen]; exact hlt),
        Option.getD_some] at hget
    · have hlt : k < 2 ^ n := Nat.lt_of_not_ge hle
      have hmod : k % 2 ^ n = k := Nat.mod_eq_of_lt hlt
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, hmod]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hplen]; exact hlt),
        List.getElem?_map, List.getElem?_eq_getElem (by rw [hplen]; exact hlt),
        Option.map_some, Option.getD_some, evalF_fMul, evalF_fSub, evalF_fOne, mul_comm]
      congr 1
      have hget := ih k hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hplen]; exact hlt),
        Option.getD_some] at hget

private theorem wMaskedList_getD (i : Fin 10) :
    evalF (wMaskedList.getD i.val fZero) = (fixtureAttempt.w .masked : Fin 10 → F) i := by
  rw [w_masked_eq i]; rfl

private theorem evalF_selAt_masked (r : ℕ) :
    evalF (selAtFNat wMaskedList r) = Payment.selector (fixtureAttempt.w .masked) r := by
  rw [evalF_selAtFNat]
  congr 1; funext i; exact wMaskedList_getD i

private theorem evalF_locSel (r : ℕ) (hr : r < 16) :
    evalF ((selVecMsb (wMaskedList.drop 6)).getD r fZero) =
      Payment.localSelector (fixtureAttempt.w .masked) r := by
  have hlen : (wMaskedList.drop 6).length = 4 := rfl
  have h := evalF_selVecMsb (wMaskedList.drop 6) r (by rw [hlen]; exact hr)
  rw [h, fin_prod_cast hlen (fun i => if r.testBit ((wMaskedList.drop 6).length - 1 - i) then
    evalF ((wMaskedList.drop 6).getD i fZero) else 1 - evalF ((wMaskedList.drop 6).getD i fZero))]
  unfold Payment.localSelector
  refine Finset.prod_congr rfl fun i _ => ?_
  have hg : evalF ((wMaskedList.drop 6).getD i.val fZero) = (fixtureAttempt.w .masked : Fin 10 → F) ⟨6 + i.val, by omega⟩ := by
    rw [← wMaskedList_getD ⟨6 + i.val, by omega⟩]
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hlen, hg]

private theorem evalF_blkSel (r : ℕ) (hr : r < 64) :
    evalF ((selVecMsb (wMaskedList.take 6)).getD r fZero) =
      Payment.blockSelector (fixtureAttempt.w .masked) r := by
  have hlen : (wMaskedList.take 6).length = 6 := rfl
  have h := evalF_selVecMsb (wMaskedList.take 6) r (by rw [hlen]; exact hr)
  rw [h, fin_prod_cast hlen (fun i => if r.testBit ((wMaskedList.take 6).length - 1 - i) then
    evalF ((wMaskedList.take 6).getD i fZero) else 1 - evalF ((wMaskedList.take 6).getD i fZero))]
  unfold Payment.blockSelector
  refine Finset.prod_congr rfl fun i _ => ?_
  have hg : evalF ((wMaskedList.take 6).getD i.val fZero) = (fixtureAttempt.w .masked : Fin 10 → F) ⟨i.val, by omega⟩ := by
    rw [← wMaskedList_getD ⟨i.val, by omega⟩]
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]
  rw [hlen, hg]

private theorem evalF_blk :
    evalF ((List.range 57).foldl (fun acc r => fAdd acc ((selVecMsb (wMaskedList.take 6)).getD r fZero)) fZero) =
      Payment.block (fixtureAttempt.w .masked) := by
  rw [foldl_fAdd_evalF, evalF_fZero, zero_add, sum_range_map_evalF]
  unfold Payment.block
  refine Finset.sum_congr rfl fun r _ => evalF_blkSel r.val (by omega)

private theorem evalF_actAt :
    evalF (pin3ActiveRows.foldl (fun acc r => fAdd acc (selAtFNat wMaskedList r)) fZero) =
      Payment.Pin3.activeAt (fixtureAttempt.w .masked) := by
  rw [foldl_fAdd_evalF, evalF_fZero, zero_add, pin3ActiveRows_eq]
  have hsum_filter : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → F),
      ((l.filter p).map f).sum = (l.map (fun r => if p r then f r else 0)).sum := by
    intro l p f
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p x <;> simp [hp, ih]
  rw [hsum_filter]
  have hmap : ((List.range 1024).map (fun r =>
      if (!pin3InactiveNat (V2.ZK.Concrete.row r)) = true then evalF (selAtFNat wMaskedList r) else 0)).sum =
      ∑ r : Fin 1024, if Payment.Pin3.inactive (V2.ZK.Concrete.row r.val) = true then 0
        else Payment.selector (fixtureAttempt.w .masked) r.val := by
    rw [← list_ofFn_eq_map_range, List.sum_ofFn]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hin : pin3InactiveNat (V2.ZK.Concrete.row r.val) = Payment.Pin3.inactive (V2.ZK.Concrete.row r.val) := rfl
    rw [hin, evalF_selAt_masked]
    cases Payment.Pin3.inactive (V2.ZK.Concrete.row r.val) <;> simp
  exact hmap

/-! ### 2. Semantic sumcheck (`fixture_semantic`) -/

private theorem evalF_restoreSemEvalNat (w : ℕ → ℕ) (b r : FNat) :
    (IOP.Sequential.restore (sem (encoded 540 w)) (evalF b)).val.eval (evalF r) =
      evalF (restoreSemEvalNat ((List.range 27).map (readFNat w)) b r) := by
  have hr (k : ℕ) (hk : k < 27) : readF (encoded 540 w) k = evalF (readFNat w k) :=
    readF_encoded 540 w k (by omega)
  let raw := (List.range 27).map (readFNat w)
  have hraw_get (k : ℕ) (hk : k < 27) : raw.getD k fZero = readFNat w k := by
    simp [raw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  have hskip_eval : ∀ x : F,
      (sem (encoded 540 w)).val.eval x =
        evalF (readFNat w 0) + ∑ k : Fin 26, evalF (readFNat w (k.val + 1)) * x ^ (k.val + 2) := by
    intro x
    unfold sem IOP.Sequential.skip; dsimp only
    rw [ofFn_eq_sum_monomial, eval_finsetSum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, show ¬ (0 : ℕ) = 1 by decide, ↓reduceIte,
      eval_monomial, pow_zero, mul_one, zero_mul, zero_add, hr 0 (by decide)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : k.val + 2 ≠ 1 := by omega
    simp only [hne, ↓reduceIte, show k.val + 2 - 1 = k.val + 1 by omega, hr (k.val + 1) (by omega)]
  have hbnd : boundary (sem (encoded 540 w)).val = evalF (raw.foldl fAdd (raw.getD 0 fZero)) := by
    unfold boundary
    rw [hskip_eval 0, hskip_eval 1, foldl_fAdd_evalF, hraw_get 0 (by decide)]
    have hzero : (∑ k : Fin 26, evalF (readFNat w (k.val + 1)) * (0 : F) ^ (k.val + 2)) = 0 := by
      apply Finset.sum_eq_zero; intro k _; rw [zero_pow (by omega), mul_zero]
    rw [hzero, add_zero]
    have h1 : (∑ k : Fin 26, evalF (readFNat w (k.val + 1)) * (1 : F) ^ (k.val + 2)) =
        ∑ k : Fin 26, evalF (readFNat w (k.val + 1)) := by
      refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one]
    rw [h1]
    have hmap : (raw.map evalF).sum = evalF (readFNat w 0) + ∑ k : Fin 26, evalF (readFNat w (k.val + 1)) := by
      simp only [raw, List.map_map]
      change ((List.range 27).map (fun k => evalF (readFNat w k))).sum = _
      rw [sum_range_map_evalF, Fin.sum_univ_succ]
      rfl
    rw [hmap]
  unfold IOP.Sequential.restore restoreSemEvalNat
  simp only [eval_add, eval_mul, eval_C, eval_X, hbnd, ← evalF_fSub]
  rw [hskip_eval (evalF r)]
  set a0 := raw.getD 0 fZero
  set c1 := fSub b (raw.foldl fAdd a0)
  have hdrop : raw.drop 1 = (List.range 26).map (fun k => readFNat w (k + 1)) := by
    apply List.ext_getElem
    · simp [raw]
    · intro i hi _; simp [raw, List.getElem_drop, Nat.add_comm]
  rw [evalF_evalPolyFNat_cons, evalF_evalPolyFNat_cons, hdrop, evalF_evalPolyFNat]
  have hlen26 : ((List.range 26).map (fun k => readFNat w (k + 1))).length = 26 := by simp
  have ha0 : a0 = readFNat w 0 := hraw_get 0 (by decide)
  rw [fin_sum_cast hlen26 (fun i => evalF (((List.range 26).map (fun k => readFNat w (k + 1))).getD i fZero) * (evalF r) ^ i), ha0]
  simp only [add_mul, Finset.sum_mul, mul_assoc]
  have htail : (∑ k : Fin 26, evalF (readFNat w (k.val + 1)) * (evalF r) ^ (k.val + 2)) =
      ∑ k : Fin 26, evalF (((List.range 26).map (fun j => readFNat w (j + 1))).getD k.val fZero) *
        ((evalF r) ^ k.val * (evalF r * evalF r)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt,
      Option.map_some, Option.getD_some, pow_succ, mul_assoc]
  rw [htail]; ring

private theorem semRunning_eq (k : ℕ) (hk : k ≤ 10) :
    IOP.Sequential.running
      (fun j : Fin 10 => sem (Sequential.bodies tM (script txRecorded) .masked j.val))
      (fixtureAttempt.w .masked) fixtureClaim.messages.total k =
      evalF (semRunningNat k) := by
  let wm : Fin 10 → F := fixtureAttempt.w .masked
  change IOP.Sequential.running
      (fun j : Fin 10 => sem (Sequential.bodies tM (script txRecorded) .masked j.val))
      wm fixtureClaim.messages.total k = evalF (semRunningNat k)
  induction k with
  | zero => exact fixture_total_eq
  | succ k ih =>
    have hlt : k < 10 := by omega
    rw [IOP.Sequential.running.eq_def]; dsimp only
    rw [dif_pos hlt, ih (by omega), fixture_bodies_masked ⟨k, hlt⟩]
    have hwm : wm ⟨k, hlt⟩ = evalF (wMaskedNat k) := w_masked_eq ⟨k, hlt⟩
    rw [hwm]
    exact evalF_restoreSemEvalNat _ _ _

private theorem evalF_packFNat (f : ℕ → FNat) (g : ℕ) :
    evalF (packFNat f g) = Payment.pack (fun k => evalF (f k)) g := by
  unfold packFNat Payment.pack
  rw [evalF_evalPolyFNat_cons, evalF_evalPolyFNat_cons, evalF_evalPolyFNat_cons,
    evalF_evalPolyFNat_cons, evalPolyFNat, List.foldr_nil, evalF_fZero, evalF_fRoot,
    Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.add_zero]
  ring

private theorem s012_eq (b : Fin 3) (k : ℕ) :
    evalF ((match b.val with | 0 => s0List | 1 => s1List | _ => s2List).getD (k % 27) fZero) =
      fixtureClaim.messages.answers (Fin.castLE (by decide) b.castSucc) (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩) := by
  have hk : k % 27 < 27 := Nat.mod_lt _ (by decide)
  rw [fixture_answers_eq]
  congr 1
  fin_cases b
  · exact of_decide_eq_true (List.all_eq_true.mp s012_match_answers.1 (k % 27) (List.mem_range.mpr hk))
  · exact of_decide_eq_true (List.all_eq_true.mp s012_match_answers.2.1 (k % 27) (List.mem_range.mpr hk))
  · exact of_decide_eq_true (List.all_eq_true.mp s012_match_answers.2.2 (k % 27) (List.mem_range.mpr hk))

private theorem evalF_externalFNat (z : List FNat) (hz : z.length = 24) (i : ℕ) (hi : i < 24) :
    evalF ((externalFNat z).getD i fZero) = Payment.external (fun k => evalF (z.getD k fZero)) i := by
  unfold externalFNat Payment.external
  have hmix (t : ℕ) (ht : t < 24) :
      evalF (match t % 4 with
        | 0 => fAdd (fAdd (fSmulM 2 (z[4 * (t / 4)]?.getD fZero)) (fSmulM 3 (z[4 * (t / 4) + 1]?.getD fZero)))
            (fAdd (z[4 * (t / 4) + 2]?.getD fZero) (z[4 * (t / 4) + 3]?.getD fZero))
        | 1 => fAdd (fAdd (z[4 * (t / 4)]?.getD fZero) (fSmulM 2 (z[4 * (t / 4) + 1]?.getD fZero)))
            (fAdd (fSmulM 3 (z[4 * (t / 4) + 2]?.getD fZero)) (z[4 * (t / 4) + 3]?.getD fZero))
        | 2 => fAdd (fAdd (z[4 * (t / 4)]?.getD fZero) (z[4 * (t / 4) + 1]?.getD fZero))
            (fAdd (fSmulM 2 (z[4 * (t / 4) + 2]?.getD fZero)) (fSmulM 3 (z[4 * (t / 4) + 3]?.getD fZero)))
        | _ => fAdd (fAdd (fSmulM 3 (z[4 * (t / 4)]?.getD fZero)) (z[4 * (t / 4) + 1]?.getD fZero))
            (fAdd (z[4 * (t / 4) + 2]?.getD fZero) (fSmulM 2 (z[4 * (t / 4) + 3]?.getD fZero)))) =
      (match t % 4 with
       | 0 => 2 * evalF (z.getD (4 * (t / 4)) fZero) + 3 * evalF (z.getD (4 * (t / 4) + 1) fZero) +
           evalF (z.getD (4 * (t / 4) + 2) fZero) + evalF (z.getD (4 * (t / 4) + 3) fZero)
       | 1 => evalF (z.getD (4 * (t / 4)) fZero) + 2 * evalF (z.getD (4 * (t / 4) + 1) fZero) +
           3 * evalF (z.getD (4 * (t / 4) + 2) fZero) + evalF (z.getD (4 * (t / 4) + 3) fZero)
       | 2 => evalF (z.getD (4 * (t / 4)) fZero) + evalF (z.getD (4 * (t / 4) + 1) fZero) +
           2 * evalF (z.getD (4 * (t / 4) + 2) fZero) + 3 * evalF (z.getD (4 * (t / 4) + 3) fZero)
       | _ => 3 * evalF (z.getD (4 * (t / 4)) fZero) + evalF (z.getD (4 * (t / 4) + 1) fZero) +
           evalF (z.getD (4 * (t / 4) + 2) fZero) + 2 * evalF (z.getD (4 * (t / 4) + 3) fZero)) := by
    have h4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;>
      simp only [h, evalF_fAdd, evalF_fSmulM_cast, Nat.cast_ofNat, List.getD_eq_getElem?_getD] <;> ring
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  rw [foldl_fAdd_evalF, sum_range_map_evalF]
  refine congrArg₂ (· + ·) (hmix i hi) (Finset.sum_congr rfl fun g _ => ?_)
  have hg : 4 * g.val + i % 4 < 24 := by omega
  simp only [List.getElem?_map, List.getElem?_range hg, Option.map_some, Option.getD_some]
  exact hmix (4 * g.val + i % 4) hg

private theorem evalF_extRoundFNat (rc z : List FNat) (_hrc : rc.length = 24) (_hz : z.length = 24) (i : ℕ) (hi : i < 24) :
    evalF ((extRoundFNat rc z).getD i fZero) =
      Payment.externalRound (fun k => evalF (rc.getD k fZero)) (fun k => evalF (z.getD k fZero)) i := by
  unfold extRoundFNat Payment.externalRound
  rw [evalF_externalFNat _ (by simp) i hi]
  refine external_congr _ _ (fun t ht => ?_) i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some, evalF_fPow5, evalF_fAdd]

private theorem evalF_intRoundFNat (c : FNat) (z : List FNat) (hz : z.length = 24) (u : FNat) (i : ℕ) (hi : i < 24) :
    evalF ((intRoundFNat c z u).getD i fZero) =
      Payment.internalRound (evalF c) (fun k => evalF (z.getD k fZero)) (evalF u) i := by
  unfold intRoundFNat Payment.internalRound
  set y0 := fPow5 (fAdd u c)
  set yL := y0 :: (z.drop 1).take 23
  have hylen : yL.length = 24 := by simp [yL, hz]
  have hyget (k : ℕ) (hk : k < 24) :
      evalF (yL.getD k fZero) = if k = 0 then (evalF u + evalF c) ^ 5 else evalF (z.getD k fZero) := by
    cases k with
    | zero => simp [yL, y0, evalF_fPow5, evalF_fAdd]
    | succ k =>
      simp only [yL, Nat.succ_ne_zero, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_take_of_lt (show k < 23 by omega),
        List.getElem?_drop, Nat.add_comm 1 k]
  have hs : evalF (yL.foldl fAdd fZero) =
      ∑ j : Fin 24, if j.val = 0 then (evalF u + evalF c) ^ 5 else evalF (z.getD j.val fZero) := by
    rw [foldl_fAdd_evalF, evalF_fZero, zero_add]
    have hmap : (yL.map evalF).sum = ∑ j : Fin 24, evalF (yL.getD j.val fZero) := by
      rw [← List.sum_ofFn]
      congr 1; apply List.ext_getElem
      · simp [hylen]
      · intro idx hidx _
        have hidx' : idx < yL.length := by simpa using hidx
        simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hidx', Option.getD_some]
    rw [hmap]
    refine Finset.sum_congr rfl fun j _ => hyget j.val j.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  split_ifs with h0
  · rw [evalF_fSub, evalF_fSmulM_cast, hs]; simp only [y0, evalF_fPow5, evalF_fAdd, Nat.cast_ofNat, List.getD_eq_getElem?_getD]
  · have hyi : evalF ((y0 :: (z.drop 1).take 23)[i]?.getD fZero) = evalF (z.getD i fZero) := by
      have h := hyget i hi; rw [ite_eq_right h0] at h; exact h
    rw [evalF_fAdd, evalF_fSmulM, hs, hyi, cast_mod_pNat, Nat.cast_pow,
      Nat.cast_ofNat, map_pow, map_ofNat]
    simp only [List.getD_eq_getElem?_getD]

private theorem evalF_poseidonQuadNat (g : ℕ) (hg : g < 7) :
    let locSel := selVecMsb (wMaskedList.drop 6)
    let blk := (List.range 57).foldl (fun acc r => fAdd acc ((selVecMsb (wMaskedList.take 6)).getD r fZero)) fZero
    evalF ((poseidonQuadNat locSel blk).getD g fZero) =
      Payment.evaluatePoseidon24Quad (Payment.localSelector (fixtureAttempt.w .masked))
        (Payment.block (fixtureAttempt.w .masked))
        (fun k => fixtureClaim.messages.answers 0 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
        (fun k => fixtureClaim.messages.answers 1 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
        (fun k => fixtureClaim.messages.answers 2 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) g := by
  intro locSel blk
  set s0 := fun k => fixtureClaim.messages.answers 0 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)
  set s1 := fun k => fixtureClaim.messages.answers 1 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)
  set s2 := fun k => fixtureClaim.messages.answers 2 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)
  have hs0 (k : ℕ) (hk : k < 27) : evalF (s0List.getD k fZero) = s0 k := by
    conv_lhs => rw [← Nat.mod_eq_of_lt hk]
    exact s012_eq 0 k
  have hs1 (k : ℕ) (hk : k < 27) : evalF (s1List.getD k fZero) = s1 k := by
    conv_lhs => rw [← Nat.mod_eq_of_lt hk]
    exact s012_eq 1 k
  have hs2 (k : ℕ) (hk : k < 27) : evalF (s2List.getD k fZero) = s2 k := by
    conv_lhs => rw [← Nat.mod_eq_of_lt hk]
    exact s012_eq 2 k
  have hs0_take (k : ℕ) (hk : k < 24) : evalF ((s0List.take 24).getD k fZero) = s0 k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]; exact hs0 k (by omega)
  have hextRC (r i : ℕ) : evalF (extRCNat r i) = Payment.extRC r i := by
    unfold extRCNat Payment.extRC; rw [evalF_fOfM_cast]; rfl
  have hintRC (r : ℕ) : evalF (intRCNat r) = Payment.intRC r := by
    unfold intRCNat Payment.intRC; rw [evalF_fOfM_cast]; rfl
  have hst0In (k : ℕ) (hk : k < 24) :
      evalF (((List.range 24).map (fun i => if i < 14 then fAdd (s0List.getD i fZero) (s2List.getD i fZero)
        else s0List.getD i fZero)).getD k fZero) = if k < 14 then s0 k + s2 k else s0 k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    by_cases h14 : k < 14
    · simp only [h14, ↓reduceIte, evalF_fAdd, hs0 k (by omega), hs2 k (by omega)]
    · simp only [h14, ↓reduceIte, hs0 k (by omega)]
  have hst0_eq (k : ℕ) (hk : k < 24) :
      evalF ((extRoundFNat ((List.range 24).map (extRCNat 1))
        (extRoundFNat ((List.range 24).map (extRCNat 0))
          (externalFNat ((List.range 24).map (fun i => if i < 14 then fAdd (s0List.getD i fZero) (s2List.getD i fZero)
            else s0List.getD i fZero))))).getD k fZero) =
        (Payment.step 0 s0 s2).1 k := by
    have hstep0 : (Payment.step 0 s0 s2).1 =
        Payment.full 1 (Payment.full 0 (Payment.external fun i => if i < 14 then s0 i + s2 i else s0 i)) := rfl
    rw [hstep0]
    have hfull : ∀ (r : ℕ) (zL : List FNat) (zF : Payment.State), zL.length = 24 →
        (∀ t < 24, evalF (zL.getD t fZero) = zF t) →
        ∀ t < 24, evalF ((extRoundFNat ((List.range 24).map (extRCNat r)) zL).getD t fZero) = Payment.full r zF t := by
      intro r zL zF hzL hzeq t ht
      rw [evalF_extRoundFNat _ _ (by simp) hzL t ht]
      unfold Payment.externalRound Payment.full
      refine external_congr _ _ (fun u hu => ?_) t ht
      dsimp only
      rw [hzeq u hu, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
        Option.map_some, Option.getD_some, hextRC]; rfl
    apply hfull 1 _ _ (extRoundFNat_length _ _) (fun t ht => hfull 0 _ _ (externalFNat_length _) (fun u hu => by
      rw [evalF_externalFNat _ (by simp) u hu]
      exact external_congr _ _ hst0In u hu) t ht) k hk
  -- Match frc0, frc1, qrc, drc, frOut, qu, qv, qw, qOut, qAux, tu, tOut
  let lF := Payment.localSelector (fixtureAttempt.w .masked)
  have hl_eq (t : ℕ) (ht : t < 16) : evalF (locSel.getD t fZero) = lF t := evalF_locSel t ht
  set frc0 := (List.range 24).map (fun i =>
    fAdd (fAdd (fMul (locSel.getD 1 fZero) (extRCNat 2 i)) (fMul (locSel.getD 9 fZero) (extRCNat 4 i)))
      (fMul (locSel.getD 10 fZero) (extRCNat 6 i)))
  set frc1 := (List.range 24).map (fun i =>
    fAdd (fAdd (fMul (locSel.getD 1 fZero) (extRCNat 3 i)) (fMul (locSel.getD 9 fZero) (extRCNat 5 i)))
      (fMul (locSel.getD 10 fZero) (extRCNat 7 i)))
  have hfrc0 (k : ℕ) (hk : k < 24) : evalF (frc0.getD k fZero) = Payment.fullRC lF 0 k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    simp only [evalF_fAdd, evalF_fMul, hl_eq 1 (by decide),
      hl_eq 9 (by decide), hl_eq 10 (by decide), hextRC]
    unfold Payment.fullRC; ring
  have hfrc1 (k : ℕ) (hk : k < 24) : evalF (frc1.getD k fZero) = Payment.fullRC lF 1 k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    simp only [evalF_fAdd, evalF_fMul, hl_eq 1 (by decide),
      hl_eq 9 (by decide), hl_eq 10 (by decide), hextRC]
    unfold Payment.fullRC; ring
  have hfrOut_eq (k : ℕ) (hk : k < 24) :
      evalF ((extRoundFNat frc1 (extRoundFNat frc0 (s0List.take 24))).getD k fZero) =
        Payment.externalRound (Payment.fullRC lF 1) (Payment.externalRound (Payment.fullRC lF 0) s0) k := by
    have hstep : ∀ (rcL : List FNat) (rcF : Payment.State) (zL : List FNat) (zF : Payment.State),
        rcL.length = 24 → zL.length = 24 →
        (∀ t < 24, evalF (rcL.getD t fZero) = rcF t) → (∀ t < 24, evalF (zL.getD t fZero) = zF t) →
        ∀ t < 24, evalF ((extRoundFNat rcL zL).getD t fZero) = Payment.externalRound rcF zF t := by
      intro rcL rcF zL zF hrcL hzL hrcE hzE t ht
      rw [evalF_extRoundFNat _ _ hrcL hzL t ht]
      unfold Payment.externalRound
      refine external_congr _ _ (fun u hu => by dsimp only; rw [hzE u hu, hrcE u hu]) t ht
    exact hstep frc1 _ _ _ (by simp [frc1]) (extRoundFNat_length _ _) hfrc1
      (hstep frc0 _ _ _ (by simp [frc0]) (by rw [List.length_take, s0List_length]; decide) hfrc0 hs0_take) k hk
  set qrc := (List.range 4).map (fun d =>
    fAdd (fAdd (fMul (locSel.getD 2 fZero) (intRCNat d)) (fMul (locSel.getD 3 fZero) (intRCNat (4 + d))))
      (fAdd (fMul (locSel.getD 4 fZero) (intRCNat (8 + d))) (fMul (locSel.getD 5 fZero) (intRCNat (12 + d)))))
  have hqrc (d : ℕ) (hd : d < 4) : evalF (qrc.getD d fZero) = Payment.quadRC lF d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd,
      Option.map_some, Option.getD_some]
    simp only [evalF_fAdd, evalF_fMul, hl_eq 2 (by decide),
      hl_eq 3 (by decide), hl_eq 4 (by decide), hl_eq 5 (by decide), hintRC]
    unfold Payment.quadRC; ring
  have hint_cong : ∀ (cL : FNat) (cF : F) (zL : List FNat) (zF : Payment.State) (uL : FNat) (uF : F),
      zL.length = 24 → evalF cL = cF → evalF uL = uF → (∀ t < 24, evalF (zL.getD t fZero) = zF t) →
      ∀ t < 24, evalF ((intRoundFNat cL zL uL).getD t fZero) = Payment.internalRound cF zF uF t := by
    intro cL cF zL zF uL uF hzL hc hu hzE t ht
    rw [evalF_intRoundFNat _ _ hzL _ t ht, hc, hu]
    unfold Payment.internalRound
    dsimp only
    have hsEq : (∑ j : Fin 24, if j.val = 0 then (uF + cF) ^ 5 else evalF (zL.getD j.val fZero)) =
        ∑ j : Fin 24, if j.val = 0 then (uF + cF) ^ 5 else zF j.val :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> [rfl; exact hzE j.val j.isLt]
    rw [hsEq]
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte]
    · simp only [ht0, ↓reduceIte, hzE t ht]
  set qu := intRoundFNat (qrc.getD 0 fZero) (s0List.take 24) (s0List.getD 0 fZero)
  set qv := intRoundFNat (qrc.getD 1 fZero) qu (s0List.getD 24 fZero)
  set qw := intRoundFNat (qrc.getD 2 fZero) qv (s0List.getD 25 fZero)
  set qOut := intRoundFNat (qrc.getD 3 fZero) qw (s0List.getD 26 fZero)
  set quF := Payment.internalRound (Payment.quadRC lF 0) s0 (s0 0)
  set qvF := Payment.internalRound (Payment.quadRC lF 1) quF (s0 24)
  set qwF := Payment.internalRound (Payment.quadRC lF 2) qvF (s0 25)
  have hs0_take_len : (s0List.take 24).length = 24 := by rw [List.length_take, s0List_length]; decide
  have hqu : ∀ t < 24, evalF (qu.getD t fZero) = quF t :=
    hint_cong _ _ _ _ _ _ hs0_take_len (hqrc 0 (by decide)) (hs0 0 (by decide)) hs0_take
  have hqv : ∀ t < 24, evalF (qv.getD t fZero) = qvF t :=
    hint_cong _ _ _ _ _ _ (intRoundFNat_length _ _ _) (hqrc 1 (by decide)) (hs0 24 (by decide)) hqu
  have hqw : ∀ t < 24, evalF (qw.getD t fZero) = qwF t :=
    hint_cong _ _ _ _ _ _ (intRoundFNat_length _ _ _) (hqrc 2 (by decide)) (hs0 25 (by decide)) hqv
  have hqOut : ∀ t < 24, evalF (qOut.getD t fZero) = (Payment.fourRounds (Payment.quadRC lF) s0).1 t :=
    hint_cong _ _ _ _ _ _ (intRoundFNat_length _ _ _) (hqrc 3 (by decide)) (hs0 26 (by decide)) hqw
  set drc := (List.range 2).map (fun d =>
    fAdd (fAdd (fMul (locSel.getD 6 fZero) (intRCNat (16 + d))) (fMul (locSel.getD 7 fZero) (intRCNat (18 + d))))
      (fMul (locSel.getD 8 fZero) (intRCNat (20 + d))))
  have hdrc (d : ℕ) (hd : d < 2) : evalF (drc.getD d fZero) = Payment.doubleRC lF d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd,
      Option.map_some, Option.getD_some]
    simp only [evalF_fAdd, evalF_fMul, hl_eq 6 (by decide),
      hl_eq 7 (by decide), hl_eq 8 (by decide), hintRC]
    unfold Payment.doubleRC; ring
  set tu := intRoundFNat (drc.getD 0 fZero) (s0List.take 24) (s0List.getD 0 fZero)
  set tOut := intRoundFNat (drc.getD 1 fZero) tu (tu.getD 0 fZero)
  have htu : ∀ t < 24, evalF (tu.getD t fZero) = Payment.internalRound (Payment.doubleRC lF 0) s0 (s0 0) t :=
    hint_cong _ _ _ _ _ _ hs0_take_len (hdrc 0 (by decide)) (hs0 0 (by decide)) hs0_take
  have htOut : ∀ t < 24, evalF (tOut.getD t fZero) = Payment.twoRounds (Payment.doubleRC lF) s0 t :=
    hint_cong _ _ _ _ _ _ (intRoundFNat_length _ _ _) (hdrc 1 (by decide)) (htu 0 (by decide)) htu
  have hblk : evalF blk = Payment.block (fixtureAttempt.w .masked) := evalF_blk
  unfold poseidonQuadNat Payment.evaluatePoseidon24Quad
  dsimp only
  by_cases hg6 : g < 6
  · rw [ite_eq_left hg6, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hg6),
      List.getElem?_map, List.getElem?_range hg6, Option.map_some, Option.getD_some]
    simp only [evalF_fMul, evalF_fAdd, evalF_fSub, hblk, evalF_packFNat,
      hl_eq 0 (by decide), hl_eq 1 (by decide), hl_eq 2 (by decide), hl_eq 3 (by decide),
      hl_eq 4 (by decide), hl_eq 5 (by decide), hl_eq 6 (by decide), hl_eq 7 (by decide),
      hl_eq 8 (by decide), hl_eq 9 (by decide), hl_eq 10 (by decide)]
    have hpk (aL : List FNat) (aF : Payment.State) (h : ∀ t < 24, evalF (aL.getD t fZero) = aF t) :
        Payment.pack (fun k => evalF (aL.getD k fZero)) g = Payment.pack aF g := by
      unfold Payment.pack; refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [h (4 * g + j.val) (by omega)]
    rw [hpk s1List s1 (fun t ht => hs1 t (by omega)), hpk _ _ hst0_eq, hpk _ _ hfrOut_eq,
      hpk _ _ hqOut, hpk _ _ htOut]
    ring
  · have hg_eq : g = 6 := by omega
    subst hg_eq
    rw [ite_eq_right (by decide : ¬ (6 : ℕ) < 6), List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    simp only [evalF_fMul, evalF_fAdd, hblk, evalF_packFNat,
      hl_eq 2 (by decide), hl_eq 3 (by decide), hl_eq 4 (by decide), hl_eq 5 (by decide)]
    have haux : Payment.pack (fun k => evalF ([fSub (s0List.getD 24 fZero) (qu.getD 0 fZero),
        fSub (s0List.getD 25 fZero) (qv.getD 0 fZero),
        fSub (s0List.getD 26 fZero) (qw.getD 0 fZero), fZero].getD k fZero)) 0 =
        Payment.pack (Payment.fourRounds (Payment.quadRC lF) s0).2 0 := by
      unfold Payment.pack
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Nat.mul_zero, Nat.zero_add]
      fin_cases j
      · simp only [Fin.val_zero, Nat.add_zero, List.getD_cons_zero, evalF_fSub, hs0 24 (by decide), hqu 0 (by decide), Payment.fourRounds, quF]
      · simp only [Fin.val_one, List.getD_cons_succ, List.getD_cons_zero, evalF_fSub, hs0 25 (by decide), hqv 0 (by decide), Payment.fourRounds, quF, qvF]
      · simp only [Fin.val_two, List.getD_cons_succ, List.getD_cons_zero, evalF_fSub, hs0 26 (by decide), hqw 0 (by decide), Payment.fourRounds, quF, qvF, qwF]
      · simp only [show (3 : Fin 4).val = 3 from rfl, List.getD_cons_succ, List.getD_cons_zero, evalF_fZero, Payment.fourRounds]
    rw [haux]; ring

private theorem st_digests_ok :
    (List.range 10).all (fun k =>
      if hk : k < 10 then
        decide (((stAnchorNat.getD k 0 : ℕ) : M) = fixturePay.toStatement.anchor ⟨k, hk⟩) &&
        decide (((stNullifierNat.getD k 0 : ℕ) : M) = fixturePay.toStatement.nullifier ⟨k, hk⟩) &&
        decide (((stChangeNat.getD k 0 : ℕ) : M) = fixturePay.toStatement.change ⟨k, hk⟩) &&
        decide (((stNextRootNat.getD k 0 : ℕ) : M) = fixturePay.toStatement.nextRoot ⟨k, hk⟩) &&
        decide (((stAfterNat 1 k : ℕ) : M) = fixturePay.toStatement.after 1 ⟨k, hk⟩)
      else true) = true := by decide

private theorem st_frontier_ok :
    (List.range 20).all (fun lvl =>
      (List.range 10).all (fun k =>
        if hk : k < 10 then
          decide (((stFrontierNat lvl k : ℕ) : M) = fixturePay.toStatement.frontier lvl ⟨k, hk⟩)
        else true)) = true := by decide

private theorem evalF_payValNat (r i : ℕ) (hr : r < 1024) (hi : i < 96) :
    evalF (payValNat r i) =
      Payment.Pin3.payment fixturePay.toStatement r
        (fun k => fixtureClaim.messages.answers 0 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
        (fun k => fixtureClaim.messages.answers 1 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
        (fun k => fixtureClaim.messages.answers 2 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) i := by
  set z := fun k => fixtureClaim.messages.answers 0 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)
  set y := fun k => fixtureClaim.messages.answers 1 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)
  set x := fun k => fixtureClaim.messages.answers 2 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)
  have hz (k : ℕ) : evalF (s0List.getD (k % 27) fZero) = z k := s012_eq 0 k
  have hy (k : ℕ) : evalF (s1List.getD (k % 27) fZero) = y k := s012_eq 1 k
  have hx (k : ℕ) : evalF (s2List.getD (k % 27) fZero) = x k := s012_eq 2 k
  unfold payValNat Payment.Pin3.payment
  by_cases h1019 : r = 1019
  · rw [ite_eq_left h1019, ite_eq_left h1019]; unfold Payment.Pin3.sentinel
    split_ifs <;> simp only [evalF_fSub, evalF_fMul, evalF_fOne, evalF_fZero, hz]
  · rw [ite_eq_right h1019, ite_eq_right h1019]; unfold Payment.payment
    by_cases h24 : i < 24
    · rw [ite_eq_left h24, ite_eq_left h24]
      by_cases h1718 : r = 1017 ∨ r = 1018
      · rw [ite_eq_left h1718, ite_eq_left h1718]; unfold Payment.occupancy
        change _ = (let bit := z 0; if i = 0 then bit * (bit - 1) else if i = 1 then z 11 * z 1 - bit
          else if i < 13 then (1 - bit) * z (i - 1) else if i = 13 then if r = 1017 then z 12 * (1 - bit) else bit - 0 else 0)
        split_ifs <;> simp only [evalF_fMul, evalF_fSub, evalF_fOne, evalF_fZero, hz, sub_zero]
      · rw [ite_eq_right h1718, ite_eq_right h1718]
        by_cases hm16 : r % 16 = 0
        · rw [ite_eq_left hm16, ite_eq_left hm16]; unfold Payment.initial
          have hnode : (payNodeB (r / 16) = true) ↔ Payment.node (r / 16) := by
            unfold payNodeB Payment.node; simp [Bool.or_eq_true, Bool.and_eq_true]
          have hfix : (payFixedB (r / 16) = true) ↔ Payment.fixed fixturePay.toStatement (r / 16) := by
            unfold payFixedB Payment.fixed; change _ ↔ (r / 16 = 3 ∨ r / 16 = 29 ∨ r / 16 = 32 ∨ (false = false ∧ (r / 16 = 27 ∨ r / 16 = 28)))
            simp [Bool.or_eq_true]; omega
          have hnote : (payNoteB (r / 16) = true) ↔ Payment.note fixturePay.toStatement (r / 16) := by
            unfold payNoteB Payment.note; change _ ↔ (r / 16 = 1 ∨ r / 16 = 30 ∨ (false = true ∧ r / 16 = 27))
            simp [Bool.or_eq_true]
          by_cases hn : Payment.node (r / 16)
          · rw [ite_eq_left (hnode.mpr hn), ite_eq_left hn]
            split_ifs <;> simp only [evalF_fZero, evalF_fSub, evalF_fOfM_cast, hz, Nat.cast_ofNat]
          · rw [ite_eq_right (mt hnode.mp hn), ite_eq_right hn]
            have hor : ((payFixedB (r / 16) || payNoteB (r / 16) || r / 16 == 0 || r / 16 == 25) = true) ↔
                (Payment.fixed fixturePay.toStatement (r / 16) ∨ Payment.note fixturePay.toStatement (r / 16) ∨
                  r / 16 = 0 ∨ r / 16 = 25) := by
              simp only [Bool.or_eq_true, beq_iff_eq, hfix, hnote]; tauto
            by_cases hc : Payment.fixed fixturePay.toStatement (r / 16) ∨ Payment.note fixturePay.toStatement (r / 16) ∨
                r / 16 = 0 ∨ r / 16 = 25
            · rw [ite_eq_left (hor.mpr hc), ite_eq_left hc]
              have hdom : evalF (if r / 16 = 0 then fOfM 0x41530001 else if r / 16 = 25 then fOfM 0x41530002
                  else if payNoteB (r / 16) = true then fOfM 0x41530003 else fZero) =
                  if r / 16 = 0 then (0x41530001 : F) else if r / 16 = 25 then 0x41530002
                  else if Payment.note fixturePay.toStatement (r / 16) then 0x41530003 else 0 := by
                by_cases h0 : r / 16 = 0
                · rw [ite_eq_left h0, ite_eq_left h0, evalF_fOfM_cast, Nat.cast_ofNat]
                · rw [ite_eq_right h0, ite_eq_right h0]
                  by_cases h25 : r / 16 = 25
                  · rw [ite_eq_left h25, ite_eq_left h25, evalF_fOfM_cast, Nat.cast_ofNat]
                  · rw [ite_eq_right h25, ite_eq_right h25]
                    by_cases hnt : Payment.note fixturePay.toStatement (r / 16)
                    · rw [ite_eq_left (hnote.mpr hnt), ite_eq_left hnt, evalF_fOfM_cast, Nat.cast_ofNat]
                    · rw [ite_eq_right (mt hnote.mp hnt), ite_eq_right hnt, evalF_fZero]
              have hlen : evalF (if r / 16 = 0 then fOfM 10 else if r / 16 = 25 then fOfM 20
                  else if payNoteB (r / 16) = true then fOfM 22 else fZero) =
                  if r / 16 = 0 then (10 : F) else if r / 16 = 25 then 20
                  else if Payment.note fixturePay.toStatement (r / 16) then 22 else 0 := by
                by_cases h0 : r / 16 = 0
                · rw [ite_eq_left h0, ite_eq_left h0, evalF_fOfM_cast, Nat.cast_ofNat]
                · rw [ite_eq_right h0, ite_eq_right h0]
                  by_cases h25 : r / 16 = 25
                  · rw [ite_eq_left h25, ite_eq_left h25, evalF_fOfM_cast, Nat.cast_ofNat]
                  · rw [ite_eq_right h25, ite_eq_right h25]
                    by_cases hnt : Payment.note fixturePay.toStatement (r / 16)
                    · rw [ite_eq_left (hnote.mpr hnt), ite_eq_left hnt, evalF_fOfM_cast, Nat.cast_ofNat]
                    · rw [ite_eq_right (mt hnote.mp hnt), ite_eq_right hnt, evalF_fZero]
              by_cases hi14 : i = 14
              · dsimp only; rw [evalF_fSub, hz, ite_eq_left hi14, ite_eq_left hi14, hdom]
              · dsimp only; rw [evalF_fSub, hz, ite_eq_right hi14, ite_eq_right hi14]
                by_cases hi15 : i = 15
                · rw [ite_eq_left hi15, ite_eq_left hi15, hlen]
                · rw [ite_eq_right hi15, ite_eq_right hi15, evalF_fZero]
            · rw [ite_eq_right (mt hor.mp hc), ite_eq_right hc, evalF_fZero]
        · rw [ite_eq_right hm16, ite_eq_right hm16, evalF_fZero]
    · rw [ite_eq_right h24, ite_eq_right h24]
      by_cases h48 : i < 48
      · rw [ite_eq_left h48, ite_eq_left h48]
        have hch : payChunkN (r / 16) = Payment.chunk fixturePay.toStatement (r / 16) := by
          unfold payChunkN Payment.chunk
          have hnode : (payNodeB (r / 16) = true) ↔ Payment.node (r / 16) := by
            unfold payNodeB Payment.node; simp [Bool.or_eq_true, Bool.and_eq_true]
          have hfix : (payFixedB (r / 16) = true) ↔ Payment.fixed fixturePay.toStatement (r / 16) := by
            unfold payFixedB Payment.fixed; change _ ↔ (r / 16 = 3 ∨ r / 16 = 29 ∨ r / 16 = 32 ∨ (false = false ∧ (r / 16 = 27 ∨ r / 16 = 28)))
            simp [Bool.or_eq_true]; omega
          by_cases hf : Payment.fixed fixturePay.toStatement (r / 16)
          · simp [hf, hfix.mpr hf]
          · simp only [hf, mt hfix.mp hf, Bool.false_eq_true, ↓reduceIte]
            by_cases h26 : r / 16 = 26
            · simp [h26]
            · simp only [h26, beq_iff_eq, ↓reduceIte]
              by_cases h8 : r / 16 = 2 ∨ r / 16 = 31 ∨ r / 16 = 28
              · rcases h8 with h | h | h <;> simp [h]
              · have h8b : ¬ ((r / 16 == 2 || r / 16 == 31 || r / 16 == 28) = true) := by simp [Bool.or_eq_true]; tauto
                simp only [h8, h8b, ↓reduceIte]
                by_cases h10 : r / 16 = 0 ∨ Payment.node (r / 16)
                · rcases h10 with h | h
                  · simp [h]
                  · simp [h, hnode.mpr h]
                · have h10b : ¬ ((r / 16 == 0 || payNodeB (r / 16)) = true) := by
                    rw [Bool.or_eq_true, beq_iff_eq, hnode]; exact h10
                  rw [ite_eq_right h10, ite_eq_right h10b]
                  rfl
        rw [hch]
        by_cases h1 : r / 16 < 57 ∧ r % 16 = 12 ∧ Payment.chunk fixturePay.toStatement (r / 16) ≤ i - 24
        · rw [ite_eq_left h1, ite_eq_left h1, hz]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1
          · rw [ite_eq_left h2, ite_eq_left h2]; unfold Payment.path
            split_ifs <;> simp only [evalF_fMul, evalF_fSub, evalF_fOne, evalF_fZero, hz, hy]
          · rw [ite_eq_right h2, ite_eq_right h2, evalF_fZero]
      · rw [ite_eq_right h48, ite_eq_right h48]
        by_cases h84 : i < 84
        · rw [ite_eq_left h84, ite_eq_left h84]
          have hbin : ∀ (vL : ℕ → FNat) (vF : ℕ → F), (∀ j < 30, evalF (vL j) = vF j) →
              evalF ((List.range 30).foldl (fun acc j => fAdd acc (fSmulM (2 ^ j % pNat) (vL j))) fZero) =
                Payment.binaryValue vF := by
            intro vL vF hv
            rw [foldl_fAdd_evalF, evalF_fZero, zero_add, sum_range_map_evalF]
            unfold Payment.binaryValue
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [evalF_fSmulM, cast_mod_pNat, Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat, hv j.val j.isLt]
          by_cases ha : r = 1008 ∨ r = 1010 ∨ r = 1012
          · rw [ite_eq_left ha, ite_eq_left ha]; unfold Payment.amount Payment.bits
            have hv (j : ℕ) : evalF (if j < 10 then s0List.getD (j % 27) fZero else if j < 20 then s1List.getD ((j - 10) % 27) fZero else s2List.getD ((j - 20) % 27) fZero) =
                if j < 10 then z j else if j < 20 then y (j - 10) else x (j - 20) := by
              split_ifs <;> simp only [hz, hy, hx]
            by_cases hk30 : i - 48 = 30
            · rw [ite_eq_left hk30, ite_eq_left hk30, evalF_fSub, hz]
              congr 1; exact hbin _ _ (fun j _ => hv j)
            · rw [ite_eq_right hk30, ite_eq_right hk30]
              by_cases hk31 : i - 48 = 31
              · rw [ite_eq_left hk31, ite_eq_left hk31, hy]
              · rw [ite_eq_right hk31, ite_eq_right hk31]
                by_cases hk32 : i - 48 = 32
                · rw [ite_eq_left hk32, ite_eq_left hk32, hx]
                · rw [ite_eq_right hk32, ite_eq_right hk32]
                  by_cases hklt : i - 48 < 30
                  · rw [ite_eq_left hklt, ite_eq_left hklt, evalF_fSub, evalF_fMul, hv]
                    ring
                  · rw [ite_eq_right hklt, ite_eq_right hklt, evalF_fZero]
          · rw [ite_eq_right ha, ite_eq_right ha]
            by_cases hc : r = 1014
            · rw [ite_eq_left hc, ite_eq_left hc]; unfold Payment.conservation Payment.bits
              have hv (j : ℕ) : evalF (if j < 16 then s0List.getD ((3 + j) % 27) fZero else s1List.getD ((j - 14) % 27) fZero) =
                  if j < 16 then z (3 + j) else y (j - 14) := by
                split_ifs <;> simp only [hz, hy]
              by_cases hk30 : i - 48 = 30
              · rw [ite_eq_left hk30, ite_eq_left hk30, evalF_fSub, hz]
                congr 1; exact hbin _ _ (fun j _ => hv j)
              · rw [ite_eq_right hk30, ite_eq_right hk30]
                by_cases hk33 : i - 48 = 33
                · rw [ite_eq_left hk33, ite_eq_left hk33, evalF_fSub, evalF_fSub, hz, hz, hz]
                · rw [ite_eq_right hk33, ite_eq_right hk33]
                  by_cases hk34 : i - 48 = 34
                  · rw [ite_eq_left hk34, ite_eq_left hk34, evalF_fSub, evalF_fSub, hy, hy, evalF_fOfM_cast, Nat.cast_ofNat]; rfl
                  · rw [ite_eq_right hk34, ite_eq_right hk34]
                    by_cases hklt : i - 48 < 30
                    · rw [ite_eq_left hklt, ite_eq_left hklt, evalF_fSub, evalF_fMul, hv]
                      ring
                    · rw [ite_eq_right hklt, ite_eq_right hklt, evalF_fZero]
            · rw [ite_eq_right hc, ite_eq_right hc, evalF_fZero]
        · rw [ite_eq_right h84, ite_eq_right h84]
          by_cases h94 : i < 94
          · rw [ite_eq_left h94, dif_pos h94]; unfold Payment.digests
            have hcarry : Payment.carry fixturePay.toStatement = 1 := rfl
            rw [hcarry]
            have hdig (k : Fin 10) := List.all_eq_true.mp st_digests_ok k.val (List.mem_range.mpr k.isLt)
            have hanch (k : Fin 10) : evalF (fOfM (stAnchorNat.getD k.val 0)) = algebraMap M F (fixturePay.toStatement.anchor k) := by
              have h := hdig k; simp only [k.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
              rw [evalF_fOfM, h.1.1.1.1]
            have hnull (k : Fin 10) : evalF (fOfM (stNullifierNat.getD k.val 0)) = algebraMap M F (fixturePay.toStatement.nullifier k) := by
              have h := hdig k; simp only [k.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
              rw [evalF_fOfM, h.1.1.1.2]
            have hchg (k : Fin 10) : evalF (fOfM (stChangeNat.getD k.val 0)) = algebraMap M F (fixturePay.toStatement.change k) := by
              have h := hdig k; simp only [k.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
              rw [evalF_fOfM, h.1.1.2]
            have hnext (k : Fin 10) : evalF (fOfM (stNextRootNat.getD k.val 0)) = algebraMap M F (fixturePay.toStatement.nextRoot k) := by
              have h := hdig k; simp only [k.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
              rw [evalF_fOfM, h.1.2]
            have haft1 (k : Fin 10) : evalF (fOfM (stAfterNat 1 k.val)) = algebraMap M F (fixturePay.toStatement.after 1 k) := by
              have h := hdig k; simp only [k.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
              rw [evalF_fOfM, h.2]
            have hfr (lvl : ℕ) (hlvl : lvl < 20) (k : Fin 10) :
                evalF (fOfM (stFrontierNat lvl k.val)) = algebraMap M F (fixturePay.toStatement.frontier lvl k) := by
              have h := List.all_eq_true.mp (List.all_eq_true.mp st_frontier_ok lvl (List.mem_range.mpr hlvl)) k.val (List.mem_range.mpr k.isLt)
              simp only [k.isLt, ↓reduceDIte, decide_eq_true_eq] at h
              rw [evalF_fOfM, h]
            by_cases hl11 : r % 16 = 11
            · rw [ite_eq_left hl11, ite_eq_left hl11]
              simp only [evalF_fAdd]
              have ht0 : evalF (if r / 16 = 56 then fSub (s0List.getD ((i - 84) % 27) fZero) (fOfM (stAnchorNat.getD (i - 84) 0)) else fZero) =
                  if r / 16 = 56 then z (i - 84) - algebraMap M F (fixturePay.toStatement.anchor ⟨i - 84, by omega⟩) else 0 := by
                by_cases h : r / 16 = 56
                · simp only [h, ↓reduceIte, evalF_fSub, hz, hanch ⟨i - 84, by omega⟩]
                · simp only [h, ↓reduceIte, evalF_fZero]
              have ht1 : evalF (if r / 16 = 26 then fSub (s0List.getD ((i - 84) % 27) fZero) (fOfM (stNullifierNat.getD (i - 84) 0)) else fZero) =
                  if r / 16 = 26 then z (i - 84) - algebraMap M F (fixturePay.toStatement.nullifier ⟨i - 84, by omega⟩) else 0 := by
                by_cases h : r / 16 = 26
                · simp only [h, ↓reduceIte, evalF_fSub, hz, hnull ⟨i - 84, by omega⟩]
                · simp only [h, ↓reduceIte, evalF_fZero]
              have ht2 : evalF (if r / 16 = 31 then fSub (s0List.getD ((i - 84) % 27) fZero) (fOfM (stChangeNat.getD (i - 84) 0)) else fZero) =
                  if r / 16 = 31 then z (i - 84) - algebraMap M F (fixturePay.toStatement.change ⟨i - 84, by omega⟩) else 0 := by
                by_cases h : r / 16 = 31
                · simp only [h, ↓reduceIte, evalF_fSub, hz, hchg ⟨i - 84, by omega⟩]
                · simp only [h, ↓reduceIte, evalF_fZero]
              have ht3 : evalF (if r / 16 = 53 then fSub (s0List.getD ((i - 84) % 27) fZero) (fOfM (stNextRootNat.getD (i - 84) 0)) else fZero) =
                  if r / 16 = 53 then z (i - 84) - algebraMap M F (fixturePay.toStatement.nextRoot ⟨i - 84, by omega⟩) else 0 := by
                by_cases h : r / 16 = 53
                · simp only [h, ↓reduceIte, evalF_fSub, hz, hnext ⟨i - 84, by omega⟩]
                · simp only [h, ↓reduceIte, evalF_fZero]
              have ht4 : evalF (if r / 16 = 34 then fSub (s0List.getD ((i - 84) % 27) fZero) (fOfM (stAfterNat 1 (i - 84))) else fZero) =
                  if 1 < 20 ∧ r / 16 = 33 + 1 then z (i - 84) - algebraMap M F (fixturePay.toStatement.after 1 ⟨i - 84, by omega⟩) else 0 := by
                by_cases h : r / 16 = 34
                · have h' : 1 < 20 ∧ r / 16 = 33 + 1 := by omega
                  rw [ite_eq_left h, ite_eq_left h', evalF_fSub, hz, haft1 ⟨i - 84, by omega⟩]
                · have h' : ¬ (1 < 20 ∧ r / 16 = 33 + 1) := by omega
                  rw [ite_eq_right h, ite_eq_right h', evalF_fZero]
              have hnot28 : ¬ (r / 16 = 28 ∧ fixturePay.toStatement.transfer = true) := by simp [fixturePay]
              rw [ht0, ht1, ht2, ht3, ht4, ite_eq_right hnot28]
              ring
            · rw [ite_eq_right hl11, ite_eq_right hl11]
              by_cases hb : 34 ≤ r / 16 ∧ r / 16 < 54
              · rw [ite_eq_left hb, ite_eq_left hb]
                change evalF (if (5 : ℕ).testBit (r / 16 - 34) = true then _ else _) =
                  if (5 : ℕ).testBit (r / 16 - 34) = true then _ else _
                by_cases hbit : (5 : ℕ).testBit (r / 16 - 34) = true
                · rw [ite_eq_left hbit, ite_eq_left hbit]
                  by_cases hm12 : r % 16 = 12
                  · rw [ite_eq_left hm12, ite_eq_left hm12, evalF_fSub, hz, hfr (r / 16 - 34) (by omega) ⟨i - 84, by omega⟩]
                  · rw [ite_eq_right hm12, ite_eq_right hm12, evalF_fZero]
                · rw [ite_eq_right hbit, ite_eq_right hbit]
                  by_cases hm0 : r % 16 = 0
                  · rw [ite_eq_left hm0, ite_eq_left hm0, evalF_fSub, hz, evalF_fOfM_cast]; rfl
                  · rw [ite_eq_right hm0, ite_eq_right hm0, evalF_fZero]
              · rw [ite_eq_right hb, ite_eq_right hb, evalF_fZero]
          · rw [ite_eq_right h94, dif_neg h94]; unfold Payment.scalar
            have htrF : fixturePay.toStatement.transfer = false := rfl
            have hass : fixturePay.toStatement.asset = (77 : M) := rfl
            have hamt : fixturePay.toStatement.amount = (700 : M) := rfl
            rw [htrF, hass, hamt]
            by_cases h94e : i = 94
            · rw [ite_eq_left h94e, ite_eq_left h94e]
              by_cases hr44 : r = 44
              · rw [ite_eq_left hr44, ite_eq_left hr44, evalF_fSub, hz, evalF_fOfM]; rfl
              · rw [ite_eq_right hr44, ite_eq_right hr44, evalF_fZero]
            · rw [ite_eq_right h94e, ite_eq_right h94e]
              by_cases hr508 : r = 508
              · have hr508' : r = 508 ∨ false = true ∧ r = 460 := Or.inl hr508
                rw [ite_eq_left hr508, ite_eq_left hr508', evalF_fSub, hz, evalF_fOfM]; rfl
              · have hr508' : ¬ (r = 508 ∨ false = true ∧ r = 460) := by simp [hr508]
                rw [ite_eq_right hr508, ite_eq_right hr508']
                by_cases hr1010 : r = 1010
                · have hr1010' : false = false ∧ r = 1010 := ⟨rfl, hr1010⟩
                  rw [ite_eq_left hr1010, ite_eq_left hr1010', evalF_fSub, hz, evalF_fOfM]; rfl
                · have hr1010' : ¬ (false = false ∧ r = 1010) := by simp [hr1010]
                  rw [ite_eq_right hr1010, ite_eq_right hr1010', evalF_fZero]

private theorem payVal_zero_of_not_active (r i : ℕ) (hr : r < 1024) (hact : payRowActive r = false) :
    Payment.Pin3.payment fixturePay.toStatement r
      (fun k => fixtureClaim.messages.answers 0 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
      (fun k => fixtureClaim.messages.answers 1 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
      (fun k => fixtureClaim.messages.answers 2 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) i = 0 := by
  unfold payRowActive at hact
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hact
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1019, h1017⟩, h1018⟩, h1008⟩, h1010⟩, h1012⟩, h1014⟩, h44⟩, h508⟩, hmod0⟩, hmod12⟩, hpath⟩, hmod11⟩ := hact
  unfold Payment.Pin3.payment Payment.payment
  rw [ite_eq_right h1019]
  by_cases h24 : i < 24
  · rw [ite_eq_left h24, ite_eq_right (by omega : ¬ (r = 1017 ∨ r = 1018))]
    by_cases hm0 : r % 16 = 0
    · rw [ite_eq_left hm0]; unfold Payment.initial
      have hge57 : 57 ≤ r / 16 := by rcases hmod0 with h | h <;> [exact (h hm0).elim; omega]
      have hn : ¬ Payment.node (r / 16) := by unfold Payment.node; omega
      have hfn : ¬ (Payment.fixed fixturePay.toStatement (r / 16) ∨ Payment.note fixturePay.toStatement (r / 16) ∨
          r / 16 = 0 ∨ r / 16 = 25) := by unfold Payment.fixed Payment.note; omega
      rw [ite_eq_right hn, ite_eq_right hfn]
    · rw [ite_eq_right hm0]
  · rw [ite_eq_right h24]
    by_cases h48 : i < 48
    · rw [ite_eq_left h48]
      have hc1 : ¬ (r / 16 < 57 ∧ r % 16 = 12 ∧ Payment.chunk fixturePay.toStatement (r / 16) ≤ i - 24) := by
        rintro ⟨a, b, _⟩; rcases hmod12 with h | h <;> [exact h a; exact h b]
      have hc2 : ¬ (57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1) := by
        rintro ⟨a, b, c⟩; rcases hpath with h | h <;> [rcases h with h | h; exact h c] <;> omega
      rw [ite_eq_right hc1, ite_eq_right hc2]
    · rw [ite_eq_right h48]
      by_cases h84 : i < 84
      · rw [ite_eq_left h84, ite_eq_right (by omega : ¬ (r = 1008 ∨ r = 1010 ∨ r = 1012)), ite_eq_right h1014]
      · rw [ite_eq_right h84]
        by_cases h94 : i < 94
        · rw [dif_pos h94]; unfold Payment.digests
          have hcarry : Payment.carry fixturePay.toStatement = 1 := rfl
          rw [hcarry]
          by_cases hm11 : r % 16 = 11
          · rw [ite_eq_left hm11]
            have hb : r / 16 ≠ 56 ∧ r / 16 ≠ 26 ∧ r / 16 ≠ 31 ∧ r / 16 ≠ 53 ∧ r / 16 ≠ 34 := by
              rcases hmod11 with h | h
              · exact (h hm11).elim
              · omega
            have htr : fixturePay.toStatement.transfer = false := rfl
            have h34 : ¬ (1 < 20 ∧ r / 16 = 33 + 1) := by omega
            have h28 : ¬ (r / 16 = 28 ∧ fixturePay.toStatement.transfer = true) := by rw [htr]; simp
            rw [ite_eq_right hb.1, ite_eq_right hb.2.1, ite_eq_right hb.2.2.1,
              ite_eq_right hb.2.2.2.1, ite_eq_right h34, ite_eq_right h28]
            ring
          · rw [ite_eq_right hm11]
            by_cases hb : 34 ≤ r / 16 ∧ r / 16 < 54
            · rw [ite_eq_left hb]
              have hm0 : r % 16 ≠ 0 := by rcases hmod0 with h | h <;> [exact h; omega]
              have hm12 : r % 16 ≠ 12 := by rcases hmod12 with h | h <;> [omega; exact h]
              split_ifs <;> first | exact (hm12 ‹_›).elim | exact (hm0 ‹_›).elim | rfl
            · rw [ite_eq_right hb]
        · rw [dif_neg h94]; unfold Payment.scalar
          have htr : fixturePay.toStatement.transfer = false := rfl
          rw [htr]
          split_ifs <;> first | exact (h44 ‹_›).elim | exact (h508 ‹_›).elim | exact (h1010 ‹_›).elim | simp_all

private theorem evalF_pay24Val (g : ℕ) (hg : g < 24) :
    evalF (pay24Val.getD g fZero) =
      ∑ r : Fin 1024, Payment.selector (fixtureAttempt.w .masked) r.val *
        Payment.pack (Payment.Pin3.payment fixturePay.toStatement r.val
          (fun k => fixtureClaim.messages.answers 0 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
          (fun k => fixtureClaim.messages.answers 1 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
          (fun k => fixtureClaim.messages.answers 2 (IOP.baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))) g := by
  have hlane : payLaneNat (payActiveRows.map (fun r => (r, selAtFNat wMaskedList r))) g = pay24Val.getD g fZero := by
    by_cases h6 : g < 6
    · have h := of_decide_eq_true (List.all_eq_true.mp pay24_c0 g (List.mem_range.mpr h6))
      rwa [Nat.zero_add] at h
    · by_cases h12 : g < 12
      · have h := of_decide_eq_true (List.all_eq_true.mp pay24_c1 (g - 6) (List.mem_range.mpr (by omega)))
        rwa [show 6 + (g - 6) = g by omega] at h
      · by_cases h18 : g < 18
        · have h := of_decide_eq_true (List.all_eq_true.mp pay24_c2 (g - 12) (List.mem_range.mpr (by omega)))
          rwa [show 12 + (g - 12) = g by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp pay24_c3 (g - 18) (List.mem_range.mpr (by omega)))
          rwa [show 18 + (g - 18) = g by omega] at h
  rw [← hlane]; unfold payLaneNat
  rw [foldl_fAdd_evalF, evalF_fZero, zero_add, payActiveRows_eq, List.map_map]
  have hsum_filter : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → F),
      ((l.filter p).map f).sum = (l.map (fun r => if p r then f r else 0)).sum := by
    intro l p f
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p x <;> simp [hp, ih]
  change (((List.range 1024).filter payRowActive).map
      (fun r => evalF (fMul (selAtFNat wMaskedList r) (packFNat (payValNat r) g)))).sum = _
  rw [hsum_filter, ← list_ofFn_eq_map_range, List.sum_ofFn]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases hact : payRowActive r.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    symm; apply mul_eq_zero_of_right; unfold Payment.pack
    apply Finset.sum_eq_zero; intro j _
    rw [payVal_zero_of_not_active r.val (4 * g + j.val) r.isLt hact, mul_zero]
  · simp only [↓reduceIte, evalF_fMul, evalF_selAt_masked, evalF_packFNat]
    congr 1; unfold Payment.pack
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [evalF_payValNat r.val (4 * g + j.val) r.isLt (by omega)]

private theorem pin3EdgesList_eq : pin3EdgesList = Payment.Pin3.edges := rfl

private theorem evalF_atSlotNat (side : Payment.Edge → Payment.Endpoint) (slotJ : ℕ) (z1 z2 : FNat) :
    let p := atSlotNat side slotJ z1 z2
    let q := Payment.Pin3.atSlot fixturePay.toStatement (fixtureAttempt.w .masked)
      (fun i => fixtureClaim.messages.answers (Fin.castLE (by decide) i)) side slotJ (evalF z1, evalF z2)
    evalF p.1 = q.1 ∧ evalF p.2 = q.2 := by
  unfold atSlotNat Payment.Pin3.atSlot
  have hfold : ∀ (n : ℕ) (hn : n ≤ 139) (acc : FNat × FNat),
      let res := (List.range n).foldl (fun (a : FNat × FNat) idx =>
        let e := pin3EdgesList.getD idx ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
        let ep := side e
        if ep.slot = slotJ then
          let ar := selAtFNat wMaskedList ep.r
          (fAdd a.1 (fMul ar (patternEvalNat idx ep z1)),
           if edgeEnabledNat e then fAdd a.2 ar else a.2)
        else a) acc
      (evalF res.1 = evalF acc.1 + ∑ i ∈ Finset.range n,
        if hi : i < 139 then
          let idx : Fin 139 := ⟨i, hi⟩
          if (side (Payment.Pin3.edge idx)).slot = slotJ then
            Payment.selector (fixtureAttempt.w .masked) (side (Payment.Pin3.edge idx)).r *
              (Payment.Pin3.pattern (fun c _ => fixtureClaim.messages.answers 0 (IOP.baseCol c))
                idx (side (Payment.Pin3.edge idx))).eval (evalF z1)
          else 0
        else 0) ∧
      (evalF res.2 = evalF acc.2 + ∑ i ∈ Finset.range n,
        if hi : i < 139 then
          let idx : Fin 139 := ⟨i, hi⟩
          if (side (Payment.Pin3.edge idx)).slot = slotJ then
            if Payment.Pin3.enabled fixturePay.toStatement idx then
              Payment.selector (fixtureAttempt.w .masked) (side (Payment.Pin3.edge idx)).r
            else 0
          else 0
        else 0) := by
    intro n
    induction n with
    | zero => intro _ acc; simp
    | succ n ih =>
      intro hn acc
      have hlt : n < 139 := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨ih1, ih2⟩ := ih (by omega) acc
      have hedge : pin3EdgesList.getD n ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ =
          Payment.Pin3.edge ⟨n, hlt⟩ := by
        rw [pin3EdgesList_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [Payment.Pin3.length_edges]; exact hlt), Option.getD_some]
        rfl
      have hen : edgeEnabledNat (Payment.Pin3.edge ⟨n, hlt⟩) =
          Payment.Pin3.enabled fixturePay.toStatement ⟨n, hlt⟩ := by
        unfold edgeEnabledNat Payment.Pin3.enabled; rfl
      have hpat : evalF (patternEvalNat n (side (Payment.Pin3.edge ⟨n, hlt⟩)) z1) =
          (Payment.Pin3.pattern (fun c _ => fixtureClaim.messages.answers 0 (IOP.baseCol c))
            ⟨n, hlt⟩ (side (Payment.Pin3.edge ⟨n, hlt⟩))).eval (evalF z1) := by
        unfold patternEvalNat Payment.Pin3.pattern
        rw [evalF_evalPolyFNat_cons, evalF_fOfM, eval_add, eval_C, eval_mul, eval_X, eval_finsetSum]
        set ep := side (Payment.Pin3.edge ⟨n, hlt⟩)
        set coeffs := (List.range ep.width).map (fun k =>
          fAdd (s0List.getD ((ep.start + k) % 27) fZero)
            (fOfM (if n = 135 ∧ ep.r = 492 then recSaltOffNat.getD (k % 10) 0
              else if n = 136 ∧ ep.r = 508 then recSaltOffNat.getD ((4 + k) % 10) 0 else 0)))
        change _ + evalF (evalPolyFNat coeffs z1) * evalF z1 = _
        rw [evalF_evalPolyFNat]
        have hlen : coeffs.length = ep.width := by simp [coeffs]
        rw [fin_sum_cast hlen (fun k => evalF (coeffs.getD k fZero) * (evalF z1) ^ k),
          Fin.sum_univ_eq_sum_range (fun k => evalF (coeffs.getD k fZero) * (evalF z1) ^ k),
          Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkw := Finset.mem_range.mp hk
        have hget : coeffs.getD k fZero =
            fAdd (s0List.getD ((ep.start + k) % 27) fZero)
              (fOfM (if n = 135 ∧ ep.r = 492 then recSaltOffNat.getD (k % 10) 0
                else if n = 136 ∧ ep.r = 508 then recSaltOffNat.getD ((4 + k) % 10) 0 else 0)) := by
          dsimp only [coeffs]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkw,
            Option.map_some, Option.getD_some]
        rw [hget]
        simp only [eval_mul, eval_C, eval_pow, eval_X, evalF_fAdd, evalF_fOfM]
        have hcell : evalF (s0List.getD ((ep.start + k) % 27) fZero) =
            Payment.cell (fun c _ => fixtureClaim.messages.answers 0 (IOP.baseCol c))
              ep.r (ep.start + k) :=
          s012_eq 0 _
        have hoff : evalF (fOfM (if n = 135 ∧ ep.r = 492 then recSaltOffNat.getD (k % 10) 0
            else if n = 136 ∧ ep.r = 508 then recSaltOffNat.getD ((4 + k) % 10) 0 else 0)) =
            Payment.Pin3.offset ⟨n, hlt⟩ ep k := by
          unfold Payment.Pin3.offset
          have hrec (t : Fin 10) : (recSaltOffNat.getD t.val 0 : M) = V2Model.recipientSaltOffset24 t := by
            fin_cases t <;> rfl
          split_ifs
          · rw [evalF_fOfM, hrec ⟨k % 10, Nat.mod_lt _ (by decide)⟩]
          · rw [evalF_fOfM, hrec ⟨(4 + k) % 10, Nat.mod_lt _ (by decide)⟩]
          · rw [evalF_fOfM, Nat.cast_zero, map_zero]
        rw [hcell, ← evalF_fOfM, hoff]; ring
      rw [hedge]
      constructor
      · rw [Finset.sum_range_succ, dif_pos hlt]
        by_cases hs : (side (Payment.Pin3.edge ⟨n, hlt⟩)).slot = slotJ
        · simp only [hs, ↓reduceIte, evalF_fAdd, evalF_fMul, evalF_selAt_masked, hpat, ih1]; ring
        · simp only [hs, ↓reduceIte, ih1, add_zero]
      · rw [Finset.sum_range_succ, dif_pos hlt]
        by_cases hs : (side (Payment.Pin3.edge ⟨n, hlt⟩)).slot = slotJ
        · simp only [hs, ↓reduceIte, hen]
          by_cases he : Payment.Pin3.enabled fixturePay.toStatement ⟨n, hlt⟩ = true
          · rw [ite_eq_left he, ite_eq_left he, evalF_fAdd, evalF_selAt_masked, ih2]; ring
          · rw [ite_eq_right he, ite_eq_right he, ih2, add_zero]
        · simp only [hs, ↓reduceIte, ih2, add_zero]
  obtain ⟨h1, h2⟩ := hfold 139 le_rfl (fZero, fZero)
  rw [evalF_fZero, zero_add] at h1 h2
  have hsum1 : (∑ i ∈ Finset.range 139, if hi : i < 139 then
      let idx : Fin 139 := ⟨i, hi⟩
      if (side (Payment.Pin3.edge idx)).slot = slotJ then
        Payment.selector (fixtureAttempt.w .masked) (side (Payment.Pin3.edge idx)).r *
          (Payment.Pin3.pattern (fun c _ => fixtureClaim.messages.answers 0 (IOP.baseCol c))
            idx (side (Payment.Pin3.edge idx))).eval (evalF z1)
      else 0 else 0) =
      ∑ i ∈ Finset.univ.filter (fun idx : Fin 139 => (side (Payment.Pin3.edge idx)).slot = slotJ),
        Payment.selector (fixtureAttempt.w .masked) (side (Payment.Pin3.edge i)).r *
          (Payment.Pin3.pattern (fun c _ => fixtureClaim.messages.answers 0 (IOP.baseCol c))
            i (side (Payment.Pin3.edge i))).eval (evalF z1) := by
    rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have hsum2 : (∑ i ∈ Finset.range 139, if hi : i < 139 then
      let idx : Fin 139 := ⟨i, hi⟩
      if (side (Payment.Pin3.edge idx)).slot = slotJ then
        if Payment.Pin3.enabled fixturePay.toStatement idx then
          Payment.selector (fixtureAttempt.w .masked) (side (Payment.Pin3.edge idx)).r
        else 0
      else 0 else 0) =
      ∑ i ∈ Finset.univ.filter (fun idx : Fin 139 => (side (Payment.Pin3.edge idx)).slot = slotJ),
        if Payment.Pin3.enabled fixturePay.toStatement i then
          Payment.selector (fixtureAttempt.w .masked) (side (Payment.Pin3.edge i)).r
        else 0 := by
    rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  exact ⟨by rw [evalF_fSub, h1, hsum1]; rfl, by rw [h2, hsum2]⟩

private theorem evalF_helperAtNat (actAt z1 z2 h : FNat)
    (hact : evalF actAt = Payment.Pin3.activeAt (fixtureAttempt.w .masked)) :
    evalF (helperAtNat actAt z1 z2 h) =
      Payment.Pin3.helperAt fixturePay.toStatement (fixtureAttempt.w .masked)
        (fun i => fixtureClaim.messages.answers (Fin.castLE (by decide) i)) (evalF z1, evalF z2) (evalF h) := by
  unfold helperAtNat Payment.Pin3.helperAt
  have hu := evalF_atSlotNat Payment.Edge.src 0 z1 z2
  have hv := evalF_atSlotNat Payment.Edge.src 1 z1 z2
  have hw := evalF_atSlotNat Payment.Edge.dst 0 z1 z2
  have hy := evalF_atSlotNat Payment.Edge.dst 1 z1 z2
  simp only [evalF_fMul, evalF_fAdd, evalF_fSub, hact, hu.1, hu.2, hv.1, hv.2, hw.1, hw.2, hy.1, hy.2]

private theorem evalF_terminalAtNat :
    evalF terminalAtNat =
      terminal v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx
        fixtureAttempt.w fixtureClaim.messages.answers := by
  unfold terminalAtNat terminal Payment.Pin3.completeAir Payment.Pin3.terminalAt
  dsimp only
  have heq : evalF ((List.range 10).foldl (fun acc i =>
      let yi := wEqNat i; let xi := wMaskedNat i
      fMul acc (fAdd (fMul (fSub fOne yi) (fSub fOne xi)) (fMul yi xi))) fOne) =
      ∏ i : Fin 10, ((1 - (fixtureAttempt.w .equality : Fin 10 → F) i) *
        (1 - (fixtureAttempt.w .masked : Fin 10 → F) i) +
        (fixtureAttempt.w .equality : Fin 10 → F) i * (fixtureAttempt.w .masked : Fin 10 → F) i) := by
    rw [foldl_fMul_evalF, evalF_fOne, one_mul, prod_range_map_evalF]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [evalF_fAdd, evalF_fMul, evalF_fSub, evalF_fOne, w_eq_eq i, w_masked_eq i]
  set locSel := selVecMsb (wMaskedList.drop 6)
  set blk := (List.range 57).foldl (fun acc r => fAdd acc ((selVecMsb (wMaskedList.take 6)).getD r fZero)) fZero
  set actAt := pin3ActiveRows.foldl (fun acc r => fAdd acc (selAtFNat wMaskedList r)) fZero
  set poseidon7 := poseidonQuadNat locSel blk
  set h0 := helperAtNat actAt wCopy00 wCopy01 (answerNat 0 27)
  set h1 := helperAtNat actAt wCopy10 wCopy11 (answerNat 0 28)
  have hcomp : evalF (evalPolyFNat (poseidon7 ++ pay24Val ++ [h0, h1]) wThetaNat) =
      Polynomial.eval (R := F) (fixtureAttempt.w .theta)
        (ofFn 33 (Payment.Pin3.atPoint fixturePay.toStatement (fixtureAttempt.w .copy) (fixtureAttempt.w .masked)
          (fun i => fixtureClaim.messages.answers (Fin.castLE (by decide) i)))) := by
    have hlp : poseidon7.length = 7 := poseidonQuadNat_length _ _
    have hlp24 : pay24Val.length = 24 := rfl
    have hlen : (poseidon7 ++ pay24Val ++ [h0, h1]).length = 33 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hlp, hlp24]
    set th : F := fixtureAttempt.w .theta
    set cpy : Challenges F := fixtureAttempt.w .copy
    set msk : Fin 10 → F := fixtureAttempt.w .masked
    change _ = Polynomial.eval th
      (ofFn 33 (Payment.Pin3.atPoint fixturePay.toStatement cpy msk
        (fun i => fixtureClaim.messages.answers (Fin.castLE (by decide) i))))
    rw [evalF_evalPolyFNat, ofFn_eq_sum_monomial, eval_finsetSum,
      fin_sum_cast hlen (fun i => evalF ((poseidon7 ++ pay24Val ++ [h0, h1]).getD i fZero) * (evalF wThetaNat) ^ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_monomial, show evalF wThetaNat = th from w_theta_eq.symm]
    refine congrArg (· * th ^ j.val) ?_
    dsimp only [cpy, msk]
    unfold Payment.Pin3.atPoint
    by_cases h7 : j.val < 7
    · rw [ite_eq_left h7, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_left (by omega)]
      exact evalF_poseidonQuadNat j.val h7
    · rw [ite_eq_right h7]
      by_cases h31 : j.val < 31
      · rw [ite_eq_left h31, List.getD_eq_getElem?_getD, List.append_assoc,
          List.getElem?_append_right (by omega), hlp,
          List.getElem?_append_left (by omega)]
        exact evalF_pay24Val (j.val - 7) (by omega)
      · rw [ite_eq_right h31]
        by_cases h31e : j.val = 31
        · rw [ite_eq_left h31e, List.getD_eq_getElem?_getD, List.append_assoc,
            List.getElem?_append_right (by omega), hlp, List.getElem?_append_right (by omega), hlp24]
          simp only [h31e, show 31 - 7 - 24 = 0 by decide, List.getElem?_cons_zero, Option.getD_some]
          rw [w_copy_eq, evalF_helperAtNat actAt wCopy00 wCopy01 (answerNat 0 27) evalF_actAt]
          exact congrArg (Payment.Pin3.helperAt fixturePay.toStatement msk
            (fun i => fixtureClaim.messages.answers (Fin.castLE (by decide) i)) (evalF wCopy00, evalF wCopy01))
            (fixture_answers_eq 0 27).symm
        · have h32 : j.val = 32 := by omega
          rw [ite_eq_right h31e, List.getD_eq_getElem?_getD, List.append_assoc,
            List.getElem?_append_right (by omega), hlp, List.getElem?_append_right (by omega), hlp24]
          simp only [h32, show 32 - 7 - 24 = 1 by decide, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some]
          rw [w_copy_eq, evalF_helperAtNat actAt wCopy10 wCopy11 (answerNat 0 28) evalF_actAt]
          exact congrArg (Payment.Pin3.helperAt fixturePay.toStatement msk
            (fun i => fixtureClaim.messages.answers (Fin.castLE (by decide) i)) (evalF wCopy10, evalF wCopy11))
            (fixture_answers_eq 0 28).symm
  have hact : evalF actAt = Payment.Pin3.activeAt (fixtureAttempt.w .masked) := evalF_actAt
  have ha329 : evalF (answerNat 3 29) = fixtureClaim.messages.answers (Fin.castLE (by decide) (3 : Fin 4)) 29 := (fixture_answers_eq 3 29).symm
  have ha027 : evalF (answerNat 0 27) = fixtureClaim.messages.answers (Fin.castLE (by decide) (0 : Fin 4)) 27 := (fixture_answers_eq 0 27).symm
  have ha028 : evalF (answerNat 0 28) = fixtureClaim.messages.answers (Fin.castLE (by decide) (0 : Fin 4)) 28 := (fixture_answers_eq 0 28).symm
  simp only [evalF_fAdd, evalF_fMul, evalF_fSub, evalF_fOne, heq, hcomp, hact,
    w_mu_eq, w_eta_eq, ha329, ha027, ha028]
  change _ = _
  ring

theorem fixture_semantic :
    Chain (fun i => (fixtureScaled.semantic i).val) (fixtureAttempt.w .masked)
      fixtureScaled.total
      (terminal v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx
        fixtureAttempt.w fixtureScaled.answers) := by
  have hchain := IOP.Sequential.boundaries
    (fun j : Fin 10 => sem (Sequential.bodies tM (script txRecorded) .masked j.val))
    (fixtureAttempt.w .masked) fixtureClaim.messages.total
  have hfin : IOP.Sequential.running
      (fun j : Fin 10 => sem (Sequential.bodies tM (script txRecorded) .masked j.val))
      (fixtureAttempt.w .masked) fixtureClaim.messages.total 10 =
      terminal v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx
        fixtureAttempt.w fixtureClaim.messages.answers := by
    rw [semRunning_eq 10 le_rfl, semantic_sumcheck_ok, evalF_terminalAtNat]
  rw [hfin] at hchain
  exact hchain

/-! ### 3. Final sumcheck (`fixture_final`) -/

private theorem evalG_restoreQuadEvalNat (w : ℕ → ℕ) (b r : GNat) :
    (IOP.Sequential.restore (quad (encoded 80 w)) (evalG b)).val.eval (evalG r) =
      evalG (restoreQuadEvalNat (readGNat w 0) (readGNat w 1) b r) := by
  have hr0 : readG (encoded 80 w) 0 = evalG (readGNat w 0) := readG_encoded 80 w 0 (by decide)
  have hr1 : readG (encoded 80 w) 1 = evalG (readGNat w 1) := readG_encoded 80 w 1 (by decide)
  have hskip (x : G) : (quad (encoded 80 w)).val.eval x =
      evalG (readGNat w 0) + evalG (readGNat w 1) * x ^ 2 := by
    unfold quad IOP.Sequential.skip; dsimp only
    rw [ofFn_eq_sum_monomial, eval_finsetSum, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ¬ (0 : ℕ) = 1 by decide,
      show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte, eval_monomial, pow_zero, mul_one,
      zero_mul, add_zero, hr0, hr1]
  unfold IOP.Sequential.restore restoreQuadEvalNat boundary
  rw [evalG_evalPolyGNat_cons, evalG_evalPolyGNat_cons, evalG_evalPolyGNat_cons]
  have hnil : evalG (evalPolyGNat [] r) = 0 := evalG_gZero
  simp only [eval_add, eval_mul, eval_C, eval_X, hskip, zero_pow (by decide : 2 ≠ 0), mul_zero,
    add_zero, one_pow, mul_one, hnil, evalG_gSub, evalG_gAdd]
  ring

private theorem finalRunning_eq (k : ℕ) (hk : k ≤ 6) :
    IOP.Sequential.running
      (fun j : Fin 6 => quad (Sequential.bodies tM (script txRecorded) .finalRounds j.val))
      (lastPoint v2Geometry mEx fixtureAttempt.w)
      (startLast v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩) k =
      evalG (finalRunningNat k) := by
  induction k with
  | zero =>
    unfold IOP.Sequential.running startLast finalRunningNat; dsimp only
    rw [fixture_bodies_finalBatch, readG_claims_0_val, readG_claims_1_val,
      Rev.v2Geometry_e_eq, w_finalBatch_eq, evalG_gAdd, evalG_gMul, evalG_gOfF]
  | succ k ih =>
    have hlt : k < 6 := by omega
    rw [IOP.Sequential.running.eq_def]; dsimp only
    rw [dif_pos hlt, ih (by omega), fixture_bodies_finalRounds ⟨k, hlt⟩]
    have hpt : lastPoint v2Geometry mEx fixtureAttempt.w ⟨k, hlt⟩ = evalG (gOfF (wFinalRoundNat k)) := by
      unfold lastPoint; rw [Rev.v2Geometry_e_eq, w_finalRounds_eq ⟨k, hlt⟩, evalG_gOfF]
    rw [hpt]
    exact evalG_restoreQuadEvalNat _ _ _

private theorem evalG_cubeEvalStep (n : ℕ) (r : GNat) (vec : List GNat) (hvec : vec.length = 2 ^ (n + 1)) :
    (cubeEvalStep r vec).length = 2 ^ n ∧
    ∀ j : Fin (2 ^ n),
      evalG ((cubeEvalStep r vec).getD j.val gZero) =
        Cube.lower (fun k : Fin (2 ^ (n + 1)) => evalG (vec.getD k.val gZero)) (evalG r) j := by
  have hgen : ∀ (m : ℕ) (l : List GNat), l.length = 2 * m →
      (cubeEvalStep r l).length = m ∧
      ∀ j < m, evalG ((cubeEvalStep r l).getD j gZero) =
        evalG (l.getD (2 * j) gZero) + (evalG (l.getD (2 * j + 1) gZero) - evalG (l.getD (2 * j) gZero)) * evalG r := by
    intro m
    induction m with
    | zero =>
      intro l hl; cases l with | nil => exact ⟨rfl, fun _ hj => by omega⟩ | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hl
      · simp at hl
      · have hrest : rest.length = 2 * m := by simp at hl; omega
        obtain ⟨hlen, hget⟩ := ih rest hrest
        refine ⟨by simp [cubeEvalStep, hlen], fun j hj => ?_⟩
        cases j with
        | zero => simp [cubeEvalStep, evalG_gAdd, evalG_gMul, evalG_gSub]
        | succ j =>
          simp only [cubeEvalStep, List.getD_cons_succ]
          rw [hget j (by omega)]
          simp [show 2 * (j + 1) = 2 * j + 2 by omega]
  obtain ⟨hlen, hget⟩ := hgen (2 ^ n) vec (by rw [hvec, pow_succ, mul_comm])
  refine ⟨hlen, fun j => ?_⟩
  rw [hget j.val j.isLt]
  unfold Cube.lower Cube.sectionAt
  simp only [eval_add, eval_mul, eval_C, eval_X]
  have hf0 : (finProdFinEquiv (m := 2 ^ n) (n := 2) (j, (0 : Fin 2))).val = 2 * j.val := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_zero]; omega
  have hf1 : (finProdFinEquiv (m := 2 ^ n) (n := 2) (j, (1 : Fin 2))).val = 2 * j.val + 1 := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_one]; omega
  rw [hf0, hf1]

private theorem evalG_cubeEval6Nat (vec : List GNat) (hvec : vec.length = 64)
    (rs : List GNat) (hrs : rs.length = 6) :
    evalG (cubeEval6Nat vec rs) =
      Cube.evaluate 6 (fun k : Tail => evalG (vec.getD k.val gZero))
        (fun i : Fin 6 => evalG (rs.getD i.val gZero)) := by
  have hgen : ∀ (n : ℕ) (v : List GNat) (r : List GNat), v.length = 2 ^ n → r.length = n →
      evalG ((r.foldl (fun acc x => cubeEvalStep x acc) v).getD 0 gZero) =
        Cube.evaluate n (fun k : Fin (2 ^ n) => evalG (v.getD k.val gZero))
          (fun i : Fin n => evalG (r.getD i.val gZero)) := by
    intro n
    induction n with
    | zero =>
      intro v r _ hr
      cases r with | nil => rfl | cons _ _ => simp at hr
    | succ n ih =>
      intro v r hv hr
      cases r with
      | nil => simp at hr
      | cons r0 rs' =>
        simp only [List.foldl_cons]
        obtain ⟨hstep_len, hstep_get⟩ := evalG_cubeEvalStep n r0 v hv
        rw [ih (cubeEvalStep r0 v) rs' hstep_len (by simp at hr; omega)]
        rw [Cube.evaluate]
        congr 1
        funext j; exact hstep_get j
  exact hgen 6 vec rs hvec hrs

private theorem evalG_finalEvalTNat :
    evalG finalEvalTNat =
      Cube.evaluate 6 fixtureScaled.final (lastPoint v2Geometry mEx fixtureAttempt.w) := by
  unfold finalEvalTNat
  rw [evalG_cubeEval6Nat _ (by simp) _ (by simp [wFinalRoundList])]
  congr 1
  · funext t
    have hget : (((List.range 64).map (fun k => readGNat (wordAt withdrawalFinalTableNat) k)).getD t.val gZero) =
        readGNat (wordAt withdrawalFinalTableNat) t.val := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget]; exact (fixture_final_eq t).symm
  · funext j
    have hget : ((wFinalRoundList.map gOfF).getD j.val gZero) = gOfF (wFinalRoundNat j.val) := by
      have hj : j.val < wFinalRoundList.length := j.isLt
      simp [wFinalRoundNat, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    rw [hget, evalG_gOfF, ← w_finalRounds_eq j]
    unfold lastPoint; rw [Rev.v2Geometry_e_eq]

private theorem evalG_dual4Nat (a x0 x1 x2 x3 : GNat) :
    evalG (dual4Nat a x0 x1 x2 x3) =
      (evalG x0 + evalG a * evalG x3 + (evalG a) ^ 2 * evalG x2 + (evalG a) ^ 3 * evalG x1) / 4 := by
  unfold dual4Nat
  simp only [evalG_gSmulM_inv4, evalG_gAdd, evalG_gMul]
  ring

private theorem evalF_lineAt9Nat (a : FNat) (k : ℕ) :
    evalF (lineAt9Nat a k) = V2.ZK.Concrete.line (evalF a) k 9 := by
  unfold lineAt9Nat V2.ZK.Concrete.line
  have hfold : ∀ (n : ℕ) (cur acc : FNat),
      evalF (((List.range n).foldl (fun (st : FNat × FNat) b =>
        let acc' := if k.testBit b then fMul st.2 st.1 else st.2
        (fSub (fSmulM 2 (fMul st.1 st.1)) fOne, acc')) (cur, acc)).2) =
      evalF acc * ∏ b ∈ Finset.range n,
        if k.testBit b then (fun y : F => 2 * y ^ 2 - 1)^[b] (evalF cur) else 1 := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro cur acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.prod_range_succ]
      have hcur : ∀ m (c : FNat),
          evalF (((List.range m).foldl (fun (st : FNat × FNat) b =>
            let acc' := if k.testBit b then fMul st.2 st.1 else st.2
            (fSub (fSmulM 2 (fMul st.1 st.1)) fOne, acc')) (c, acc)).1) =
          (fun y : F => 2 * y ^ 2 - 1)^[m] (evalF c) := by
        intro m
        induction m with
        | zero => intro c; rfl
        | succ m ihm =>
          intro c
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            evalF_fSub, evalF_fSmulM_cast, evalF_fMul, evalF_fOne, ihm c, Function.iterate_succ_apply']
          simp [sq]
      by_cases hb : k.testBit n = true
      · simp only [hb, ↓reduceIte, evalF_fMul, ih cur acc, hcur n cur]; ring
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, ih cur acc, mul_one]
  simpa [evalF_fOne] using hfold 9 a fOne

private theorem evalF_oodAB (k : Fin 3) :
    let t := evalF (wOodNat k.val)
    evalF (oodAList.getD k.val fZero) = (1 - t ^ 2) / (1 + t ^ 2) ∧
    evalF (oodBList.getD k.val fZero) = (2 * t) / (1 + t ^ 2) := by
  have hab := of_decide_eq_true (List.all_eq_true.mp ood_ab_ok k.val (List.mem_range.mpr k.isLt))
  have hinv_dec := of_decide_eq_true (List.all_eq_true.mp ood_inv_ok k.val (List.mem_range.mpr k.isLt))
  have hinv_mul : (1 + (evalF (wOodNat k.val)) ^ 2) * evalF (oodInvNat k.val) = 1 := by
    have h := congrArg evalF hinv_dec
    simp only [evalF_fMul, evalF_fAdd, evalF_fOne] at h
    simpa [sq] using h
  have hinv_eq : evalF (oodInvNat k.val) = (1 + (evalF (wOodNat k.val)) ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right hinv_mul
  rw [hab.1, hab.2]; unfold oodANat oodBNat
  constructor <;>
    simp only [evalF_fMul, evalF_fSub, evalF_fSmulM_cast, evalF_fOne, hinv_eq, div_eq_mul_inv, sq, Nat.cast_ofNat]

private theorem evalF_maskWeightAtNat (j : Fin 1024) :
    evalF (maskWeightAtNat j.val) =
      ∑ i : Fin 10, ∑ h : Fin 28,
        if j.val = V2.ZK.Concrete.maskIndex i.val h.val then
          ((fixtureAttempt.w .masked : Fin 10 → F) i) ^ h.val
        else 0 := by
  have hmeq : maskWeightAtNat j.val = match maskInvNat j.val with
      | some (i, h) => fPow (wMaskedNat i) h
      | none => fZero := by
    unfold maskWeightAtNat maskInvNat
    by_cases h1 : 64 ≤ j.val ∧ j.val < 320
    · simp only [h1]; split_ifs <;> rfl
    · by_cases h2 : 960 ≤ j.val ∧ j.val < 1024
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> rfl
      · simp only [h1, h2, ↓reduceIte]
  rw [hmeq]
  have hbwd := List.all_eq_true.mp maskInv_spec_bwd j.val (List.mem_range.mpr j.isLt)
  cases hinv : maskInvNat j.val with
  | none =>
    rw [evalF_fZero]; symm
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro h _
    have hne : j.val ≠ V2.ZK.Concrete.maskIndex i.val h.val := by
      intro heq
      have hfwd := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp maskInv_spec_fwd i.val (List.mem_range.mpr i.isLt))
        h.val (List.mem_range.mpr h.isLt))
      rw [← heq, hinv] at hfwd; contradiction
    rw [ite_eq_right hne]
  | some p =>
    rcases p with ⟨i₀, h₀⟩
    rw [hinv] at hbwd
    obtain ⟨hi₀, hh₀, hidx⟩ := of_decide_eq_true hbwd
    rw [evalF_fPow, ← w_masked_eq ⟨i₀, hi₀⟩]
    symm
    rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
    · rw [Finset.sum_eq_single ⟨h₀, hh₀⟩]
      · simp [hidx]
      · intro h _ hne
        have hne' : j.val ≠ V2.ZK.Concrete.maskIndex i₀ h.val := by
          intro heq
          have hfwd := of_decide_eq_true (List.all_eq_true.mp
            (List.all_eq_true.mp maskInv_spec_fwd i₀ (List.mem_range.mpr hi₀))
            h.val (List.mem_range.mpr h.isLt))
          rw [← heq, hinv] at hfwd
          exact hne (Fin.ext (by injection hfwd with h'; exact (Prod.mk.inj h').2.symm))
        rw [ite_eq_right hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hne
      apply Finset.sum_eq_zero; intro h _
      have hne' : j.val ≠ V2.ZK.Concrete.maskIndex i.val h.val := by
        intro heq
        have hfwd := of_decide_eq_true (List.all_eq_true.mp
          (List.all_eq_true.mp maskInv_spec_fwd i.val (List.mem_range.mpr i.isLt))
          h.val (List.mem_range.mpr h.isLt))
        rw [← heq, hinv] at hfwd
        exact hne (Fin.ext (by injection hfwd with h'; exact (Prod.mk.inj h').1.symm))
      rw [ite_eq_right hne']
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem evalF_shiftedNat (r : ℕ) (i : Fin 10) :
    evalF ((shiftedNat r).getD i.val fZero) =
      V2.ZK.Concrete.shifted ⟨fixtureAttempt.w .masked, 0, 0, 0, 0, 0, 0⟩ r i := by
  unfold shiftedNat V2.ZK.Concrete.shifted
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some]
  by_cases h0 : r = 0
  · rw [ite_eq_left h0, ite_eq_left h0, w_masked_eq i]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : r = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hcarry : evalF ((wMaskedList.drop (i.val + 1)).foldl fMul fOne) =
          ∏ j : Fin 10, if i < j then (fixtureAttempt.w .masked : Fin 10 → F) j else 1 := by
        rw [foldl_fMul_evalF, evalF_fOne, one_mul]
        have hdrop : wMaskedList.drop (i.val + 1) =
            ((List.range 10).filter (fun j => decide (i.val < j))).map wMaskedNat := by
          fin_cases i <;> decide
        rw [hdrop, List.map_map]
        have hprod_filt : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → F),
            ((l.filter p).map f).prod = (l.map (fun j => if p j then f j else 1)).prod := by
          intro l p f
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.filter_cons, List.map_cons, List.prod_cons]
            cases p x <;> simp [ih]
        change (((List.range 10).filter (fun j => decide (i.val < j))).map (fun j => evalF (wMaskedNat j))).prod = _
        rw [hprod_filt, ← list_ofFn_eq_map_range, List.prod_ofFn]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · have hij' : i.val < j.val := hij
          simp [hij, hij', w_masked_eq j]
        · have hij' : ¬ i.val < j.val := hij
          simp [hij, hij']
      rw [evalF_fSub, evalF_fAdd, evalF_fSmulM_cast, evalF_fMul, hcarry, w_masked_eq i]
      simp; ring
    · rw [ite_eq_right h1, ite_eq_right h1]
      split_ifs <;> simp [evalF_fSub, evalF_fOne, w_masked_eq i]

private theorem evalG_rowWeightAtNat (row : IOP.Row) :
    evalG (rowWeightAtNat (Payment.number row).val) =
      weights v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx fixtureAttempt.w row := by
  set j := Payment.number row
  unfold rowWeightAtNat weights combined Payment.Pin3.completeAir Payment.pointWeights
  dsimp only
  rw [evalG_gOfF, evalF_evalPolyFNat, ofFn_eq_sum_monomial, eval_finsetSum, map_sum, w_kappa_eq]
  set rowWList : List FNat := [if pin3InactiveNat j.val then fOne else fZero,
      selAtFNat sh0List (V2.ZK.Concrete.row j.val),
      selAtFNat sh1List (V2.ZK.Concrete.row j.val),
      selAtFNat sh2List (V2.ZK.Concrete.row j.val),
      maskWeightAtNat j.val,
      if j.val % 2 = 0 then lineAt9Nat (oodAList.getD 0 fZero) (j.val / 2)
        else fMul (lineAt9Nat (oodAList.getD 0 fZero) (j.val / 2)) (oodBList.getD 0 fZero),
      if j.val % 2 = 0 then lineAt9Nat (oodAList.getD 1 fZero) (j.val / 2)
        else fMul (lineAt9Nat (oodAList.getD 1 fZero) (j.val / 2)) (oodBList.getD 1 fZero),
      if j.val % 2 = 0 then lineAt9Nat (oodAList.getD 2 fZero) (j.val / 2)
        else fMul (lineAt9Nat (oodAList.getD 2 fZero) (j.val / 2)) (oodBList.getD 2 fZero)]
  have hlen : rowWList.length = 8 := rfl
  rw [fin_sum_cast hlen (fun i => (algebraMap F G) (evalF (rowWList.getD i fZero) * (evalF wKappaNat) ^ i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_monomial, map_mul, map_pow]
  congr 1
  have hsh0 : evalF (selAtFNat sh0List (V2.ZK.Concrete.row j.val)) =
      V2.ZK.Concrete.weights ⟨fixtureAttempt.w .masked, 0, 0, 0, 0, 0, 0⟩ 0 j.val := by
    rw [shifted_lists_ok.1, evalF_selAtFNat]; unfold Payment.selector V2.ZK.Concrete.weights
    simp only [show (0 : ℕ) < 3 by decide, ↓reduceIte]
    refine Finset.prod_congr rfl fun i _ => by rw [evalF_shiftedNat 0 i]
  have hsh1 : evalF (selAtFNat sh1List (V2.ZK.Concrete.row j.val)) =
      V2.ZK.Concrete.weights ⟨fixtureAttempt.w .masked, 0, 0, 0, 0, 0, 0⟩ 1 j.val := by
    rw [shifted_lists_ok.2.1, evalF_selAtFNat]; unfold Payment.selector V2.ZK.Concrete.weights
    simp only [show (1 : ℕ) < 3 by decide, ↓reduceIte]
    refine Finset.prod_congr rfl fun i _ => by rw [evalF_shiftedNat 1 i]
  have hsh2 : evalF (selAtFNat sh2List (V2.ZK.Concrete.row j.val)) =
      V2.ZK.Concrete.weights ⟨fixtureAttempt.w .masked, 0, 0, 0, 0, 0, 0⟩ 2 j.val := by
    rw [shifted_lists_ok.2.2, evalF_selAtFNat]; unfold Payment.selector V2.ZK.Concrete.weights
    simp only [show (2 : ℕ) < 3 by decide, ↓reduceIte]
    refine Finset.prod_congr rfl fun i _ => by rw [evalF_shiftedNat 2 i]
  have hood (idx : Fin 3) :
      algebraMap F G (evalF (if j.val % 2 = 0 then lineAt9Nat (oodAList.getD idx.val fZero) (j.val / 2)
        else fMul (lineAt9Nat (oodAList.getD idx.val fZero) (j.val / 2)) (oodBList.getD idx.val fZero))) =
      Payment.oodWeight v2Geometry (evalF (wOodNat idx.val)) row := by
    rw [Rev.v2Geometry_circleBasisMatch]
    unfold circleOodWeight
    have hnum : (Payment.number row).val = j.val := rfl
    rw [hnum]
    obtain ⟨ha, hb⟩ := evalF_oodAB idx
    by_cases hev : j.val % 2 = 0
    · simp only [hev, ↓reduceIte, evalF_lineAt9Nat, ha, mul_one]; rfl
    · simp only [hev, ↓reduceIte, evalF_fMul, evalF_lineAt9Nat, ha, hb]; rfl
  fin_cases k
  · -- k = 0: inactive
    change algebraMap F G (evalF (if pin3InactiveNat j.val then fOne else fZero)) =
      if Payment.Pin3.inactive j.val = true then 1 else 0
    have hin : pin3InactiveNat j.val = Payment.Pin3.inactive j.val := rfl
    rw [hin]; split_ifs <;> simp [evalF_fOne, evalF_fZero]
  · -- k = 1: shift 0
    change algebraMap F G (evalF (selAtFNat sh0List (V2.ZK.Concrete.row j.val))) = _
    rw [hsh0]; rfl
  · -- k = 2: shift 1
    change algebraMap F G (evalF (selAtFNat sh1List (V2.ZK.Concrete.row j.val))) = _
    rw [hsh1]; rfl
  · -- k = 3: shift 2
    change algebraMap F G (evalF (selAtFNat sh2List (V2.ZK.Concrete.row j.val))) = _
    rw [hsh2]; rfl
  · -- k = 4: mask
    change algebraMap F G (evalF (maskWeightAtNat j.val)) = _
    rw [evalF_maskWeightAtNat j]; rfl
  · -- k = 5: ood 0
    change algebraMap F G (evalF (if j.val % 2 = 0 then _ else _)) =
      Payment.oodWeight v2Geometry (points v2Geometry mEx fixtureAttempt.w).1 row
    rw [w_ood_eq]; exact hood 0
  · -- k = 6: ood 1
    change algebraMap F G (evalF (if j.val % 2 = 0 then _ else _)) =
      Payment.oodWeight v2Geometry (points v2Geometry mEx fixtureAttempt.w).2.1 row
    rw [w_ood_eq]; exact hood 1
  · -- k = 7: ood 2
    change algebraMap F G (evalF (if j.val % 2 = 0 then _ else _)) =
      Payment.oodWeight v2Geometry (points v2Geometry mEx fixtureAttempt.w).2.2 row
    rw [w_ood_eq]; exact hood 2

private theorem evalG_foldedWeights64Val (t : Tail) :
    evalG (foldedWeights64Val.getD t.val gZero) =
      IOP.folded v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx fixtureAttempt.w t := by
  have hd2 : dual2AtNat t.val = foldedWeights64Val.getD t.val gZero := by
    have hchunk : ∀ c < 8, ∀ k < 8, dual2AtNat (8 * c + k) = foldedWeights64Val.getD (8 * c + k) gZero := by
      intro c hc k hk
      have hc8 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
      rcases hc8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact of_decide_eq_true (List.all_eq_true.mp foldedWeights_c0 k (List.mem_range.mpr hk))
      · exact of_decide_eq_true (List.all_eq_true.mp foldedWeights_c1 k (List.mem_range.mpr hk))
      · exact of_decide_eq_true (List.all_eq_true.mp foldedWeights_c2 k (List.mem_range.mpr hk))
      · exact of_decide_eq_true (List.all_eq_true.mp foldedWeights_c3 k (List.mem_range.mpr hk))
      · exact of_decide_eq_true (List.all_eq_true.mp foldedWeights_c4 k (List.mem_range.mpr hk))
      · exact of_decide_eq_true (List.all_eq_true.mp foldedWeights_c5 k (List.mem_range.mpr hk))
      · exact of_decide_eq_true (List.all_eq_true.mp foldedWeights_c6 k (List.mem_range.mpr hk))
      · exact of_decide_eq_true (List.all_eq_true.mp foldedWeights_c7 k (List.mem_range.mpr hk))
    have := hchunk (t.val / 8) (by omega) (t.val % 8) (by omega)
    rwa [show 8 * (t.val / 8) + t.val % 8 = t.val by omega] at this
  rw [← hd2]
  unfold dual2AtNat IOP.folded IOP.dual
  rw [evalG_dual4Nat, evalG_dual4Nat, evalG_dual4Nat, evalG_dual4Nat, evalG_dual4Nat,
    w_fold0_eq, w_fold1_eq]
  have hrow (u v : Lane) : evalG (rowWeightAtNat (16 * t.val + 4 * u.val + v.val)) =
      weights v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx fixtureAttempt.w ((t, u), v) := by
    have hnum : (Payment.number ((t, u), v)).val = 16 * t.val + 4 * u.val + v.val := by
      unfold Payment.number
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega
    rw [← hnum]; exact evalG_rowWeightAtNat ((t, u), v)
  have h00 := hrow 0 0; have h01 := hrow 0 1; have h02 := hrow 0 2; have h03 := hrow 0 3
  have h10 := hrow 1 0; have h11 := hrow 1 1; have h12 := hrow 1 2; have h13 := hrow 1 3
  have h20 := hrow 2 0; have h21 := hrow 2 1; have h22 := hrow 2 2; have h23 := hrow 2 3
  have h30 := hrow 3 0; have h31 := hrow 3 1; have h32 := hrow 3 2; have h33 := hrow 3 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 from rfl,
    Nat.mul_zero, Nat.add_zero] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

private theorem cube_evaluate_add {K : Type} [Field K] : ∀ (n : ℕ) (u v : Cube.Vector K n) (r : Fin n → K),
    Cube.evaluate n (u + v) r = Cube.evaluate n u r + Cube.evaluate n v r
  | 0, u, v, _ => rfl
  | n + 1, u, v, r => by
    rw [Cube.evaluate, Cube.evaluate, Cube.evaluate, ← cube_evaluate_add n]
    congr 1; funext j; unfold Cube.lower Cube.sectionAt
    simp only [eval_add, eval_mul, eval_C, eval_X]
    change (u (finProdFinEquiv (j, 0)) + v (finProdFinEquiv (j, 0))) +
        ((u (finProdFinEquiv (j, 1)) + v (finProdFinEquiv (j, 1))) -
         (u (finProdFinEquiv (j, 0)) + v (finProdFinEquiv (j, 0)))) * r 0 =
      (u (finProdFinEquiv (j, 0)) + (u (finProdFinEquiv (j, 1)) - u (finProdFinEquiv (j, 0))) * r 0) +
      (v (finProdFinEquiv (j, 0)) + (v (finProdFinEquiv (j, 1)) - v (finProdFinEquiv (j, 0))) * r 0)
    ring

private theorem cube_evaluate_smul {K : Type} [Field K] : ∀ (n : ℕ) (c : K) (u : Cube.Vector K n) (r : Fin n → K),
    Cube.evaluate n (c • u) r = c * Cube.evaluate n u r
  | 0, c, u, _ => rfl
  | n + 1, c, u, r => by
    rw [Cube.evaluate, Cube.evaluate, ← cube_evaluate_smul n]
    congr 1; funext j; unfold Cube.lower Cube.sectionAt
    simp only [eval_add, eval_mul, eval_C, eval_X]
    change c * u (finProdFinEquiv (j, 0)) +
        (c * u (finProdFinEquiv (j, 1)) - c * u (finProdFinEquiv (j, 0))) * r 0 =
      c * (u (finProdFinEquiv (j, 0)) + (u (finProdFinEquiv (j, 1)) - u (finProdFinEquiv (j, 0))) * r 0)
    ring

private theorem cube_evaluate_zero {K : Type} [Field K] : ∀ (n : ℕ) (r : Fin n → K),
    Cube.evaluate n (0 : Cube.Vector K n) r = 0
  | 0, _ => rfl
  | n + 1, r => by
    rw [Cube.evaluate, ← cube_evaluate_zero n (Fin.tail r)]
    congr 1; funext j; unfold Cube.lower Cube.sectionAt
    simp only [eval_add, eval_mul, eval_C, eval_X]
    change (0 : K) + ((0 : K) - (0 : K)) * r 0 = 0
    ring

private theorem cube_evaluate_sum {K : Type} [Field K] {ι : Type} (s : Finset ι) (n : ℕ)
    (f : ι → Cube.Vector K n) (r : Fin n → K) :
    Cube.evaluate n (∑ i ∈ s, f i) r = ∑ i ∈ s, Cube.evaluate n (f i) r := by
  induction s using Finset.induction_on with
  | empty => simp [cube_evaluate_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cube_evaluate_add, ih]

private theorem cube_evaluate_bitProd {K : Type} [Field K] :
    ∀ (n : ℕ) (f : Fin n → K) (r : Fin n → K),
      Cube.evaluate n (fun t : Fin (2 ^ n) => ∏ b : Fin n, if t.val.testBit b.val then f b else 1) r =
        ∏ b : Fin n, ((1 - r b) + f b * r b)
  | 0, _, _ => by simp [Cube.evaluate]
  | n + 1, f, r => by
    rw [Cube.evaluate, Fin.prod_univ_succ]
    have htail := cube_evaluate_bitProd n (fun b => f b.succ) (Fin.tail r)
    simp only [Fin.tail] at htail
    rw [← htail, ← cube_evaluate_smul n]
    congr 1; funext j
    unfold Cube.lower Cube.sectionAt
    have hs (k : Fin (2 ^ n)) (a : K) (g : Cube.Vector K n) : (a • g) k = a * g k := rfl
    simp only [hs, eval_add, eval_mul, eval_C, eval_X]
    have hf0 : (finProdFinEquiv (m := 2 ^ n) (n := 2) (j, (0 : Fin 2))).val = 2 * j.val := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_zero]; omega
    have hf1 : (finProdFinEquiv (m := 2 ^ n) (n := 2) (j, (1 : Fin 2))).val = 2 * j.val + 1 := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_one]; omega
    rw [hf0, hf1, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hb0 : (2 * j.val).testBit 0 = false := by rw [Nat.testBit_zero]; simp
    have hb1 : (2 * j.val + 1).testBit 0 = true := by rw [Nat.testBit_zero]; simp
    have hs0 (b : Fin n) : (2 * j.val).testBit (b.val + 1) = j.val.testBit b.val := by
      rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hs1 (b : Fin n) : (2 * j.val + 1).testBit (b.val + 1) = j.val.testBit b.val := by
      rw [Nat.testBit_succ, show (2 * j.val + 1) / 2 = j.val by omega]
    simp only [Fin.val_zero, Fin.val_succ, hb0, hb1, Bool.false_eq_true, ↓reduceIte, one_mul, hs0, hs1]
    change _ + _ = ((1 - r 0) + f 0 * r 0) * ∏ b : Fin n, if j.val.testBit b.val then f b.succ else 1
    ring

private theorem evalG_queryFactorNat (z : ℕ) (rs : List GNat) :
    evalG (queryFactorNat z rs) =
      ∏ b : Fin rs.length,
        ((1 - evalG (rs.getD b.val gZero)) +
          toG ((fun y : M => 2 * y ^ 2 - 1)^[b.val] (z : M)) * evalG (rs.getD b.val gZero)) := by
  unfold queryFactorNat
  have hgen : ∀ (l : List GNat) (cur : ℕ),
      evalG (queryFactorGo l cur) =
        ∏ b : Fin l.length,
          ((1 - evalG (l.getD b.val gZero)) +
            toG ((fun y : M => 2 * y ^ 2 - 1)^[b.val] (cur : M)) * evalG (l.getD b.val gZero)) := by
    intro l
    induction l with
    | nil => intro _; simp [queryFactorGo, evalG_gOne]
    | cons r rest ih =>
      intro cur
      rw [queryFactorGo, evalG_gMul, evalG_gAdd, evalG_gSub, evalG_gOne, evalG_gSmulM, ih]
      rw [List.length_cons, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
        Function.iterate_zero, id_eq]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun b _ => ?_)
      have hnext : (((2 * cur * cur + pNat - 1) % pNat : ℕ) : M) = 2 * (cur : M) ^ 2 - 1 := by
        have h := cast_sub_pNat (2 * cur * cur) 1
        simp only [show 1 % pNat = 1 by unfold pNat; decide, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one] at h
        rw [h]; ring
      rw [hnext]
      exact congrArg (fun x => (1 - evalG (rest.getD b.val gZero)) + toG x * evalG (rest.getD b.val gZero))
        (Function.iterate_succ_apply (fun y : M => 2 * y ^ 2 - 1) b.val (cur : M)).symm
  exact hgen rs z

private theorem evalG_finalEvalQueryNat :
    evalG finalEvalQueryNat =
      Cube.evaluate 6
        (queryOrd v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx fixtureAttempt.w fixtureOrd)
        (lastPoint v2Geometry mEx fixtureAttempt.w) := by
  unfold finalEvalQueryNat queryOrd residualOrd
  have hrho : rho v2Geometry mEx fixtureAttempt.w = evalG (gOfF wResidualNat) := by
    unfold rho; rw [Rev.v2Geometry_e_eq, w_residual_eq, evalG_gOfF]
  have hvec : (fun t : Tail =>
      (ofFn 21 (fun k : Fin 21 =>
        (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry).queryWeight
          (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k).1 t)).eval (rho v2Geometry mEx fixtureAttempt.w)) =
      ∑ k : Fin 21, (rho v2Geometry mEx fixtureAttempt.w) ^ k.val •
        (fun t : Tail => Payment.basisWeight v2Geometry.last
          (v2Geometry.nodes.z (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k).1) t) := by
    funext t
    rw [ofFn_eq_sum_monomial, eval_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, eval_monomial, Payment.Pin3.completeAir]
    ring
  rw [hvec, cube_evaluate_sum, evalG_evalPolyGNat]
  have hlen : ((List.range 21).map (fun k => queryFactorNat (zNodeListNat.getD k 0) (wFinalRoundList.map gOfF))).length = 21 := by simp
  rw [fin_sum_cast hlen (fun i => evalG (((List.range 21).map (fun k => queryFactorNat (zNodeListNat.getD k 0) (wFinalRoundList.map gOfF))).getD i gZero) * (evalG (gOfF wResidualNat)) ^ i),
    hrho]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cube_evaluate_smul, mul_comm]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt,
    Option.map_some, Option.getD_some]
  rw [evalG_queryFactorNat]
  have hz_eq : (zNodeListNat.getD k.val 0 : M) =
      2 * (divisor ((indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k).1, 0) 4) ^ 2 - 1 := by
    have hzdec := of_decide_eq_true (List.all_eq_true.mp zNodeList_ok k.val (List.mem_range.mpr k.isLt))
    have hd4_eq : (divisorNat (realLocsList.getD k.val 0) 4 : M) =
        divisor ((indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k).1, 0) 4 := by
      have h1 := hint_inv_divisor_pair k 4 (by decide)
      have h2 := hint_inv_divisor k 4
      have h3 : divisor (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k) 4 =
          divisor ((indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k).1, 0) 4 :=
        divisor_fst _ 4 (by decide)
      have hall := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all_hints_ok k.val (List.mem_range.mpr k.isLt)) 4 (by decide))
      have hm : (hintWordNat k.val 4 : M) * (divisorNat (realLocsList.getD k.val 0) 4 : M) = 1 := by
        have hp : pNat = p := pNat_eq_p
        have hmul : (hintWordNat k.val 4 * divisorNat (realLocsList.getD k.val 0) 4) % p = 1 := hp ▸ hall.2
        have hcast := congrArg (fun n : ℕ => (n : M)) hmul
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at hcast; exact hcast
      have hne : (hintWordNat k.val 4 : M) ≠ 0 := by intro hz; rw [hz, zero_mul] at hm; exact zero_ne_one hm
      have hinv := fixture_nodesOrd.geometry k 4
      change hint (Pin3Wire.swapMagic proofBytes37) k 4 < p ∧
        (hint (Pin3Wire.swapMagic proofBytes37) k 4 : M) *
          divisor (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k) 4 = 1 at hinv
      rw [hint_swapMagic_eq k 4, h3] at hinv
      exact mul_left_cancel₀ hne (hm.trans hinv.2.symm)
    rw [hzdec]
    have hsub := cast_sub_pNat (2 * divisorNat (realLocsList.getD k.val 0) 4 * divisorNat (realLocsList.getD k.val 0) 4) 1
    simp only [show 1 % pNat = 1 by unfold pNat; decide, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hsub
    rw [hsub, hd4_eq]; ring
  have hiter (b : Fin 6) :
      ((fun y : M => 2 * y ^ 2 - 1)^[b.val] (zNodeListNat.getD k.val 0 : M)) =
        iterDouble (b.val + 1) (divisor ((indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k).1, 0) 4) := by
    rw [hz_eq]
    induction b.val with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hqb : (fun t : Tail => Payment.basisWeight v2Geometry.last
        (v2Geometry.nodes.z (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k).1) t) =
      (fun t : Tail => ∏ b : Fin 6, if t.val.testBit b.val then
        toG ((fun y : M => 2 * y ^ 2 - 1)^[b.val] (zNodeListNat.getD k.val 0 : M)) else 1) := by
    funext t
    rw [Rev.v2Geometry_queryBasisMatch]
    unfold bitProdTable
    refine Finset.prod_congr rfl fun b _ => ?_
    have hbit : t.val.testBit b.val = decide ((t.val / 2 ^ b.val) % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (t.val / 2 ^ b.val) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit, hiter b]
    by_cases hb : (t.val / 2 ^ b.val) % 2 = 1 <;> simp [hb]
  rw [hqb]
  have hcb := cube_evaluate_bitProd 6
    (fun b : Fin 6 => toG ((fun y : M => 2 * y ^ 2 - 1)^[b.val] (zNodeListNat.getD k.val 0 : M)))
    (lastPoint v2Geometry mEx fixtureAttempt.w)
  change _ = Cube.evaluate 6
      (fun t : Fin (2 ^ 6) => ∏ b : Fin 6, if t.val.testBit b.val then
        toG ((fun y : M => 2 * y ^ 2 - 1)^[b.val] (zNodeListNat.getD k.val 0 : M)) else 1)
      (lastPoint v2Geometry mEx fixtureAttempt.w)
  rw [hcb]
  have hlen6 : (wFinalRoundList.map gOfF).length = 6 := rfl
  rw [fin_prod_cast hlen6 (fun b => (1 - evalG ((wFinalRoundList.map gOfF).getD b gZero)) +
    toG ((fun y : M => 2 * y ^ 2 - 1)^[b] (zNodeListNat.getD k.val 0 : M)) * evalG ((wFinalRoundList.map gOfF).getD b gZero))]
  refine Finset.prod_congr rfl fun b _ => ?_
  have hpt : evalG ((wFinalRoundList.map gOfF).getD b.val gZero) =
      lastPoint v2Geometry mEx fixtureAttempt.w b := by
    have hb : b.val < wFinalRoundList.length := b.isLt
    have hwf : wFinalRoundList[b.val] = wFinalRoundNat b.val := by fin_cases b <;> rfl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb,
      Option.map_some, Option.getD_some, evalG_gOfF, hwf]
    unfold lastPoint; rw [Rev.v2Geometry_e_eq, w_finalRounds_eq b]
  rw [hpt]

private theorem evalG_finalEvalWNat :
    evalG finalEvalWNat =
      Cube.evaluate 6
        (lastWeightOrd v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx fixtureAttempt.w fixtureOrd)
        (lastPoint v2Geometry mEx fixtureAttempt.w) := by
  unfold finalEvalWNat lastWeightOrd
  rw [evalG_gAdd, evalG_gMul, evalG_gOfF, evalG_finalEvalQueryNat,
    cube_evaluate_add, cube_evaluate_smul, Rev.v2Geometry_e_eq, w_finalBatch_eq]
  congr 1
  rw [evalG_cubeEval6Nat foldedWeights64Val rfl _ rfl]
  congr 1
  · funext t; exact evalG_foldedWeights64Val t
  · funext b
    have hb : b.val < wFinalRoundList.length := b.isLt
    have hwf : wFinalRoundList[b.val] = wFinalRoundNat b.val := by fin_cases b <;> rfl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb,
      Option.map_some, Option.getD_some, evalG_gOfF, hwf]
    unfold lastPoint; rw [Rev.v2Geometry_e_eq, w_finalRounds_eq b]

theorem fixture_final :
    Chain (fun i => (fixtureScaled.certificate i).val) (lastPoint v2Geometry mEx fixtureAttempt.w)
      (lastClaimOrd v2Geometry mEx fixtureScaled fixtureAttempt.w fixtureOrd)
      ((Payment.Pin3.completeAir fixturePay.toStatement v2Geometry).finalEval fixtureScaled.final
        (lastPoint v2Geometry mEx fixtureAttempt.w) *
       (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry).finalEval
        (lastWeightOrd v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx
          fixtureAttempt.w fixtureOrd)
        (lastPoint v2Geometry mEx fixtureAttempt.w)) := by
  have hstart :
      startLast v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩ =
        lastClaimOrd v2Geometry mEx fixtureScaled fixtureAttempt.w fixtureOrd := by
    unfold startLast lastClaimOrd; dsimp only
    rw [fixture_bodies_finalBatch, fixture_readG_claims_0, fixture_readG_claims_1]
    rfl
  have hchain := IOP.Sequential.boundaries
    (fun j : Fin 6 => quad (Sequential.bodies tM (script txRecorded) .finalRounds j.val))
    (lastPoint v2Geometry mEx fixtureAttempt.w)
    (startLast v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩)
  have hfin : IOP.Sequential.running
      (fun j : Fin 6 => quad (Sequential.bodies tM (script txRecorded) .finalRounds j.val))
      (lastPoint v2Geometry mEx fixtureAttempt.w)
      (startLast v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩) 6 =
      Cube.evaluate 6 fixtureScaled.final (lastPoint v2Geometry mEx fixtureAttempt.w) *
      Cube.evaluate 6
        (lastWeightOrd v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx
          fixtureAttempt.w fixtureOrd)
        (lastPoint v2Geometry mEx fixtureAttempt.w) := by
    rw [finalRunning_eq 6 le_rfl, final_sumcheck_ok, evalG_gMul, evalG_finalEvalTNat, evalG_finalEvalWNat]
  change Chain
      (fun j : Fin 6 => (IOP.Sequential.sent (fun j : Fin 6 => quad (Sequential.bodies tM (script txRecorded) .finalRounds j.val))
        (lastPoint v2Geometry mEx fixtureAttempt.w)
        (startLast v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩) j).val)
      (lastPoint v2Geometry mEx fixtureAttempt.w)
      (startLast v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩)
      (IOP.Sequential.running (fun j : Fin 6 => quad (Sequential.bodies tM (script txRecorded) .finalRounds j.val))
        (lastPoint v2Geometry mEx fixtureAttempt.w)
        (startLast v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩) 6) at hchain
  rw [hfin] at hchain
  rw [← hstart]
  exact hchain

/-! ### 4. Complete `AcceptOrd` assembly for `5406a314` -/

theorem fixture_acceptOrd :
    AcceptOrd v2Geometry (Payment.Pin3.completeAir fixturePay.toStatement v2Geometry) mEx
      fixtureScaled fixtureAttempt.w fixtureOrd where
  semantic := fixture_semantic
  distinct := fixture_distinct
  first := fixture_first
  second := fixture_second
  check := fixture_check
  final := fixture_final

#print axioms fixture_semantic
#print axioms fixture_final
#print axioms fixture_acceptOrd

end
end V2.Refine.Iff.Accepting
