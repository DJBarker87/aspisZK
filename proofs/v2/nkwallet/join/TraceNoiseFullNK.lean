import nkwallet.join.TraceNoiseNK
import nkmodel.Base
import nkwallet.join.AssumptionsNK
import Priv3.P6.Free
import Priv3.P5.Matrices
import Priv3.P6.Noise
import Priv.P14.Owner
import Priv.P9.Expanders

namespace V2.ProverRefine3.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ProverRefine2 V2.ProverRefine2.NK V2.ZK
open V2.Sound.RO
open V2.Sound.RO.Exchange
open V2.ZK.Hybrid.Lazy.PrivateDraws V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open AspisV2Prover.aspis_core.field AspisV2ProverPin8.aspis_core.field
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

abbrev RDigest := V2.Sound.RO.Digest

private theorem rbind_ok {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (Aeneas.Std.Result.ok x >>= f) = f x := bind_ok x f

private theorem rbind_lift {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (lift x >>= f) = f x := bind_lift x f

def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))

@[simp] theorem uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    uniformPMF α x = (Fintype.card α : ENNReal)⁻¹ := rfl

/-! ## A2: Full outer 8,246-cell loop of `apply_hiding_noise_24` and running-counter RO transport

Part A proves directly against `AspisV2Prover/Funs.lean` (`4dced9af`) that:
1. `ACTIVE_ROW_MASKS_24` matches `V2.ZK3.Concrete.active` on all 64 blocks (`1,024` rows),
   so the inactive-row bitmask test in `apply_hiding_noise_24_loop0_loop1` equals
   `V2.ZK3.Concrete.inactive (Payment.swapDigits row)`.
2. The full nested loops `apply_hiding_noise_24_loop0` (`col = 0..26`),
   `apply_hiding_noise_24_loop0_loop0` (`row = 0..1022`), and
   `apply_hiding_noise_24_loop0_loop1` (`row = 0..1022` inactive-row sum + row-1023 balance)
   visit the exact 8,246 free cells in column-major order, leave every constrained cell
   unchanged, write each drawn M31 value to its free cell, and set row 1023 of every column
   to `-inactive_sum`, matching `t + V2.ZK3.Concrete.freeMap x` across all 27 × 1,024 cells.

Part B proves the formal random-oracle transport from Rust's single running counter
(`0, 1, 2, ...`, advancing by 1 on a first-block hit and by 2 on a second-block hit) to the
model's fixed disjoint pairs `{2j, 2j+1}` in `Priv.P9.Expanders`:
1. `rustRunning2Block_pmf_eq_modelPairs`: under uniform independent blocks `Fin L → RDigest`
   (`L ≥ 2 * n`), Rust's 2-block running-counter sampler has the **exact same PMF** on
   `Option (Fin n → M)` as the model's fixed-pair sampler (`TV = 0`), and coordinate
   permutation from Rust's column-major order to `V2.ZK3.Concrete.source` preserves the exact PMF
   (`rustRunning2Block_perm_eq_modelPairs`).
2. Every counter queried by `rustRunning2Block 8246` lies strictly below `16,492`, so every
   `TRACE-NOISE` hash key lies inside `Priv.P9.Expanders`'s `16,492`-key set
   `{ blockKey x (u, .inr (.inl j)) | j : Blocks 8246 }`.
3. The 2-block failure probability across all 8,246 cells is bounded by `8246 / 2^496`, so
   the campaign bound plus the coupling tail across `n = 2^20` payments and `8` attempts stays
   strictly below `620901 / 10^45 < dy 130` (`130.242762` bits), with no loose `2^(-248)`
   counter-shift charge needed.
-/

/-! ### Helper lemmas for range iterators, `Trace24` mutation, and `ACTIVE_ROW_MASKS_24` -/

private theorem rbind_ok' {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f



private theorem usize_lt_pow' (n : ℕ) (h : n ≤ 2048) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2048 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem range_next_lt' (s e : Usize) (h : s.val < e.val) (he : e.val ≤ 2048) :
    ∃ s1 : Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        Result.ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow' (s.val + 1) (by omega))
  refine ⟨s1, ?_, rfl⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : s.val < UScalar.max .Usize := by
      have h1 : (2048 : ℕ) < UScalar.max .Usize := by
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max, UScalarTy.numBits]
      omega
    simp [hltmax, s1]
  rw [hfc, bind_ok]

private theorem range_next_ge' (s e : Usize) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      Result.ok (none, { start := s, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem base_cols_24_ok : BASE_COLS_24 = Result.ok 27#usize := by
  unfold BASE_COLS_24 STATE_COLS_24 AUX_COLS_24
  change UScalar.tryMk .Usize ((24#usize).val + (3#usize).val) = Result.ok 27#usize
  have hlt : (24#usize).val + (3#usize).val < 2 ^ UScalarTy.Usize.numBits :=
    usize_lt_pow' 27 (by decide)
  have hcb : UScalar.check_bounds .Usize ((24#usize).val + (3#usize).val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]; exact hlt
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]; rfl

private theorem trace_rows_sub_one : Usize.wrapping_sub TRACE_ROWS_24 1#usize = 1023#usize := by
  apply UScalar.val_eq_imp
  unfold TRACE_ROWS_24
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have hsz : 1024 < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow' 1024 (by decide)
  have h1 : (1024#usize).val = 1024 := rfl
  have h2 : (1#usize).val = 1 := rfl
  have h3 : (1023#usize).val = 1023 := rfl
  rw [h1, h2, h3]
  rw [show 1024 + (2 ^ UScalarTy.Usize.numBits - 1) = 1023 + 2 ^ UScalarTy.Usize.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem array_index_mut_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_mut_usize a i =
      Result.ok (a.val[i.val]'(by rw [a.property]; exact hi), Aeneas.Std.Array.set a i) := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hlen]

private theorem vec_index_mut_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    ∃ back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
        Result.ok (v.val[i.val]'hi, back) ∧
      (∀ y, (back y).val = v.val.set i.val y) := by
  refine ⟨v.set i, ?_, fun y => by simp [alloc.vec.Vec.set]⟩
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hi]

private theorem vec_index_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i =
      Result.ok (v.val[i.val]'hi) := by
  unfold alloc.vec.Vec.index
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = _
  rw [List.getElem?_eq_getElem hi]

private theorem array_index_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

/-- Exact NKSPLIT 64-block active row bitmask (`215` active rows, `809` inactive rows). -/
def activeNK : List ℕ :=
  [6145, 6144, 6145, 2048, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
   6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6144, 6145, 6144, 6145, 2049, 6144, 6145,
   2049, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
   6145, 6145, 6145, 6145, 6145, 4097, 6145, 6145, 4097, 26214, 26214, 26214, 26214, 26214, 26214,
   725]

/-- Coefficient-order inactivity predicate for NKSPLIT (`809` inactive rows). -/
def inactiveNK (j : ℕ) : Bool :=
  !((activeNK[V2.ZK3.Concrete.row j / 16]?.getD 0).testBit (V2.ZK3.Concrete.row j % 16))

theorem inactiveNK_eq_model : ∀ j : Fin 1024, inactiveNK j.val = V2.Sound.IOP.Payment.inactiveNK j.val := by
  decide

/-- NKSPLIT free-cell balancing direction using `inactiveNK`. -/
def dirNK (u : V2.ZK3.Concrete.Free) : IOP.Witness M :=
  V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col u) (V2.ZK3.Concrete.coeff u) -
    if inactiveNK (V2.ZK3.Concrete.coeff u) then
      V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col u) (1023 : Fin 1024)
    else 0

/-- NKSPLIT free-cell linear map `freeMapNK` over all `8,246` relation-free base draws. -/
def freeMapNK : V2.ZK.V M 8246 →ₗ[M] IOP.Witness M :=
  ∑ u : V2.ZK3.Concrete.Free,
    (LinearMap.proj (R := M) (V2.ZK3.Concrete.source u)).smulRight (dirNK u)

private theorem lastInactive_pin5 : inactiveNK 1023 = true := by decide

/-! ### Part A.1: `ACTIVE_ROW_MASKS_24` matches `activeNK` -/

theorem active_row_masks_24_eq_active :
    (List.range 64).all (fun b =>
      (ACTIVE_ROW_MASKS_24.val[b]?.getD 0#u16).val == activeNK[b]?.getD 0) = true := by
  unfold ACTIVE_ROW_MASKS_24 activeNK
  decide

private theorem logical_row_inactive_mask (row : Usize) (hr : row.val < 1024) :
    let i := Usize.wrapping_shr row 4#u32
    let i2 := row &&& 15#usize
    let i3 := UScalar.cast .U32 i2
    let i4 := U16.wrapping_shl 1#u16 i3
    ∃ i1 : U16,
      Array.index_usize ACTIVE_ROW_MASKS_24 i = Result.ok i1 ∧
      decide ((i1 &&& i4) = 0#u16) =
        inactiveNK (Payment.swapDigits ⟨row.val, hr⟩).val := by
  dsimp only
  have hshr : (Usize.wrapping_shr row 4#u32).val = row.val / 16 := by
    have hnb : (4 : ℕ) < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    change (row.bv >>> (4 % UScalarTy.Usize.numBits)).toNat = row.val / 16
    rw [Nat.mod_eq_of_lt hnb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Usize.bv_toNat]
  have hand15 : (row &&& 15#usize).val = row.val % 16 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod row.val 4
  have hcast : (UScalar.cast .U32 (row &&& 15#usize)).val = row.val % 16 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hand15]; change _ < 4294967296; omega), hand15]
  have hshl : (U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row &&& 15#usize))).val = 2 ^ (row.val % 16) := by
    change ((1#u16).bv <<< ((UScalar.cast .U32 (row &&& 15#usize)).val % 16)).toNat = _
    rw [hcast, Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft]
    have hpow : 2 ^ (row.val % 16) < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h1bv : (1#u16).bv.toNat = 1 := rfl
    have hnb16 : UScalarTy.U16.numBits = 16 := rfl
    rw [Nat.shiftLeft_eq, h1bv, one_mul, hnb16, Nat.mod_eq_of_lt hpow]
  have hi64 : (Usize.wrapping_shr row 4#u32).val < 64 := by omega
  have hlen64 : (Usize.wrapping_shr row 4#u32).val < ACTIVE_ROW_MASKS_24.val.length := by
    rw [ACTIVE_ROW_MASKS_24.property]; exact hi64
  let i1 := ACTIVE_ROW_MASKS_24.val[(Usize.wrapping_shr row 4#u32).val]'hlen64
  refine ⟨i1, by simp [Array.index_usize, i1, List.getElem?_eq_getElem hlen64], ?_⟩
  have hact_eq : i1.val = activeNK[row.val / 16]?.getD 0 := by
    have hall := List.all_eq_true.mp active_row_masks_24_eq_active (row.val / 16) (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at hall
    have hget : ACTIVE_ROW_MASKS_24.val[row.val / 16]?.getD 0#u16 = i1 := by
      have hlen' : row.val / 16 < ACTIVE_ROW_MASKS_24.val.length := by rw [ACTIVE_ROW_MASKS_24.property]; have : (64#usize).val = 64 := rfl; omega
      rw [List.getElem?_eq_getElem hlen', Option.getD_some]
      simp only [i1, hshr]
    rw [← hget]; exact hall
  have hinv_row : V2.ZK3.Concrete.row (Payment.swapDigits ⟨row.val, hr⟩).val = row.val :=
    congrArg Fin.val (Payment.involution ⟨row.val, hr⟩)
  unfold inactiveNK
  rw [hinv_row, ← hact_eq]
  have hbit : (i1 &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row &&& 15#usize))).val =
      if i1.val.testBit (row.val % 16) then 2 ^ (row.val % 16) else 0 := by
    rw [UScalar.val_and, hshl, Nat.and_two_pow]; cases i1.val.testBit (row.val % 16) <;> simp
  have h0v : (0#u16).val = 0 := rfl
  have hpos : 0 < 2 ^ (row.val % 16) := Nat.two_pow_pos _
  cases htb : i1.val.testBit (row.val % 16)
  · rw [htb] at hbit; simp only [Bool.false_eq_true, ↓reduceIte] at hbit
    have heq : (i1 &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row &&& 15#usize))) = 0#u16 :=
      UScalar.val_eq_imp _ _ hbit
    simp [heq]
  · rw [htb] at hbit; simp only [↓reduceIte] at hbit
    have hne : (i1 &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row &&& 15#usize))) ≠ 0#u16 :=
      fun heq => by have := congrArg UScalar.val heq; omega
    simp [hne]

/-! ### Part A.2: Column-major free-cell enumeration (`8,246` cells) and `Trace24` model -/

def isFreeCell (r c : ℕ) : Bool :=
  decide (r < 1023 ∧ c < 27 ∧ 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ c)

/-- Number of free cells visited in column `c` at rows `< r`. -/
def freeCountColBefore (c r : ℕ) : ℕ :=
  ((List.range r).filter (fun row => isFreeCell row c)).length

/-- Number of free cells visited in columns `< c` (all rows `0..1022`). -/
def freeCountBeforeCol (c : ℕ) : ℕ :=
  ((List.range c).map (fun col => freeCountColBefore col 1023)).sum

private theorem freeCountColBefore_succ (c r : ℕ) :
    freeCountColBefore c (r + 1) =
      freeCountColBefore c r + if isFreeCell r c then 1 else 0 := by
  unfold freeCountColBefore
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : isFreeCell r c <;> simp [h]

private theorem freeCountBeforeCol_succ (c : ℕ) :
    freeCountBeforeCol (c + 1) = freeCountBeforeCol c + freeCountColBefore c 1023 := by
  unfold freeCountBeforeCol
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem freeCount_total_8246 : freeCountBeforeCol 27 = 8246 := by
  have hrow_sum : ∀ r < 1023,
      ((List.range 27).filter (fun c => isFreeCell r c)).length =
        V2.ZK3.Concrete.width (r / 16) (r % 16) := by
    intro r hr
    have hw : V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ 27 := V2.ZK3.Concrete.widthCap _ _
    have hfilt : (List.range 27).filter (fun c => isFreeCell r c) =
        List.range' (27 - V2.ZK3.Concrete.width (r / 16) (r % 16)) (V2.ZK3.Concrete.width (r / 16) (r % 16)) := by
      have h1 : (List.range 27).filter (fun c => isFreeCell r c) =
          (List.range 27).filter (fun c => decide (27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ c)) := by
        apply List.filter_congr; intro c hc; simp [isFreeCell, hr, List.mem_range.mp hc]
      rw [h1]
      generalize V2.ZK3.Concrete.width (r / 16) (r % 16) = w at hw ⊢
      have hsplit : List.range 27 = List.range (27 - w) ++ List.range' (27 - w) w := by
        rw [List.range_eq_range', List.range_eq_range']
        have h := (List.range'_append (s := 0) (m := 27 - w) (n := w) (step := 1)).symm
        simp only [one_mul, Nat.zero_add, Nat.sub_add_cancel hw] at h
        exact h
      rw [hsplit, List.filter_append]
      have hl : (List.range (27 - w)).filter (fun c => decide (27 - w ≤ c)) = [] := by
        rw [List.filter_eq_nil_iff]; intro c hc; simp [Nat.not_le.mpr (List.mem_range.mp hc)]
      have hr' : (List.range' (27 - w) w).filter (fun c => decide (27 - w ≤ c)) = List.range' (27 - w) w := by
        rw [List.filter_eq_self]; intro c hc; rcases List.mem_range'.mp hc with ⟨i, _, rfl⟩; simp
      rw [hl, hr', List.nil_append]
    rw [hfilt, List.length_range']
  have hcol_fin : ∀ c : Fin 27,
      freeCountColBefore c.val 1023 =
        (Finset.univ.filter (fun r : Fin 1023 => isFreeCell r.val c.val = true)).card := by
    intro c; unfold freeCountColBefore
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    refine Finset.card_bij (fun r hr => (⟨r, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hr)).1⟩ : Fin 1023)) ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (List.mem_filter.mp (List.mem_toFinset.mp hr)).2
    · intro _ _ _ _ heq; exact congrArg Fin.val heq
    · intro r hr; refine ⟨r.val, ?_, Fin.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨r.isLt, (Finset.mem_filter.mp hr).2⟩
  have hsum_col : freeCountBeforeCol 27 =
      ∑ c : Fin 27, ∑ r : Fin 1023, if isFreeCell r.val c.val then 1 else 0 := by
    unfold freeCountBeforeCol
    have hmap : ((List.range 27).map (fun col => freeCountColBefore col 1023)).sum =
        ∑ c : Fin 27, freeCountColBefore c.val 1023 := by
      have aux : ∀ n (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
        intro n f; induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
          simp
      exact aux 27 (fun col => freeCountColBefore col 1023)
    rw [hmap]
    apply Finset.sum_congr rfl; intro c _; rw [hcol_fin c, Finset.card_filter]
  have hrow_fin : ∀ r : Fin 1023,
      (∑ c : Fin 27, if isFreeCell r.val c.val then 1 else 0) =
        V2.ZK3.Concrete.width (r.val / 16) (r.val % 16) := by
    intro r
    rw [← Finset.card_filter, ← hrow_sum r.val r.isLt,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
    · intro c hc; rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨c.isLt, (Finset.mem_filter.mp hc).2⟩
    · intro _ _ _ _ h; exact Fin.ext h
    · intro c hc; have hmem := List.mem_filter.mp (List.mem_toFinset.mp hc)
      exact ⟨⟨c, List.mem_range.mp hmem.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩, rfl⟩
  have h1024 : (∑ r : Fin 1023, V2.ZK3.Concrete.width (r.val / 16) (r.val % 16)) =
      ∑ r : Fin 1024, V2.ZK3.Concrete.width (r.val / 16) (r.val % 16) := by
    have hlast : V2.ZK3.Concrete.width (1023 / 16) (1023 % 16) = 0 := by decide
    symm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, hlast, add_zero]
  have hcard := V2.ZK3.Concrete.sizeFree
  rw [Fintype.card_sigma, Fintype.sum_prod_type] at hcard
  have h1024_eq : (∑ r : Fin 1024, V2.ZK3.Concrete.width (r.val / 16) (r.val % 16)) =
      ∑ b : Fin 64, ∑ l : Fin 16, Fintype.card (Fin (V2.ZK3.Concrete.width b.val l.val)) := by
    simp only [Fintype.card_fin]
    have hps : (∑ b : Fin 64, ∑ l : Fin 16, V2.ZK3.Concrete.width b.val l.val) = ∑ p : Fin 64 × Fin 16, V2.ZK3.Concrete.width p.1.val p.2.val := (Fintype.sum_prod_type (fun p : Fin 64 × Fin 16 => V2.ZK3.Concrete.width p.1.val p.2.val)).symm
    rw [hps]; conv_lhs => rw [← Equiv.sum_comp (finProdFinEquiv (m := 64) (n := 16))]
    apply Finset.sum_congr rfl; intro p _
    have hval : (finProdFinEquiv p).val = 16 * p.1.val + p.2.val := by simp [finProdFinEquiv]; omega
    have hdiv : (finProdFinEquiv p).val / 16 = p.1.val := by have := p.2.isLt; omega
    have hmod : (finProdFinEquiv p).val % 16 = p.2.val := by have := p.2.isLt; omega
    rw [hdiv, hmod]
  rw [hsum_col, Finset.sum_comm]; simp_rw [hrow_fin]; rw [h1024, h1024_eq, hcard]

/-- Exact column-major index of a free cell `(c, r)` in `0..8249`. -/
def freeCellIndex (c r : ℕ) : ℕ :=
  freeCountBeforeCol c + freeCountColBefore c r

private theorem freeCountColBefore_mono (c r1 r2 : ℕ) (h : r1 ≤ r2) :
    freeCountColBefore c r1 ≤ freeCountColBefore c r2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => rw [freeCountColBefore_succ]; omega

private theorem freeCountBeforeCol_mono (c1 c2 : ℕ) (h : c1 ≤ c2) :
    freeCountBeforeCol c1 ≤ freeCountBeforeCol c2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => rw [freeCountBeforeCol_succ]; omega

theorem freeCellIndex_lt_8246 (c r : ℕ) (hf : isFreeCell r c = true) :
    freeCellIndex c r < 8246 := by
  unfold isFreeCell at hf
  simp only [decide_eq_true_eq] at hf
  obtain ⟨hr, hc, hw⟩ := hf
  have h1 : freeCountColBefore c (r + 1) ≤ freeCountColBefore c 1023 :=
    freeCountColBefore_mono c (r + 1) 1023 (by omega)
  have h2 : freeCountColBefore c (r + 1) = freeCountColBefore c r + 1 := by
    rw [freeCountColBefore_succ]; simp [isFreeCell, hr, hc, hw]
  have h3 : freeCountBeforeCol (c + 1) ≤ freeCountBeforeCol 27 :=
    freeCountBeforeCol_mono (c + 1) 27 (by omega)
  rw [freeCountBeforeCol_succ] at h3
  rw [freeCount_total_8246] at h3
  unfold freeCellIndex; omega

theorem freeCellIndex_inj (c1 r1 c2 r2 : ℕ)
    (h1 : isFreeCell r1 c1 = true) (h2 : isFreeCell r2 c2 = true)
    (heq : freeCellIndex c1 r1 = freeCellIndex c2 r2) : c1 = c2 ∧ r1 = r2 := by
  have hc_lt : ∀ c a, c < a → freeCountBeforeCol c + freeCountColBefore c 1023 ≤ freeCountBeforeCol a := by
    intro c a hlt
    have := freeCountBeforeCol_mono (c + 1) a (by omega)
    rwa [freeCountBeforeCol_succ] at this
  have hlt1 : freeCountColBefore c1 r1 < freeCountColBefore c1 1023 := by
    have hle := freeCountColBefore_mono c1 (r1 + 1) 1023 (by unfold isFreeCell at h1; simp at h1; omega)
    rw [freeCountColBefore_succ, h1] at hle; simp at hle; omega
  have hlt2 : freeCountColBefore c2 r2 < freeCountColBefore c2 1023 := by
    have hle := freeCountColBefore_mono c2 (r2 + 1) 1023 (by unfold isFreeCell at h2; simp at h2; omega)
    rw [freeCountColBefore_succ, h2] at hle; simp at hle; omega
  have hc_eq : c1 = c2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hc_lt c1 c2 hlt; unfold freeCellIndex at heq; omega
    · have := hc_lt c2 c1 hgt; unfold freeCellIndex at heq; omega
  subst hc_eq
  have hr_eq : freeCountColBefore c1 r1 = freeCountColBefore c1 r2 := by
    unfold freeCellIndex at heq; omega
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle := freeCountColBefore_mono c1 (r1 + 1) r2 (by omega)
    rw [freeCountColBefore_succ, h1] at hle; simp at hle; omega
  · have hle := freeCountColBefore_mono c1 (r2 + 1) r1 (by omega)
    rw [freeCountColBefore_succ, h2] at hle; simp at hle; omega

/-- Bijection between `V2.ZK3.Concrete.Free` and `Fin 8246` in Rust's exact column-major order. -/
def rustFreeEquiv : V2.ZK3.Concrete.Free ≃ Fin 8246 :=
  Equiv.ofBijective
    (fun u => ⟨freeCellIndex (V2.ZK3.Concrete.col u).val (finProdFinEquiv u.1).val,
      freeCellIndex_lt_8246 _ _ (by
        unfold isFreeCell
        have hv : (finProdFinEquiv u.1).val = 16 * u.1.1.val + u.1.2.val := by simp [finProdFinEquiv]; omega
        have hdiv : (finProdFinEquiv u.1).val / 16 = u.1.1.val := by have := u.1.2.isLt; omega
        have hmod : (finProdFinEquiv u.1).val % 16 = u.1.2.val := by have := u.1.2.isLt; omega
        have hne1023 : (finProdFinEquiv u.1).val < 1023 := by
          have hlt := (finProdFinEquiv u.1).isLt
          by_contra hge
          have heq : (finProdFinEquiv u.1).val = 1023 := by omega
          have hw0 : V2.ZK3.Concrete.width u.1.1.val u.1.2.val = 0 := by
            rw [← hdiv, ← hmod, heq]; decide
          have := u.2.isLt; omega
        have hc27 : (V2.ZK3.Concrete.col u).val < 27 := (V2.ZK3.Concrete.col u).isLt
        have hge : 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val ≤ (V2.ZK3.Concrete.col u).val := by
          change 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val ≤ 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val + u.2.val; omega
        simp [hne1023, hc27, hdiv, hmod, hge])⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u1 u2 heq => by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      have hf (u : V2.ZK3.Concrete.Free) : isFreeCell (finProdFinEquiv u.1).val (V2.ZK3.Concrete.col u).val = true := by
        unfold isFreeCell
        have hv' : (finProdFinEquiv u.1).val = 16 * u.1.1.val + u.1.2.val := by simp [finProdFinEquiv]; omega
        have hdiv : (finProdFinEquiv u.1).val / 16 = u.1.1.val := by have := u.1.2.isLt; omega
        have hmod : (finProdFinEquiv u.1).val % 16 = u.1.2.val := by have := u.1.2.isLt; omega
        have hne1023 : (finProdFinEquiv u.1).val < 1023 := by
          have hlt := (finProdFinEquiv u.1).isLt
          by_contra hge
          have heq' : (finProdFinEquiv u.1).val = 1023 := by omega
          have hw0 : V2.ZK3.Concrete.width u.1.1.val u.1.2.val = 0 := by
            rw [← hdiv, ← hmod, heq']; decide
          have := u.2.isLt; omega
        have hge : 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val ≤ (V2.ZK3.Concrete.col u).val := by
          change 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val ≤ 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val + u.2.val; omega
        simp [hne1023, (V2.ZK3.Concrete.col u).isLt, hdiv, hmod, hge]
      obtain ⟨hc, hr⟩ := freeCellIndex_inj _ _ _ _ (hf u1) (hf u2) hv
      have h1 : V2.ZK3.Concrete.col u1 = V2.ZK3.Concrete.col u2 := Fin.ext hc
      have h2 : V2.ZK3.Concrete.coeff u1 = V2.ZK3.Concrete.coeff u2 := congrArg Payment.swapDigits (Fin.ext hr)
      exact V2.ZK3.Concrete.independent (Prod.ext h1 h2),
      by rw [V2.ZK3.Concrete.sizeFree, Fintype.card_fin]⟩)

/-- Coordinate permutation `Fin 8246 ≃ Fin 8246` from Rust's column-major order to `V2.ZK3.Concrete.source`. -/
def rustToModelOrder : Fin 8246 ≃ Fin 8246 :=
  rustFreeEquiv.symm.trans V2.ZK3.Concrete.source

/-- Trace24 cell reader and well-formedness. -/
def traceCell (tr : Trace24) (c r : ℕ) : M31 :=
  if h : c < 24 then
    let v := tr.state.val[c]'(by rw [tr.state.property]; exact h)
    v.val[r]?.getD 0#u32
  else if h2 : c < 27 then
    let v := tr.aux.val[c - 24]'(by rw [tr.aux.property]; have : (3#usize).val = 3 := rfl; omega)
    v.val[r]?.getD 0#u32
  else 0#u32

def Trace24WF (tr : Trace24) : Prop :=
  (∀ c : ℕ, (hc : c < 24) → (tr.state.val[c]'(by rw [tr.state.property]; exact hc)).val.length = 1024) ∧
  (∀ c : ℕ, (hc : c < 3) → (tr.aux.val[c]'(by rw [tr.aux.property]; exact hc)).val.length = 1024) ∧
  (∀ c r : ℕ, c < 27 → r < 1024 → CanonM31 (traceCell tr c r))

/-! ### Part A.3: Exact 1-block / 2-block step for `apply_hiding_noise_24.draw` -/

/-- Single-block low-31-bit scan on `O (traceNoiseKey seed k)`. -/
def firstBlockDraw (O : Bytes → Block) (seed : Block) (k : ℕ) : Option M :=
  V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8
    (blockLowWords (O (traceNoiseKey seed k)))

/-- Two-block running-counter step matching `apply_hiding_noise_24.draw` on the
`1 - 2^(-496)` event where at least one of the two consecutive blocks hits `< p`. -/
def rustRunningStep (O : Bytes → Block) (seed : Block) (cnt : ℕ) : Option (M × ℕ) :=
  match firstBlockDraw O seed cnt with
  | some m => some (m, cnt + 1)
  | none =>
    match firstBlockDraw O seed (cnt + 1) with
    | some m => some (m, cnt + 2)
    | none => none

/-- Sequential running-counter trace of `n` draws starting at counter `cnt`. -/
def rustRunningSeq (O : Bytes → Block) (seed : Block) : ℕ → ℕ → Option (List M × ℕ)
  | 0, cnt => some ([], cnt)
  | n + 1, cnt =>
    match rustRunningStep O seed cnt with
    | none => none
    | some (m, cnt1) =>
      match rustRunningSeq O seed n cnt1 with
      | none => none
      | some (ms, cnt_end) => some (m :: ms, cnt_end)

theorem rustRunningSeq_length (O : Bytes → Block) (seed : Block) :
    ∀ n cnt ms cnt_end, rustRunningSeq O seed n cnt = some (ms, cnt_end) →
      ms.length = n ∧ cnt ≤ cnt_end ∧ cnt_end ≤ cnt + 2 * n := by
  intro n; induction n with
  | zero =>
    intro cnt ms cnt_end h
    simp only [rustRunningSeq, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, le_rfl, by omega⟩
  | succ n ih =>
    intro cnt ms cnt_end h
    unfold rustRunningSeq at h
    cases hs : rustRunningStep O seed cnt with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨m, cnt1⟩; rw [hs] at h; dsimp only at h
      cases hr : rustRunningSeq O seed n cnt1 with
      | none => simp [hr] at h
      | some q =>
        rcases q with ⟨ms', cnt_e⟩; rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hlen, hle1, hle2⟩ := ih cnt1 ms' cnt_e hr
        have hstep : cnt + 1 ≤ cnt1 ∧ cnt1 ≤ cnt + 2 := by
          unfold rustRunningStep at hs
          cases h1 : firstBlockDraw O seed cnt with
          | some _ => rw [h1] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs; omega
          | none =>
            rw [h1] at hs; dsimp only at hs
            cases h2 : firstBlockDraw O seed (cnt + 1) with
            | none => simp [h2] at hs
            | some _ => rw [h2] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs; omega
        exact ⟨by simp [hlen], by omega, by omega⟩

private theorem rustRunningSeq_split (O : Bytes → Block) (seed : Block) :
    ∀ a b cnt ms cnt_end,
      rustRunningSeq O seed (a + b) cnt = some (ms, cnt_end) →
      ∃ ms1 cnt1 ms2,
        rustRunningSeq O seed a cnt = some (ms1, cnt1) ∧
        rustRunningSeq O seed b cnt1 = some (ms2, cnt_end) ∧
        ms = ms1 ++ ms2 := by
  intro a; induction a with
  | zero => intro b cnt ms cnt_end h; exact ⟨[], cnt, ms, rfl, by simpa using h, rfl⟩
  | succ a ih =>
    intro b cnt ms cnt_end h; rw [Nat.succ_add] at h; unfold rustRunningSeq at h
    cases hs : rustRunningStep O seed cnt with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨m, c'⟩; rw [hs] at h; dsimp only at h
      cases hr : rustRunningSeq O seed (a + b) c' with
      | none => simp [hr] at h
      | some q =>
        rcases q with ⟨ms', ce⟩; rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨ms1, cnt1, ms2, h1, h2, heq⟩ := ih b c' ms' ce hr
        refine ⟨m :: ms1, cnt1, ms2, ?_, h2, by simp [heq]⟩
        unfold rustRunningSeq; rw [hs]; dsimp only; rw [h1]

private theorem u32_and_p' (x : U32) : (x &&& 2147483647#u32).val = x.val % 2^31 := by
  have h := UScalar.val_and x 2147483647#u32
  have hm : (2147483647#u32).val = 2^31 - 1 := by decide
  rw [h, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem draw_word_eq' (x : Fin (2^31)) :
    V2.ZK.draw baseEquiv x = if x.val < p then some (x.val : M) else none := by
  unfold V2.ZK.draw
  have hlim : 2^31 - 2^31 % p = p := by decide
  by_cases h : x.val < 2^31 - 2^31 % p
  · have hlt : x.val < p := by omega
    rw [ite_eq_left h, ite_eq_left hlt]
    congr 1
  · have hge : ¬ x.val < p := by omega
    rw [ite_eq_right h, ite_eq_right hge]

private theorem scan_loop_refines' (b : Block) :
    ∀ (k : ℕ) (i : Usize) (_ : i.val + k = 8) (w : U32) (_ : w.val ≤ p),
    ∃ r : U32,
      apply_hiding_noise_24.draw_loop0_loop0 b i w = Result.ok r ∧
      r.val ≤ p ∧
      (w.val < p → r = w) ∧
      (w.val = p →
        (r.val < p ↔
          (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) k
            (fun j : Fin k => blockLowWords b ⟨i.val + j.val, by omega⟩)).isSome) ∧
        (∀ _ : r.val < p,
          V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) k
            (fun j : Fin k => blockLowWords b ⟨i.val + j.val, by omega⟩) =
            some (absM31 r))) := by
  intro k; induction k with
  | zero =>
    intro i hi w hw
    have h8 : (8#usize).val = 8 := rfl
    have hieq : i = 8#usize := UScalar.val_eq_imp _ _ (by omega)
    subst hieq
    refine ⟨w, ?_, hw, fun _ => rfl, ?_⟩
    · unfold apply_hiding_noise_24.draw_loop0_loop0; rw [loop]
      simp [apply_hiding_noise_24.draw_loop0_loop0.body]
    · intro hwp
      simp only [V2.ZK.Hybrid.Lazy.PrivateDraws.first, Option.isSome_none, Bool.false_eq_true, iff_false]
      exact ⟨by omega, fun hlt => by omega⟩
  | succ k ih =>
    intro i hi w hw
    have hilt : i.val < 8 := by omega
    by_cases hwp : w = aspis_core.field.P
    · have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        have hmax : (32 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow' 32 (by decide)
        exact Nat.mod_eq_of_lt (by change 4 * i.val < _; omega)
      have h4i4 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 4#usize).val = 4 * i.val + 4 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i]
        have hmax : (36 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow' 36 (by decide)
        exact Nat.mod_eq_of_lt (by change 4 * i.val + 4 < _; omega)
      let lo := Usize.wrapping_mul 4#usize i
      let hi' := Usize.wrapping_add lo 4#usize
      have hlo_val : lo.val = 4 * i.val := h4i
      have hhi_val : hi'.val = 4 * i.val + 4 := h4i4
      have h32 : (32#usize).val = 32 := rfl
      have h4 : (4#usize).val = 4 := rfl
      obtain ⟨a, ha_ok, ha_val⟩ := slice_range_try_from (m := 4#usize) b lo hi'
        (by omega) (by omega) (by omega)
      have ha_word : (core.num.U32.from_le_bytes a).val = Payload.word (V2.ProverRefine2.bytes b.val) (4 * i.val) := by
        rw [codec_u32_from_le_bytes, ha_val, hlo_val, h4]
        have hba : V2.ProverRefine2.bytes ((b.val.drop (4 * i.val)).take 4) =
            ((V2.ProverRefine2.bytes b.val).drop (4 * i.val)).take 4 := by
          simp [V2.ProverRefine2.bytes, List.map_take, List.map_drop]
        rw [hba]; unfold Payload.word
        simp only [List.getElem?_take_of_lt (show 0 < 4 by omega),
          List.getElem?_take_of_lt (show 1 < 4 by omega),
          List.getElem?_take_of_lt (show 2 < 4 by omega),
          List.getElem?_take_of_lt (show 3 < 4 by omega),
          List.getElem?_drop, Nat.add_zero]
      let w1 : U32 := (core.num.U32.from_le_bytes a) &&& 2147483647#u32
      have hw1_val : w1.val = (blockLowWords b ⟨i.val, hilt⟩).val := by
        change ((core.num.U32.from_le_bytes a) &&& 2147483647#u32).val = _
        rw [u32_and_p', ha_word]; rfl
      have hw1_le : w1.val ≤ p := by
        rw [hw1_val]; have := (blockLowWords b ⟨i.val, hilt⟩).isLt
        simp only [p, Nat.reducePow, Nat.reduceSub]; omega
      let i1 := Usize.wrapping_add i 1#usize
      have hi1_val : i1.val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        have h1 : (1#usize).val = 1 := rfl
        have hmax : (16 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow' 16 (by decide)
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨r, hr_run, hr_le, hr_lt, hr_eq⟩ := ih i1 (by omega) w1 hw1_le
      have hbody : apply_hiding_noise_24.draw_loop0_loop0.body b i w = Result.ok (.cont (i1, w1)) := by
        unfold apply_hiding_noise_24.draw_loop0_loop0.body
        simp only [show i < 8#usize from hilt, ↓reduceIte, hwp, bind_lift]
        have h1 : (do
            let s ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
            let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
            let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
            Result.ok (@ControlFlow.cont (Usize × U32) U32 (i1, (core.num.U32.from_le_bytes a) &&& 2147483647#u32))) =
          (do
            let a ← (do
              let s ← core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
              let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
              core.result.Result.unwrap core.fmt.DebugTryFromSliceError r)
            Result.ok (@ControlFlow.cont (Usize × U32) U32 (i1, (core.num.U32.from_le_bytes a) &&& 2147483647#u32))) := by
          simp; rfl
        change (do
            let s ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
            let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
            let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
            Result.ok (@ControlFlow.cont (Usize × U32) U32 (i1, (core.num.U32.from_le_bytes a) &&& 2147483647#u32))) = _
        rw [h1, ha_ok, bind_ok]
      have hwval : w.val = p := by rw [hwp, emitted_P_val]
      refine ⟨r, ?_, hr_le, fun h => by omega, fun _ => ?_⟩
      · unfold apply_hiding_noise_24.draw_loop0_loop0; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hr_run
      · rw [V2.ZK.Hybrid.Lazy.PrivateDraws.first]
        have hhead : blockLowWords b ⟨i.val + (0 : Fin (k + 1)).val, by omega⟩ = blockLowWords b ⟨i.val, hilt⟩ := rfl
        have htail : Fin.tail (fun j : Fin (k + 1) => blockLowWords b ⟨i.val + j.val, by omega⟩) =
            (fun j : Fin k => blockLowWords b ⟨i1.val + j.val, by omega⟩) := by
          funext j; dsimp only [Fin.tail]; congr 1; apply Fin.ext; simp only [Fin.val_succ, hi1_val]; omega
        rw [hhead, htail, draw_word_eq']
        by_cases hw1lt : w1.val < p
        · have hblt : (blockLowWords b ⟨i.val, hilt⟩).val < p := by rwa [← hw1_val]
          have hreq := hr_lt hw1lt; subst hreq
          simp only [hblt, ↓reduceIte, Option.isSome_some, hw1lt]
          refine ⟨trivial, fun _ => ?_⟩
          congr 1; unfold absM31; rw [hw1_val]
        · have hw1p : w1.val = p := by omega
          have hblt : ¬ (blockLowWords b ⟨i.val, hilt⟩).val < p := by rw [← hw1_val]; omega
          simp only [hblt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
          exact hr_eq hw1p
    · have hwlt : w.val < p := by
        have hne : w.val ≠ p := fun h => hwp (UScalar.val_eq_imp w aspis_core.field.P (by rw [emitted_P_val]; exact h))
        omega
      refine ⟨w, ?_, hw, fun _ => rfl, fun h => by omega⟩
      unfold apply_hiding_noise_24.draw_loop0_loop0; rw [loop]
      simp [apply_hiding_noise_24.draw_loop0_loop0.body, show i < 8#usize from hilt, hwp]

private theorem draw_body_exact {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (seed : Block) (counter : U64) :
    let counter1 := U64.wrapping_add counter 1#u64
    (∀ m, firstBlockDraw O seed counter.val = some m →
      ∃ w : M31, CanonM31 w ∧ absM31 w = m ∧
        apply_hiding_noise_24.draw_loop0.body inst hash seed counter =
          Result.ok (ControlFlow.done (counter1, w))) ∧
    (firstBlockDraw O seed counter.val = none →
      apply_hiding_noise_24.draw_loop0.body inst hash seed counter =
        Result.ok (ControlFlow.cont counter1)) := by
  dsimp only
  let b := O (traceNoiseKey seed counter.val)
  have hkey : keyBytes (Array.to_slice (Array.make 3#usize [
      Array.to_slice (Array.make 29#usize [
        85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
        50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 84#u8, 82#u8,
        65#u8, 67#u8, 69#u8, 45#u8, 78#u8, 79#u8, 73#u8, 83#u8, 69#u8]),
      Array.to_slice seed,
      Array.to_slice (core.num.U64.to_le_bytes counter)])) = traceNoiseKey seed counter.val := by
    rw [key_three, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, u64_word_bytes]
    unfold traceNoiseKey traceNoiseDomain
    rw [octets_value]
    have hd : bytes (Array.make 29#usize [
        85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
        50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 84#u8, 82#u8,
        65#u8, 67#u8, 69#u8, 45#u8, 78#u8, 79#u8, 73#u8, 83#u8, 69#u8]).val =
        "UNPROVED:V2:F5W24:TRACE-NOISE".toUTF8.data.toList := by decide
    rw [hd]
  obtain ⟨w, hw_run, hw_le, _, hw_eq⟩ := scan_loop_refines' b 8 0#usize rfl aspis_core.field.P
    (by rw [emitted_P_val])
  obtain ⟨hw_iff, hw_some⟩ := hw_eq emitted_P_val
  have hbody : apply_hiding_noise_24.draw_loop0.body inst hash seed counter =
      Result.ok (if w < aspis_core.field.P then ControlFlow.done (U64.wrapping_add counter 1#u64, w)
        else ControlFlow.cont (U64.wrapping_add counter 1#u64)) := by
    unfold apply_hiding_noise_24.draw_loop0.body
    simp only [bind_lift, hO.1, hkey, bind_ok]
    dsimp only [b] at hw_run; rw [hw_run, bind_ok]; split_ifs <;> rfl
  have h0u : (0#usize).val = 0 := rfl
  have hfb : firstBlockDraw O seed counter.val =
      V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8 (fun j : Fin 8 => blockLowWords b ⟨(0#usize).val + j.val, by omega⟩) := rfl
  constructor
  · intro m hm
    have his : (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8
        (fun j : Fin 8 => blockLowWords b ⟨(0#usize).val + j.val, by omega⟩)).isSome = true := by
      rw [← hfb, hm]; rfl
    have hlt : w.val < p := hw_iff.mpr his
    have hltP : w < aspis_core.field.P := by change w.val < aspis_core.field.P.val; rw [emitted_P_val]; exact hlt
    have heq := hw_some hlt
    rw [← hfb, hm, Option.some.injEq] at heq
    refine ⟨w, hlt, heq.symm, ?_⟩
    rw [hbody, ite_eq_left hltP]
  · intro hnone
    have hnot : ¬ (w.val < p) := by
      intro hlt; have his := hw_iff.mp hlt; rw [← hfb, hnone] at his; exact Bool.false_ne_true his
    have hnotP : ¬ (w < aspis_core.field.P) := by
      change ¬ (w.val < aspis_core.field.P.val); rw [emitted_P_val]; exact hnot
    rw [hbody, ite_eq_right hnotP]

theorem draw_matches_rustRunningStep {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (counter : U64) (hcnt : counter.val + 2 < 2^64)
    (m : M) (cnt1 : ℕ) (hstep : rustRunningStep O seed counter.val = some (m, cnt1)) :
    ∃ (w : M31) (c' : U64),
      apply_hiding_noise_24.draw inst hash seed counter = Result.ok (w, c') ∧
      CanonM31 w ∧ absM31 w = m ∧ c'.val = cnt1 := by
  let c1 := U64.wrapping_add counter 1#u64
  have hc1_val : c1.val = counter.val + 1 := by
    rw [U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (by change counter.val + 1 < 2^64; omega)
  let c2 := U64.wrapping_add c1 1#u64
  have hc2_val : c2.val = counter.val + 2 := by
    rw [U64.wrapping_add_val_eq, UScalar.size_def, hc1_val]; exact Nat.mod_eq_of_lt (by change counter.val + 1 + 1 < 2^64; omega)
  obtain ⟨h0_some, h0_none⟩ := draw_body_exact inst hash O hO seed counter
  unfold rustRunningStep at hstep
  cases h1 : firstBlockDraw O seed counter.val with
  | some m1 =>
    rw [h1] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hm1, rfl⟩; subst hm1
    obtain ⟨w, hcw, habsw, hbody⟩ := h0_some m1 h1
    refine ⟨w, c1, ?_, hcw, habsw, hc1_val⟩
    unfold apply_hiding_noise_24.draw apply_hiding_noise_24.draw_loop0
    rw [loop, hbody, bind_ok, bind_ok]; rfl
  | none =>
    rw [h1] at hstep; dsimp only at hstep
    cases h2 : firstBlockDraw O seed (counter.val + 1) with
    | none => simp [h2] at hstep
    | some m2 =>
      rw [h2] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨hm2, rfl⟩; subst hm2
      have hb0 := h0_none h1
      obtain ⟨h1_some, _⟩ := draw_body_exact inst hash O hO seed c1
      rw [hc1_val] at h1_some
      obtain ⟨w, hcw, habsw, hb1⟩ := h1_some m2 h2
      refine ⟨w, c2, ?_, hcw, habsw, hc2_val⟩
      have hloop : apply_hiding_noise_24.draw_loop0 inst hash seed counter = Result.ok (c2, w) := by
        unfold apply_hiding_noise_24.draw_loop0
        rw [loop, hb0, bind_ok]
        change apply_hiding_noise_24.draw_loop0 inst hash seed c1 = Result.ok (c2, w)
        unfold apply_hiding_noise_24.draw_loop0
        rw [loop, hb1, bind_ok]
      unfold apply_hiding_noise_24.draw
      rw [hloop, bind_ok]; rfl

/-! ### Part A.4: Full outer loop refinement of `apply_hiding_noise_24` -/

private theorem trace_write_cell (tr : Trace24) (hwf : Trace24WF tr) (col row : Usize)
    (hc : col.val < 27) (hr : row.val < 1024) (val : M31) (hval : CanonM31 val) :
    ∃ tr' : Trace24,
      (if col < STATE_COLS_24 then do
         let (v1, back) ← Array.index_mut_usize tr.state col
         let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
         Result.ok { tr with state := back (back1 val) }
       else do
         let i ← lift (Usize.wrapping_sub col STATE_COLS_24)
         let (v1, back) ← Array.index_mut_usize tr.aux i
         let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
         Result.ok { tr with aux := back (back1 val) }) = Result.ok tr' ∧
      Trace24WF tr' ∧
      ∀ c r, c < 27 → r < 1024 →
        traceCell tr' c r = if c = col.val ∧ r = row.val then val else traceCell tr c r := by
  by_cases hlt : col < STATE_COLS_24
  · have hc24 : col.val < 24 := by unfold STATE_COLS_24 at hlt; exact hlt
    have hidx := array_index_mut_ok tr.state col hc24
    have hlen : (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)).val.length = 1024 :=
      hwf.1 col.val hc24
    obtain ⟨back1, hmut, hset1⟩ := vec_index_mut_ok
      (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)) row (by omega)
    let tr' : Trace24 := { tr with state := Aeneas.Std.Array.set tr.state col (back1 val) }
    have hcell : ∀ c r, c < 27 → r < 1024 →
        traceCell tr' c r = if c = col.val ∧ r = row.val then val else traceCell tr c r := by
      intro c r hc' hr'
      by_cases hc24' : c < 24
      · unfold traceCell; simp only [hc24', ↓reduceDIte, tr']
        have hst : (Aeneas.Std.Array.set tr.state col (back1 val)).val[c]'(by rw [Array.property]; exact hc24') =
            (tr.state.val.set col.val (back1 val))[c]'(by rw [List.length_set, tr.state.property]; exact hc24') := by
          simp [Aeneas.Std.Array.set]
        rw [hst]
        by_cases hceq : c = col.val
        · subst hceq
          rw [List.getElem_set_self, hset1]
          by_cases hreq : r = row.val
          · subst hreq
            simp only [true_and, ↓reduceIte]
            rw [List.getElem?_set_self (by omega), Option.getD_some]
          · simp only [hreq, and_false, ↓reduceIte]
            rw [List.getElem?_set_ne (Ne.symm hreq)]
        · rw [List.getElem_set_ne (Ne.symm hceq)]
          simp [hceq]
      · unfold traceCell; simp only [hc24', hc', ↓reduceDIte, tr']
        have hne : c ≠ col.val := by omega
        simp [hne]
    refine ⟨tr', ?_, ?_, hcell⟩
    · simp only [hlt, ↓reduceIte]
      rw [hidx, bind_ok]
      change (do let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)) row; Result.ok { tr with state := tr.state.set col (back1 val) }) = Result.ok tr'
      rw [hmut, bind_ok]; rfl
    · refine ⟨fun c hc' => ?_, hwf.2.1, fun c r hc' hr' => ?_⟩
      · have hst : tr'.state.val[c]'(by rw [tr'.state.property]; exact hc') =
            (tr.state.val.set col.val (back1 val))[c]'(by rw [List.length_set, tr.state.property]; exact hc') := by
          simp [tr', Aeneas.Std.Array.set]
        rw [hst]
        by_cases hceq : c = col.val
        · subst hceq; rw [List.getElem_set_self, hset1, List.length_set, hlen]
        · rw [List.getElem_set_ne (Ne.symm hceq)]; exact hwf.1 c hc'
      · rw [hcell c r hc' hr']; split_ifs
        · exact hval
        · exact hwf.2.2 c r hc' hr'
  · have hc24 : ¬ col.val < 24 := by unfold STATE_COLS_24 at hlt; exact hlt
    let i := Usize.wrapping_sub col STATE_COLS_24
    have hi_val : i.val = col.val - 24 := by
      unfold i STATE_COLS_24
      rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
      have hsz : 27 < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow' 27 (by decide)
      have h24 : (24#usize).val = 24 := rfl
      rw [h24, show col.val + (2 ^ UScalarTy.Usize.numBits - 24) = (col.val - 24) + 2 ^ UScalarTy.Usize.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hi3 : i.val < 3 := by omega
    have hidx := array_index_mut_ok tr.aux i hi3
    have hlen : (tr.aux.val[i.val]'(by rw [tr.aux.property]; exact hi3)).val.length = 1024 :=
      hwf.2.1 i.val hi3
    obtain ⟨back1, hmut, hset1⟩ := vec_index_mut_ok
      (tr.aux.val[i.val]'(by rw [tr.aux.property]; exact hi3)) row (by omega)
    let tr' : Trace24 := { tr with aux := Aeneas.Std.Array.set tr.aux i (back1 val) }
    have hcell : ∀ c r, c < 27 → r < 1024 →
        traceCell tr' c r = if c = col.val ∧ r = row.val then val else traceCell tr c r := by
      intro c r hc' hr'
      by_cases hc24' : c < 24
      · unfold traceCell; simp only [hc24', ↓reduceDIte, tr']
        have hne : c ≠ col.val := by omega
        simp [hne]
      · unfold traceCell; simp only [hc24', hc', ↓reduceDIte, tr']
        have h3u : (3#usize).val = 3 := rfl
        have hst : (Aeneas.Std.Array.set tr.aux i (back1 val)).val[c - 24]'(by rw [Array.property]; omega) =
            (tr.aux.val.set i.val (back1 val))[c - 24]'(by rw [List.length_set, tr.aux.property]; omega) := by
          simp [Aeneas.Std.Array.set]
        rw [hst]
        by_cases hceq : c = col.val
        · subst hceq
          have hieq : col.val - 24 = i.val := hi_val.symm
          simp only [hieq, List.getElem_set_self, hset1]
          by_cases hreq : r = row.val
          · subst hreq
            simp only [true_and, ↓reduceIte]
            rw [List.getElem?_set_self (by omega), Option.getD_some]
          · simp only [hreq, and_false, ↓reduceIte]
            rw [List.getElem?_set_ne (Ne.symm hreq)]
        · have hine : i.val ≠ c - 24 := by omega
          rw [List.getElem_set_ne hine]
          simp [hceq]
    refine ⟨tr', ?_, ?_, hcell⟩
    · simp only [hlt, ↓reduceIte, bind_lift]
      change (do
        let (v1, back) ← Array.index_mut_usize tr.aux i
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
        Result.ok { tr with aux := back (back1 val) }) = Result.ok tr'
      rw [hidx, bind_ok]
      change (do
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr.aux.val[i.val]'(by rw [tr.aux.property]; exact hi3)) row
        Result.ok { tr with aux := tr.aux.set i (back1 val) }) = Result.ok tr'
      rw [hmut, bind_ok]; rfl
    · refine ⟨hwf.1, fun c hc' => ?_, fun c r hc' hr' => ?_⟩
      · have hst : tr'.aux.val[c]'(by rw [tr'.aux.property]; exact hc') =
            (tr.aux.val.set i.val (back1 val))[c]'(by rw [List.length_set, tr.aux.property]; exact hc') := by
          simp [tr', Aeneas.Std.Array.set]
        rw [hst]
        by_cases hceq : c = i.val
        · subst hceq; rw [List.getElem_set_self, hset1, List.length_set, hlen]
        · rw [List.getElem_set_ne (Ne.symm hceq)]; exact hwf.2.1 c hc'
      · rw [hcell c r hc' hr']; split_ifs
        · exact hval
        · exact hwf.2.2 c r hc' hr'

private theorem noise_col_loop_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (col : Usize) (hcol : col.val < 27)
    (s : Usize) (hs : s.val ≤ 1023)
    (tr : Trace24) (hwf : Trace24WF tr)
    (cnt : U64) (ms : List M) (cnt_end : ℕ)
    (hcnt_bound : cnt.val + 2 * (freeCountColBefore col.val 1023 - freeCountColBefore col.val s.val) + 2 < 2^64)
    (hseq : rustRunningSeq O seed (freeCountColBefore col.val 1023 - freeCountColBefore col.val s.val) cnt.val =
      some (ms, cnt_end)) :
    ∃ (tr' : Trace24) (cnt' : U64),
      apply_hiding_noise_24_loop0_loop0 inst { start := s, «end» := 1023#usize } tr hash seed cnt col =
        Result.ok (tr', cnt') ∧
      Trace24WF tr' ∧ cnt'.val = cnt_end ∧
      ∀ c r, c < 27 → r < 1024 →
        if c = col.val ∧ s.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true then
          absM31 (traceCell tr' c r) = ms[freeCountColBefore c r - freeCountColBefore c s.val]?.getD 0
        else
          traceCell tr' c r = traceCell tr c r := by
  generalize hrem : 1023 - s.val = rem
  induction rem generalizing s tr cnt ms with
  | zero =>
    have hs1023 : s.val = 1023 := by omega
    have hge : ¬ s.val < (1023#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    rw [hs1023, Nat.sub_self] at hseq
    simp only [rustRunningSeq, Option.some.injEq, Prod.mk.injEq] at hseq
    rcases hseq with ⟨rfl, rfl⟩
    refine ⟨tr, cnt, ?_, hwf, rfl, fun c r hc hr => ?_⟩
    · have hbody : apply_hiding_noise_24_loop0_loop0.body inst hash seed col
          { start := s, «end» := 1023#usize } tr cnt = Result.ok (ControlFlow.done (tr, cnt)) := by
        unfold apply_hiding_noise_24_loop0_loop0.body
        rw [range_next_ge' s 1023#usize hge, bind_ok]; rfl
      unfold apply_hiding_noise_24_loop0_loop0; rw [loop]; dsimp only; rw [hbody, bind_ok]
    · have hfalse : ¬ (c = col.val ∧ s.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true) := by omega
      simp [hfalse]
  | succ rem ih =>
    have hlt : s.val < (1023#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    have hlt1023 : s.val < 1023 := by omega
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt' s 1023#usize hlt (by decide)
    have hfree_eq := is_free_base_cell_24_refines s col hlt1023 hcol
    have hfc_succ := freeCountColBefore_succ col.val s.val
    have hfc_mono := freeCountColBefore_mono col.val (s.val + 1) 1023 (by omega)
    by_cases hfr : isFreeCell s.val col.val = true
    · have hcond : decide (27 - V2.ZK3.Concrete.width (s.val / 16) (s.val % 16) ≤ col.val) = true := by
        unfold isFreeCell at hfr; simp only [decide_eq_true_eq] at hfr; exact decide_eq_true hfr.2.2
      rw [hcond] at hfree_eq
      have hdiff : freeCountColBefore col.val 1023 - freeCountColBefore col.val s.val =
          (freeCountColBefore col.val 1023 - freeCountColBefore col.val s1.val) + 1 := by
        rw [hs1]; rw [hfc_succ, hfr] at hfc_mono ⊢; simp only [↓reduceIte] at hfc_mono ⊢; omega
      rw [hdiff, Nat.add_comm] at hseq
      obtain ⟨ms0, cnt1, ms_tail, hseq0, hseq_tail, hms_eq⟩ := rustRunningSeq_split O seed 1 _ cnt.val ms cnt_end hseq
      unfold rustRunningSeq at hseq0
      cases hst : rustRunningStep O seed cnt.val with
      | none => simp [hst] at hseq0
      | some p =>
        rcases p with ⟨m0, c1_nat⟩; rw [hst] at hseq0
        simp only [rustRunningSeq, Option.some.injEq, Prod.mk.injEq] at hseq0
        rcases hseq0 with ⟨rfl, rfl⟩
        obtain ⟨w, c1, hdraw, hcw, habsw, hc1_val⟩ :=
          draw_matches_rustRunningStep inst hash O hO seed cnt (by omega) m0 c1_nat hst
        obtain ⟨tr1, hwrite, hwf1, hcell1⟩ := trace_write_cell tr hwf col s hcol (by omega) w hcw
        have hc1_le : c1.val ≤ cnt.val + 2 := by
          unfold rustRunningStep at hst
          cases hf1 : firstBlockDraw O seed cnt.val with
          | some _ => rw [hf1] at hst; simp only [Option.some.injEq, Prod.mk.injEq] at hst; omega
          | none =>
            rw [hf1] at hst; dsimp only at hst
            cases hf2 : firstBlockDraw O seed (cnt.val + 1) with
            | none => simp [hf2] at hst
            | some _ => rw [hf2] at hst; simp only [Option.some.injEq, Prod.mk.injEq] at hst; omega
        rw [← hc1_val] at hseq_tail
        obtain ⟨tr', cnt', hloop, hwf', hcnt', hspec'⟩ :=
          ih s1 (by omega) tr1 hwf1 c1 ms_tail (by omega) hseq_tail (by omega)
        refine ⟨tr', cnt', ?_, hwf', hcnt', fun c r hc hr => ?_⟩
        · have hbody : apply_hiding_noise_24_loop0_loop0.body inst hash seed col
              { start := s, «end» := 1023#usize } tr cnt =
              Result.ok (ControlFlow.cont ({ start := s1, «end» := 1023#usize }, tr1, c1)) := by
            unfold apply_hiding_noise_24_loop0_loop0.body
            rw [hnext, bind_ok]
            change (do
              let b ← is_free_base_cell_24 s col
              if b then do
                let (v, counter1) ← apply_hiding_noise_24.draw inst hash seed cnt
                if col < STATE_COLS_24 then do
                  let (v1, back) ← Array.index_mut_usize tr.state col
                  let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 s
                  Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize),
                    { tr with state := back (back1 v) }, counter1))
                else do
                  let i ← lift (Usize.wrapping_sub col STATE_COLS_24)
                  let (v1, back) ← Array.index_mut_usize tr.aux i
                  let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 s
                  Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize),
                    { tr with aux := back (back1 v) }, counter1))
              else Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize),
                tr, cnt))) = _
            rw [hfree_eq, rbind_ok]; simp only [↓reduceIte]; rw [hdraw, rbind_ok]
            by_cases hlt24 : col < STATE_COLS_24
            · simp only [hlt24, ↓reduceIte] at hwrite ⊢
              have hc24 : col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
              have hidx := array_index_mut_ok tr.state col hc24
              have hlen : (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)).val.length = 1024 := hwf.1 col.val hc24
              obtain ⟨back1, hmut, _⟩ := vec_index_mut_ok (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)) s (by omega)
              rw [hidx, bind_ok] at hwrite
              change (do let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)) s; Result.ok { tr with state := tr.state.set col (back1 w) }) = Result.ok tr1 at hwrite
              rw [hmut, bind_ok] at hwrite; change Result.ok _ = Result.ok tr1 at hwrite; rw [Result.ok.injEq] at hwrite
              rw [hidx, rbind_ok]
              change (do let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)) s; Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), { tr with state := tr.state.set col (back1 w) }, c1))) = _
              rw [hmut, rbind_ok]; change Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), _, c1)) = _; rw [hwrite]
            · simp only [hlt24, ↓reduceIte, bind_lift, rbind_lift] at hwrite ⊢
              have hc24 : ¬ col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
              let idx_a := Usize.wrapping_sub col STATE_COLS_24
              have hi_val : idx_a.val = col.val - 24 := by
                unfold idx_a STATE_COLS_24; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
                have hsz : 27 < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow' 27 (by decide)
                have h24 : (24#usize).val = 24 := rfl
                rw [h24, show col.val + (2 ^ UScalarTy.Usize.numBits - 24) = (col.val - 24) + 2 ^ UScalarTy.Usize.numBits by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hi3 : idx_a.val < 3 := by omega
              have hidx := array_index_mut_ok tr.aux idx_a hi3
              have hlen : (tr.aux.val[idx_a.val]'(by rw [tr.aux.property]; exact hi3)).val.length = 1024 := hwf.2.1 idx_a.val hi3
              obtain ⟨back1, hmut, _⟩ := vec_index_mut_ok (tr.aux.val[idx_a.val]'(by rw [tr.aux.property]; exact hi3)) s (by omega)
              change (do let (v1, back) ← Array.index_mut_usize tr.aux idx_a; let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 s; Result.ok { tr with aux := back (back1 w) }) = Result.ok tr1 at hwrite
              rw [hidx, bind_ok] at hwrite
              change (do let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr.aux.val[idx_a.val]'(by rw [tr.aux.property]; exact hi3)) s; Result.ok { tr with aux := tr.aux.set idx_a (back1 w) }) = Result.ok tr1 at hwrite
              rw [hmut, bind_ok] at hwrite; change Result.ok _ = Result.ok tr1 at hwrite; rw [Result.ok.injEq] at hwrite
              change (do let (v1, back) ← Array.index_mut_usize tr.aux idx_a; let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 s; Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), { tr with aux := back (back1 w) }, c1))) = _
              rw [hidx, rbind_ok]
              change (do let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr.aux.val[idx_a.val]'(by rw [tr.aux.property]; exact hi3)) s; Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), { tr with aux := tr.aux.set idx_a (back1 w) }, c1))) = _
              rw [hmut, rbind_ok]; change Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), _, c1)) = _; rw [hwrite]
          unfold apply_hiding_noise_24_loop0_loop0 at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
        · have hsp := hspec' c r hc hr
          by_cases hcase : c = col.val ∧ s.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true
          · rw [ite_eq_left hcase]
            by_cases hrs : r = s.val
            · subst hrs
              have hnot : ¬ (c = col.val ∧ s1.val ≤ s.val ∧ s.val < 1023 ∧ isFreeCell s.val c = true) := by omega
              rw [ite_eq_right hnot] at hsp
              rw [hsp, hcell1 c s.val hc hr, ite_eq_left ⟨hcase.1, rfl⟩, habsw, hms_eq]
              simp
            · have hgt : s1.val ≤ r := by omega
              have hcase' : c = col.val ∧ s1.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true :=
                ⟨hcase.1, hgt, hcase.2.2.1, hcase.2.2.2⟩
              rw [ite_eq_left hcase'] at hsp
              rw [hsp, hms_eq]
              have hge_f : freeCountColBefore c s1.val ≤ freeCountColBefore c r :=
                freeCountColBefore_mono c s1.val r hgt
              have hdiff_r : freeCountColBefore c r - freeCountColBefore c s.val =
                  (freeCountColBefore c r - freeCountColBefore c s1.val) + 1 := by
                rw [hcase.1] at hge_f ⊢
                rw [hs1, hfc_succ, hfr] at hge_f ⊢; simp only [↓reduceIte] at hge_f ⊢; omega
              rw [hdiff_r]; simp
          · simp only [hcase, ↓reduceIte]
            have hcase' : ¬ (c = col.val ∧ s1.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true) := by
              intro h; exact hcase ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩
            simp only [hcase', ↓reduceIte] at hsp
            rw [hsp, hcell1 c r hc hr]
            have hne_pair : ¬ (c = col.val ∧ r = s.val) := by
              rintro ⟨rfl, rfl⟩; exact hcase ⟨rfl, le_rfl, hlt1023, hfr⟩
            simp [hne_pair]
    · have hcond : decide (27 - V2.ZK3.Concrete.width (s.val / 16) (s.val % 16) ≤ col.val) = false := by
        unfold isFreeCell at hfr; simp only [decide_eq_true_eq, not_and] at hfr
        exact decide_eq_false (hfr hlt1023 hcol)
      rw [hcond] at hfree_eq
      have hfc_eq : freeCountColBefore col.val s1.val = freeCountColBefore col.val s.val := by
        rw [hs1, hfc_succ]; simp [hfr]
      rw [← hfc_eq] at hseq hcnt_bound
      obtain ⟨tr', cnt', hloop, hwf', hcnt', hspec'⟩ :=
        ih s1 (by omega) tr hwf cnt ms hcnt_bound hseq (by omega)
      refine ⟨tr', cnt', ?_, hwf', hcnt', fun c r hc hr => ?_⟩
      · have hbody : apply_hiding_noise_24_loop0_loop0.body inst hash seed col
            { start := s, «end» := 1023#usize } tr cnt =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 1023#usize }, tr, cnt)) := by
          unfold apply_hiding_noise_24_loop0_loop0.body
          rw [hnext, bind_ok]
          change (do
            let b ← is_free_base_cell_24 s col
            if b then _ else Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), tr, cnt))) = _
          rw [hfree_eq, rbind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold apply_hiding_noise_24_loop0_loop0 at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
      · have hsp := hspec' c r hc hr
        have hiff : (c = col.val ∧ s.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true) ↔
            (c = col.val ∧ s1.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true) := by
          constructor
          · rintro ⟨rfl, hge, hlt', hf'⟩
            have hne : r ≠ s.val := fun heq => hfr (heq ▸ hf')
            exact ⟨rfl, by omega, hlt', hf'⟩
          · rintro ⟨rfl, hge, hlt', hf'⟩; exact ⟨rfl, by omega, hlt', hf'⟩
        by_cases hcase : c = col.val ∧ s.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true
        · have hcase' := hiff.mp hcase
          rw [ite_eq_left hcase]
          rw [ite_eq_left hcase'] at hsp
          rw [hsp, hcase.1, hfc_eq]
        · have hcase' : ¬ (c = col.val ∧ s1.val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true) :=
            mt hiff.mpr hcase
          rw [ite_eq_right hcase]
          rw [ite_eq_right hcase'] at hsp
          exact hsp

private theorem inactive_sum_loop_refines (tr : Trace24) (hwf : Trace24WF tr)
    (col : Usize) (hcol : col.val < 27) (s : Usize) (hs : s.val ≤ 1023)
    (acc : M31) (hacc_c : CanonM31 acc)
    (hacc_v : absM31 acc =
      ∑ r ∈ Finset.range s.val,
        if hr : r < 1024 then
          if inactiveNK (Payment.swapDigits ⟨r, hr⟩).val then absM31 (traceCell tr col.val r) else 0
        else 0) :
    ∃ sum_out : M31,
      apply_hiding_noise_24_loop0_loop1 { start := s, «end» := 1023#usize } tr col acc =
        Result.ok (tr, sum_out) ∧
      CanonM31 sum_out ∧
      absM31 sum_out =
        ∑ r ∈ Finset.range 1023,
          if hr : r < 1024 then
            if inactiveNK (Payment.swapDigits ⟨r, hr⟩).val then absM31 (traceCell tr col.val r) else 0
          else 0 := by
  generalize hrem : 1023 - s.val = rem
  induction rem generalizing s acc with
  | zero =>
    have hs1023 : s.val = 1023 := by omega
    have hge : ¬ s.val < (1023#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    refine ⟨acc, ?_, hacc_c, hs1023 ▸ hacc_v⟩
    have hbody : apply_hiding_noise_24_loop0_loop1.body tr col { start := s, «end» := 1023#usize } acc =
        Result.ok (ControlFlow.done (tr, acc)) := by
      unfold apply_hiding_noise_24_loop0_loop1.body
      rw [range_next_ge' s 1023#usize hge, bind_ok]; rfl
    unfold apply_hiding_noise_24_loop0_loop1; rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < (1023#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    have hs1024 : s.val < 1024 := by omega
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt' s 1023#usize hlt (by decide)
    obtain ⟨i1, hi1_rd, hinact_eq⟩ := logical_row_inactive_mask s hs1024
    have hread : (if col < STATE_COLS_24 then do
          let v1 ← Array.index_usize tr.state col
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v1 s
        else do
          let i6 ← lift (Usize.wrapping_sub col STATE_COLS_24)
          let v1 ← Array.index_usize tr.aux i6
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v1 s) =
        Result.ok (traceCell tr col.val s.val) := by
      by_cases hlt24 : col < STATE_COLS_24
      · have hc24 : col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
        have hlen := hwf.1 col.val hc24
        simp only [hlt24, ↓reduceIte]
        rw [array_index_ok tr.state col hc24, bind_ok, vec_index_ok _ s (by omega)]
        congr 1; unfold traceCell; simp only [hc24, ↓reduceDIte]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      · have hc24 : ¬ col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
        let i6 := Usize.wrapping_sub col STATE_COLS_24
        have hi6_val : i6.val = col.val - 24 := by
          unfold i6 STATE_COLS_24; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
          have hsz : 27 < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow' 27 (by decide)
          have h24 : (24#usize).val = 24 := rfl
          rw [h24, show col.val + (2 ^ UScalarTy.Usize.numBits - 24) = (col.val - 24) + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hi3 : i6.val < 3 := by omega
        have hlen := hwf.2.1 i6.val hi3
        simp only [hlt24, ↓reduceIte, bind_lift]
        change (do let v1 ← Array.index_usize tr.aux i6; alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v1 s) = _
        rw [array_index_ok tr.aux i6 hi3, rbind_ok, vec_index_ok _ s (by omega)]
        congr 1; unfold traceCell
        simp only [hc24, hcol, ↓reduceDIte]
        have h3u : (3#usize).val = 3 := rfl
        have heq_v : tr.aux.val[i6.val]'(by rw [tr.aux.property]; exact hi3) =
            tr.aux.val[col.val - 24]'(by rw [tr.aux.property]; omega) := by simp [hi6_val]
        rw [← heq_v, List.getElem?_eq_getElem (by omega), Option.getD_some]
    by_cases hin : inactiveNK (Payment.swapDigits ⟨s.val, hs1024⟩).val = true
    · have hmask0 : (i1 &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) = 0#u16 :=
        of_decide_eq_true (hinact_eq.trans hin)
      obtain ⟨acc1, hadd, hacc1_c, hacc1_v⟩ := m31_add_refines acc (traceCell tr col.val s.val) hacc_c (hwf.2.2 col.val s.val hcol hs1024)
      have hacc1_sum : absM31 acc1 =
          ∑ r ∈ Finset.range s1.val,
            if hr : r < 1024 then
              if inactiveNK (Payment.swapDigits ⟨r, hr⟩).val then absM31 (traceCell tr col.val r) else 0
            else 0 := by
        rw [hs1, Finset.sum_range_succ, hacc1_v, hacc_v, dite_eq_left hs1024, ite_eq_left hin]
      obtain ⟨sum_out, hloop, hsum_c, hsum_v⟩ := ih s1 (by omega) acc1 hacc1_c hacc1_sum (by omega)
      refine ⟨sum_out, ?_, hsum_c, hsum_v⟩
      have hbody : apply_hiding_noise_24_loop0_loop1.body tr col { start := s, «end» := 1023#usize } acc =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 1023#usize }, acc1)) := by
        unfold apply_hiding_noise_24_loop0_loop1.body
        rw [hnext, bind_ok]
        change (do
          let i ← lift (Usize.wrapping_shr s 4#u32)
          let i1' ← Array.index_usize ACTIVE_ROW_MASKS_24 i
          let i2 ← lift (s &&& 15#usize)
          let i3 ← lift (UScalar.cast .U32 i2)
          let i4 ← lift (U16.wrapping_shl 1#u16 i3)
          let i5 ← lift (i1' &&& i4)
          if i5 = 0#u16 then do
            let v ← (if col < STATE_COLS_24 then do
                let v1 ← Array.index_usize tr.state col
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v1 s
              else do
                let i6 ← lift (Usize.wrapping_sub col STATE_COLS_24)
                let v1 ← Array.index_usize tr.aux i6
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v1 s)
            let inactive_sum1 ← M31.add acc v
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), inactive_sum1))
          else Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), acc))) = _
        rw [rbind_lift, hi1_rd, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift]
        simp only [hmask0, ↓reduceIte]
        rw [hread, rbind_ok, hadd, rbind_ok]
      unfold apply_hiding_noise_24_loop0_loop1 at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
    · have hmask_ne : (i1 &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) ≠ 0#u16 :=
        of_decide_eq_false (hinact_eq.trans (Bool.eq_false_iff.mpr hin))
      have hacc_sum' : absM31 acc =
          ∑ r ∈ Finset.range s1.val,
            if hr : r < 1024 then
              if inactiveNK (Payment.swapDigits ⟨r, hr⟩).val then absM31 (traceCell tr col.val r) else 0
            else 0 := by
        rw [hs1, Finset.sum_range_succ, hacc_v, dite_eq_left hs1024, ite_eq_right hin, add_zero]
      obtain ⟨sum_out, hloop, hsum_c, hsum_v⟩ := ih s1 (by omega) acc hacc_c hacc_sum' (by omega)
      refine ⟨sum_out, ?_, hsum_c, hsum_v⟩
      have hbody : apply_hiding_noise_24_loop0_loop1.body tr col { start := s, «end» := 1023#usize } acc =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 1023#usize }, acc)) := by
        unfold apply_hiding_noise_24_loop0_loop1.body
        rw [hnext, bind_ok]
        change (do
          let i ← lift (Usize.wrapping_shr s 4#u32)
          let i1' ← Array.index_usize ACTIVE_ROW_MASKS_24 i
          let i2 ← lift (s &&& 15#usize)
          let i3 ← lift (UScalar.cast .U32 i2)
          let i4 ← lift (U16.wrapping_shl 1#u16 i3)
          let i5 ← lift (i1' &&& i4)
          if i5 = 0#u16 then _
          else Result.ok (ControlFlow.cont (({ start := s1, «end» := 1023#usize } : core.ops.range.Range Usize), acc))) = _
        rw [rbind_lift, hi1_rd, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift]
        simp only [hmask_ne, ↓reduceIte]
      unfold apply_hiding_noise_24_loop0_loop1 at hloop ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop

private theorem noise_outer_loop_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (s : Usize) (hs : s.val ≤ 27)
    (tr : Trace24) (hwf : Trace24WF tr)
    (cnt : U64) (ms : List M) (cnt_end : ℕ)
    (hcnt_bound : cnt.val + 2 * (freeCountBeforeCol 27 - freeCountBeforeCol s.val) + 2 < 2^64)
    (hseq : rustRunningSeq O seed (freeCountBeforeCol 27 - freeCountBeforeCol s.val) cnt.val =
      some (ms, cnt_end)) :
    ∃ tr' : Trace24,
      apply_hiding_noise_24_loop0 inst { start := s, «end» := 27#usize } tr hash seed cnt =
        Result.ok tr' ∧
      Trace24WF tr' ∧
      (∀ c r, c < 27 → r < 1023 →
        if s.val ≤ c ∧ isFreeCell r c = true then
          absM31 (traceCell tr' c r) = ms[freeCellIndex c r - freeCountBeforeCol s.val]?.getD 0
        else
          traceCell tr' c r = traceCell tr c r) ∧
      (∀ c, s.val ≤ c → c < 27 →
        absM31 (traceCell tr' c 1023) =
          -(∑ r ∈ Finset.range 1023,
            if hr : r < 1024 then
              if inactiveNK (Payment.swapDigits ⟨r, hr⟩).val then absM31 (traceCell tr' c r) else 0
            else 0)) ∧
      (∀ c, c < s.val → traceCell tr' c 1023 = traceCell tr c 1023) := by
  generalize hrem : 27 - s.val = rem
  induction rem generalizing s tr cnt ms with
  | zero =>
    have hs27 : s.val = 27 := by omega
    have hge : ¬ s.val < (27#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    refine ⟨tr, ?_, hwf, fun c r hc hr => by simp [show ¬ (s.val ≤ c ∧ isFreeCell r c = true) by omega],
      fun c hge' hc => by omega, fun _ _ => rfl⟩
    have hbody : apply_hiding_noise_24_loop0.body inst hash seed { start := s, «end» := 27#usize } tr cnt =
        Result.ok (ControlFlow.done tr) := by
      unfold apply_hiding_noise_24_loop0.body
      rw [range_next_ge' s 27#usize hge, bind_ok]; rfl
    unfold apply_hiding_noise_24_loop0; rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < (27#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    have hlt27 : s.val < 27 := by omega
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt' s 27#usize hlt (by decide)
    have hfc_succ := freeCountBeforeCol_succ s.val
    have hfc_mono := freeCountBeforeCol_mono (s.val + 1) 27 (by omega)
    have hdiff : freeCountBeforeCol 27 - freeCountBeforeCol s.val =
        freeCountColBefore s.val 1023 + (freeCountBeforeCol 27 - freeCountBeforeCol s1.val) := by
      rw [hs1, hfc_succ]; omega
    rw [hdiff] at hseq
    obtain ⟨ms_col, cnt1_nat, ms_rest, hseq_col, hseq_rest, hms_eq⟩ :=
      rustRunningSeq_split O seed (freeCountColBefore s.val 1023) _ cnt.val ms cnt_end hseq
    obtain ⟨hms_col_len, _, hcnt1_le⟩ := rustRunningSeq_length O seed _ cnt.val ms_col cnt1_nat hseq_col
    have hcol0 : freeCountColBefore s.val 0 = 0 := rfl
    obtain ⟨tr1, cnt1, hloop0, hwf1, hcnt1_val, hspec1⟩ :=
      noise_col_loop_refines inst hash O hO seed s hlt27 0#usize (by decide) tr hwf cnt ms_col cnt1_nat
        (by rw [show (0#usize).val = 0 from rfl, hcol0, Nat.sub_zero]; omega)
        (by rw [show (0#usize).val = 0 from rfl, hcol0, Nat.sub_zero]; exact hseq_col)
    have hzero_c : CanonM31 M31.ZERO := by unfold CanonM31 M31.ZERO; decide
    have hzero_v : absM31 M31.ZERO = 0 := by unfold absM31 M31.ZERO; rfl
    obtain ⟨inact_sum, hloop1, hin_c, hin_v⟩ :=
      inactive_sum_loop_refines tr1 hwf1 s hlt27 0#usize (by decide) M31.ZERO hzero_c
        (by rw [hzero_v]; simp)
    obtain ⟨bal, hbal_eq, hbal_c, hbal_v⟩ := m31_sub_refines M31.ZERO inact_sum hzero_c hin_c
    obtain ⟨tr2, hwrite, hwf2, hcell2⟩ := trace_write_cell tr1 hwf1 s 1023#usize hlt27 (by decide) bal hbal_c
    rw [← hcnt1_val] at hseq_rest
    obtain ⟨tr', hloop_rest, hwf', hspec_rest, hbal_rest, hprev_bal⟩ :=
      ih s1 (by omega) tr2 hwf2 cnt1 ms_rest (by omega) hseq_rest (by omega)
    refine ⟨tr', ?_, hwf', ?_, ?_, ?_⟩
    · have hbody : apply_hiding_noise_24_loop0.body inst hash seed { start := s, «end» := 27#usize } tr cnt =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 27#usize }, tr2, cnt1)) := by
        unfold apply_hiding_noise_24_loop0.body
        rw [hnext, bind_ok]
        change (do
          let i ← lift (Usize.wrapping_sub TRACE_ROWS_24 1#usize)
          let (trace1, counter1) ← apply_hiding_noise_24_loop0_loop0 inst { start := 0#usize, «end» := i } tr hash seed cnt s
          let i1 ← lift (Usize.wrapping_sub TRACE_ROWS_24 1#usize)
          let (trace2, inactive_sum) ← apply_hiding_noise_24_loop0_loop1 { start := 0#usize, «end» := i1 } trace1 s M31.ZERO
          let balance ← M31.sub M31.ZERO inactive_sum
          if s < STATE_COLS_24 then do
            let (v, back) ← Array.index_mut_usize trace2.state s
            let i2 ← lift (Usize.wrapping_sub TRACE_ROWS_24 1#usize)
            let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v i2
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize),
              { trace2 with state := back (back1 balance) }, counter1))
          else do
            let i2 ← lift (Usize.wrapping_sub s STATE_COLS_24)
            let (v, back) ← Array.index_mut_usize trace2.aux i2
            let i3 ← lift (Usize.wrapping_sub TRACE_ROWS_24 1#usize)
            let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v i3
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize),
              { trace2 with aux := back (back1 balance) }, counter1))) = _
        rw [trace_rows_sub_one, rbind_lift, hloop0, rbind_ok]
        change (do
          let i1 ← lift 1023#usize
          let (trace2, inactive_sum) ← apply_hiding_noise_24_loop0_loop1 { start := 0#usize, «end» := i1 } tr1 s M31.ZERO
          let balance ← M31.sub M31.ZERO inactive_sum
          if s < STATE_COLS_24 then do
            let (v, back) ← Array.index_mut_usize trace2.state s
            let i2 ← lift 1023#usize
            let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v i2
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize),
              { trace2 with state := back (back1 balance) }, cnt1))
          else do
            let i2 ← lift (Usize.wrapping_sub s STATE_COLS_24)
            let (v, back) ← Array.index_mut_usize trace2.aux i2
            let i3 ← lift 1023#usize
            let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v i3
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize),
              { trace2 with aux := back (back1 balance) }, cnt1))) = _
        rw [rbind_lift, hloop1, rbind_ok]
        change (do
          let balance ← M31.sub M31.ZERO inact_sum
          if s < STATE_COLS_24 then do
            let (v, back) ← Array.index_mut_usize tr1.state s
            let i2 ← lift 1023#usize
            let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v i2
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize),
              { tr1 with state := back (back1 balance) }, cnt1))
          else do
            let i2 ← lift (Usize.wrapping_sub s STATE_COLS_24)
            let (v, back) ← Array.index_mut_usize tr1.aux i2
            let i3 ← lift 1023#usize
            let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v i3
            Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize),
              { tr1 with aux := back (back1 balance) }, cnt1))) = _
        rw [hbal_eq, rbind_ok]
        have h1023_val : (1023#usize).val = 1023 := rfl
        by_cases hlt24 : s < STATE_COLS_24
        · simp only [hlt24, ↓reduceIte] at hwrite ⊢
          have hc24 : s.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
          have hidx := array_index_mut_ok tr1.state s hc24
          have hlen := hwf1.1 s.val hc24
          obtain ⟨back1, hmut, _⟩ := vec_index_mut_ok (tr1.state.val[s.val]'(by rw [tr1.state.property]; exact hc24)) 1023#usize (by rw [hlen, h1023_val]; decide)
          rw [hidx, bind_ok] at hwrite
          change (do let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr1.state.val[s.val]'(by rw [tr1.state.property]; exact hc24)) 1023#usize; Result.ok { tr1 with state := tr1.state.set s (back1 bal) }) = Result.ok tr2 at hwrite
          rw [hmut, bind_ok] at hwrite; change Result.ok _ = Result.ok tr2 at hwrite; rw [Result.ok.injEq] at hwrite
          rw [hidx, rbind_ok]
          change (do let i2 ← lift 1023#usize; let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr1.state.val[s.val]'(by rw [tr1.state.property]; exact hc24)) i2; Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize), { tr1 with state := tr1.state.set s (back1 bal) }, cnt1))) = _
          rw [rbind_lift, hmut, rbind_ok]; change Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize), _, cnt1)) = _; rw [hwrite]
        · simp only [hlt24, ↓reduceIte, bind_lift, rbind_lift] at hwrite ⊢
          have hc24 : ¬ s.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
          let idx_a := Usize.wrapping_sub s STATE_COLS_24
          have hi_val : idx_a.val = s.val - 24 := by
            unfold idx_a STATE_COLS_24; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
            have hsz : 27 < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow' 27 (by decide)
            have h24 : (24#usize).val = 24 := rfl
            rw [h24, show s.val + (2 ^ UScalarTy.Usize.numBits - 24) = (s.val - 24) + 2 ^ UScalarTy.Usize.numBits by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hi3 : idx_a.val < 3 := by omega
          have hidx := array_index_mut_ok tr1.aux idx_a hi3
          have hlen := hwf1.2.1 idx_a.val hi3
          obtain ⟨back1, hmut, _⟩ := vec_index_mut_ok (tr1.aux.val[idx_a.val]'(by rw [tr1.aux.property]; exact hi3)) 1023#usize (by rw [hlen, h1023_val]; decide)
          change (do let (v1, back) ← Array.index_mut_usize tr1.aux idx_a; let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 1023#usize; Result.ok { tr1 with aux := back (back1 bal) }) = Result.ok tr2 at hwrite
          rw [hidx, bind_ok] at hwrite
          change (do let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr1.aux.val[idx_a.val]'(by rw [tr1.aux.property]; exact hi3)) 1023#usize; Result.ok { tr1 with aux := tr1.aux.set idx_a (back1 bal) }) = Result.ok tr2 at hwrite
          rw [hmut, bind_ok] at hwrite; change Result.ok _ = Result.ok tr2 at hwrite; rw [Result.ok.injEq] at hwrite
          change (do let (v1, back) ← Array.index_mut_usize tr1.aux idx_a; let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 1023#usize; Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize), { tr1 with aux := back (back1 bal) }, cnt1))) = _
          rw [hidx, rbind_ok]
          change (do let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) (tr1.aux.val[idx_a.val]'(by rw [tr1.aux.property]; exact hi3)) 1023#usize; Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize), { tr1 with aux := tr1.aux.set idx_a (back1 bal) }, cnt1))) = _
          rw [hmut, rbind_ok]; change Result.ok (ControlFlow.cont (({ start := s1, «end» := 27#usize } : core.ops.range.Range Usize), _, cnt1)) = _; rw [hwrite]
      unfold apply_hiding_noise_24_loop0 at hloop_rest ⊢; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop_rest
    · intro c r hc hr
      have hsr := hspec_rest c r hc hr
      by_cases hcs : s.val ≤ c ∧ isFreeCell r c = true
      · rw [ite_eq_left hcs]
        by_cases hceq : c = s.val
        · subst hceq
          have hnot : ¬ (s1.val ≤ s.val ∧ isFreeCell r s.val = true) := by omega
          rw [ite_eq_right hnot] at hsr
          have hne1023 : ¬ (s.val = s.val ∧ r = (1023#usize).val) := by
            rintro ⟨_, hr'⟩; change r = 1023 at hr'; omega
          rw [hsr, hcell2 s.val r hc (by omega), ite_eq_right hne1023]
          have hsp1 := hspec1 s.val r hc (by omega)
          rw [ite_eq_left ⟨rfl, Nat.zero_le _, hr, hcs.2⟩] at hsp1
          rw [hsp1, hms_eq]
          have hlt_col : freeCountColBefore s.val r < ms_col.length := by
            rw [hms_col_len]
            have hle := freeCountColBefore_mono s.val (r + 1) 1023 (by omega)
            rw [freeCountColBefore_succ, hcs.2] at hle; simp at hle; omega
          have hidx_eq : freeCellIndex s.val r - freeCountBeforeCol s.val = freeCountColBefore s.val r := by
            unfold freeCellIndex; omega
          rw [hidx_eq, List.getElem?_append_left hlt_col]
          rfl
        · have hgt : s1.val ≤ c := by omega
          rw [ite_eq_left ⟨hgt, hcs.2⟩] at hsr
          rw [hsr, hms_eq]
          have hge_f : freeCountBeforeCol s1.val ≤ freeCellIndex c r := by
            unfold freeCellIndex; have := freeCountBeforeCol_mono s1.val c hgt; omega
          have hstep_fc : freeCountBeforeCol s1.val = freeCountBeforeCol s.val + freeCountColBefore s.val 1023 := by
            rw [hs1, freeCountBeforeCol_succ]
          have hge_len : ms_col.length ≤ freeCellIndex c r - freeCountBeforeCol s.val := by
            rw [hms_col_len]; omega
          rw [List.getElem?_append_right hge_len]
          congr 2; rw [hms_col_len]; omega
      · simp only [hcs, ↓reduceIte]
        have hnot : ¬ (s1.val ≤ c ∧ isFreeCell r c = true) := by intro h; exact hcs ⟨by omega, h.2⟩
        simp only [hnot, ↓reduceIte] at hsr
        have hne1023 : ¬ (c = s.val ∧ r = (1023#usize).val) := by
          rintro ⟨_, hr'⟩; change r = 1023 at hr'; omega
        rw [hsr, hcell2 c r hc (by omega), ite_eq_right hne1023]
        have hsp1 := hspec1 c r hc (by omega)
        have hnot1 : ¬ (c = s.val ∧ (0#usize).val ≤ r ∧ r < 1023 ∧ isFreeCell r c = true) := by
          rintro ⟨rfl, _, _, hf⟩; exact hcs ⟨le_rfl, hf⟩
        simp only [hnot1, ↓reduceIte] at hsp1
        exact hsp1
    · intro c hge hc
      by_cases hceq : c = s.val
      · subst hceq
        have h1023u : (1023#usize).val = 1023 := rfl
        rw [hprev_bal s.val (by omega), hcell2 s.val 1023 hc (by decide), ite_eq_left ⟨rfl, h1023u.symm⟩,
            hbal_v, hzero_v, zero_sub, hin_v]
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro r hr
        have hr1023 : r < 1023 := Finset.mem_range.mp hr
        have hr1024 : r < 1024 := by omega
        simp only [hr1024, ↓reduceDIte]
        have hsr := hspec_rest s.val r hc hr1023
        rw [ite_eq_right (by intro h; omega)] at hsr
        have hne1023 : ¬ (s.val = s.val ∧ r = (1023#usize).val) := by
          rintro ⟨_, hr'⟩; change r = 1023 at hr'; omega
        by_cases hin : inactiveNK (Payment.swapDigits ⟨r, hr1024⟩).val = true
        · rw [ite_eq_left hin, ite_eq_left hin, hsr, hcell2 s.val r hc hr1024, ite_eq_right hne1023]
        · rw [ite_eq_right hin, ite_eq_right hin]
      · exact hbal_rest c (by omega) hc
    · intro c hclt
      rw [hprev_bal c (by omega), hcell2 c 1023 (by omega) (by decide), ite_eq_right (by rintro ⟨hc', _⟩; omega)]
      have hsp1 := hspec1 c 1023 (by omega) (by decide)
      simp only [show ¬ (c = s.val ∧ (0#usize).val ≤ 1023 ∧ 1023 < 1023 ∧ isFreeCell 1023 c = true) by omega, ↓reduceIte] at hsp1
      exact hsp1

/-- **Headline A2 outer-loop refinement (`apply_hiding_noise_24`)**:
Whenever the two-block running-counter stepper `rustRunningSeq O seed 8246 0` returns
`some (ms, cnt_end)` (which holds with probability `≥ 1 - 8246 / 2^496`, and guarantees
`cnt_end ≤ 16492`), `apply_hiding_noise_24` in `AspisV2Prover/Funs.lean` (`4dced9af`):
1. succeeds with `Result.ok tr'` and preserves `Trace24WF tr'`;
2. leaves every constrained cell `(c, r)` (`r < 1023`, `¬ isFreeCell r c`) unchanged;
3. writes `ms[freeCellIndex c r]` to every one of the `8,246` free cells `(c, r)`;
4. sets row `1023` of every column `c < 27` to `- ∑_{r < 1023, inactive(swapDigits r)} tr'[c, r]`,
   so the inactive-row sum over all `1,024` rows vanishes in every column `c < 27`. -/
theorem apply_hiding_noise_24_full_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (tr : Trace24) (hwf : Trace24WF tr)
    (ms : List M) (cnt_end : ℕ)
    (hseq : rustRunningSeq O seed 8246 0 = some (ms, cnt_end)) :
    ∃ tr' : Trace24,
      apply_hiding_noise_24 inst tr hash seed = Result.ok tr' ∧
      Trace24WF tr' ∧
      (∀ c r, c < 27 → r < 1023 →
        if isFreeCell r c = true then
          absM31 (traceCell tr' c r) = ms[freeCellIndex c r]?.getD 0
        else
          traceCell tr' c r = traceCell tr c r) ∧
      (∀ c, c < 27 →
        absM31 (traceCell tr' c 1023) =
          -(∑ r ∈ Finset.range 1023,
            if hr : r < 1024 then
              if inactiveNK (Payment.swapDigits ⟨r, hr⟩).val then absM31 (traceCell tr' c r) else 0
            else 0)) ∧
      (∀ c, c < 27 →
        (∑ r : Fin 1024,
          if inactiveNK (Payment.swapDigits r).val then absM31 (traceCell tr' c r.val) else 0) = 0) := by
  have h0 : freeCountBeforeCol 0 = 0 := rfl
  obtain ⟨tr', hloop, hwf', hcells, hbal, _⟩ :=
    noise_outer_loop_refines inst hash O hO seed 0#usize (by decide) tr hwf 0#u64 ms cnt_end
      (by rw [freeCount_total_8246, show (0#usize).val = 0 from rfl, h0]; decide)
      (by rw [freeCount_total_8246, show (0#usize).val = 0 from rfl, h0, Nat.sub_zero]; exact hseq)
  refine ⟨tr', ?_, hwf', ?_, fun c hc => hbal c (Nat.zero_le _) hc, fun c hc => ?_⟩
  · unfold apply_hiding_noise_24; rw [base_cols_24_ok, bind_ok]; exact hloop
  · intro c r hc hr
    have h := hcells c r hc hr
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_le, true_and, h0, Nat.sub_zero] at h
    exact h
  · rw [Fin.sum_univ_castSucc]
    have h1023_sw : Payment.swapDigits (Fin.last 1023) = ⟨1023, by decide⟩ := by
      apply Fin.ext; decide
    have h1023_in : inactiveNK 1023 = true := lastInactive_pin5
    rw [h1023_sw, h1023_in, ite_eq_left rfl]
    have hsum_eq : (∑ x : Fin 1023,
        if inactiveNK (Payment.swapDigits x.castSucc).val = true then
          absM31 (traceCell tr' c x.castSucc.val) else 0) =
        ∑ r ∈ Finset.range 1023,
          if hr : r < 1024 then
            if inactiveNK (Payment.swapDigits ⟨r, hr⟩).val = true then
              absM31 (traceCell tr' c r) else 0
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun r =>
        if hr : r < 1024 then
          if inactiveNK (Payment.swapDigits ⟨r, hr⟩).val = true then
            absM31 (traceCell tr' c r) else 0
        else 0) 1023]
      apply Finset.sum_congr rfl; intro x _
      have hx : x.val < 1024 := by omega
      simp only [hx, ↓reduceDIte]; rfl
    rw [hsum_eq, Fin.val_last, hbal c (Nat.zero_le _) hc, add_neg_cancel]

/-- Exact cell-by-cell equality between `apply_hiding_noise_24` and `t + freeMapNK x`
when the unnoised input trace `tr` embeds a witness `t : IOP.Witness M` whose free cells are
zero and whose inactive rows sum to zero (`observe inactive t = 0`). -/
private theorem sum_filter_bij {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (p : α → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (f : α → γ) (g : β → γ)
    (i : (a : α) → p a → β)
    (hi : ∀ a ha, q (i a ha))
    (hinj : ∀ a1 ha1 a2 ha2, i a1 ha1 = i a2 ha2 → a1 = a2)
    (hsurj : ∀ b, q b → ∃ a ha, i a ha = b)
    (hfg : ∀ a ha, f a = g (i a ha)) :
    (∑ a : α, if p a then f a else 0) = (∑ b : β, if q b then g b else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a ha => i a (Finset.mem_filter.mp ha).2) ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi a (Finset.mem_filter.mp ha).2⟩
  · intro a1 ha1 a2 ha2 heq; exact hinj a1 (Finset.mem_filter.mp ha1).2 a2 (Finset.mem_filter.mp ha2).2 heq
  · intro b hb; obtain ⟨a, ha, heq⟩ := hsurj b (Finset.mem_filter.mp hb).2
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, heq⟩
  · intro a ha; exact hfg a (Finset.mem_filter.mp ha).2

theorem apply_hiding_noise_24_eq_freeMap {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (tr : Trace24) (hwf : Trace24WF tr)
    (t : IOP.Witness M)
    (ht : ∀ (c : Fin 27) (r : Fin 1024),
      absM31 (traceCell tr c.val r.val) = t c (Payment.perm (Payment.number.symm r)))
    (hfree0 : ∀ c r, c < 27 → r < 1023 → isFreeCell r c = true → absM31 (traceCell tr c r) = 0)
    (hbal_in : ∀ c : Fin 27,
      (∑ r : Fin 1024,
        if inactiveNK (Payment.swapDigits r).val then absM31 (traceCell tr c.val r.val) else 0) = 0)
    (ms : List M) (cnt_end : ℕ)
    (hseq : rustRunningSeq O seed 8246 0 = some (ms, cnt_end)) :
    let x : V2.ZK.V M 8246 := fun j => ms[(rustToModelOrder.symm j).val]?.getD 0
    ∃ tr' : Trace24,
      apply_hiding_noise_24 inst tr hash seed = Result.ok tr' ∧
      Trace24WF tr' ∧
      ∀ (c : Fin 27) (r : Fin 1024),
        absM31 (traceCell tr' c.val r.val) =
          (t + freeMapNK x) c (Payment.perm (Payment.number.symm r)) := by
  intro x
  obtain ⟨tr', hrun, hwf', hcells, hbal, hsum0⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO seed tr hwf ms cnt_end hseq
  refine ⟨tr', hrun, hwf', fun c r => ?_⟩
  have hfm_eval : ∀ (c : Fin 27) (r : Fin 1024),
      freeMapNK x c (Payment.perm (Payment.number.symm r)) =
        if hr : r.val < 1023 then
          if hf : isFreeCell r.val c.val = true then ms[freeCellIndex c.val r.val]?.getD 0 else 0
        else
          -(∑ r0 : Fin 1023,
            if inactiveNK (Payment.swapDigits r0.castSucc).val = true ∧ isFreeCell r0.val c.val = true then
              ms[freeCellIndex c.val r0.val]?.getD 0
            else 0) := by
    intro c0 r0
    -- Compute `freeMap x` directly from `dirNK`!
    rw [freeMapNK, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hr0 : r0.val < 1023
    · rw [dite_eq_left hr0]
      have hne1023 : Payment.perm (Payment.number.symm r0) ≠ Payment.number.symm (1023 : Fin 1024) := by
        intro h
        have hsw : Payment.swapDigits r0 = (1023 : Fin 1024) :=
          Payment.number.symm.injective (by simpa [Payment.perm] using h)
        have : r0 = (1023 : Fin 1024) := by
          have := congrArg Payment.swapDigits hsw
          rw [Payment.involution, show Payment.swapDigits (1023 : Fin 1024) = 1023 by apply Fin.ext; decide] at this
          exact this
        exact (Nat.ne_of_lt hr0) (congrArg Fin.val this)
      have hterm (u : V2.ZK3.Concrete.Free) :
          x (V2.ZK3.Concrete.source u) * dirNK u c0 (Payment.perm (Payment.number.symm r0)) =
            if V2.ZK3.Concrete.col u = c0 ∧ finProdFinEquiv u.1 = r0 then x (V2.ZK3.Concrete.source u) else 0 := by
        unfold dirNK V2.ZK3.Concrete.unit
        simp only [Pi.sub_apply]
        have hu2 : (if inactiveNK (V2.ZK3.Concrete.coeff u) = true then
            Pi.single (V2.ZK3.Concrete.col u) (Pi.single (Payment.number.symm 1023) (1 : M)) else (0 : IOP.Witness M)) c0
              (Payment.perm (Payment.number.symm r0)) = 0 := by
          split_ifs
          · by_cases hc : c0 = V2.ZK3.Concrete.col u
            · subst hc; rw [Pi.single_eq_same, Pi.single_eq_of_ne hne1023]
            · rw [Pi.single_eq_of_ne hc]; rfl
          · rfl
        rw [hu2, sub_zero]
        by_cases hcu : V2.ZK3.Concrete.col u = c0
        · rw [hcu, Pi.single_eq_same]
          have hrow_iff : Payment.perm (Payment.number.symm r0) = Payment.number.symm (V2.ZK3.Concrete.coeff u) ↔
              finProdFinEquiv u.1 = r0 := by
            constructor
            · intro h
              have hsw : Payment.swapDigits r0 = V2.ZK3.Concrete.coeff u :=
                Payment.number.symm.injective (by simpa [Payment.perm] using h)
              have := congrArg Payment.swapDigits hsw
              rw [Payment.involution, V2.ZK3.Concrete.coeff, Payment.involution] at this
              exact this.symm
            · intro h; rw [← h]; simp [V2.ZK3.Concrete.coeff, Payment.perm]
          by_cases hru : finProdFinEquiv u.1 = r0
          · rw [ite_eq_left ⟨rfl, hru⟩, hrow_iff.mpr hru, Pi.single_eq_same, mul_one]
          · rw [ite_eq_right (by simp [hru]), Pi.single_eq_of_ne (mt hrow_iff.mp hru), mul_zero]
        · rw [ite_eq_right (by simp [hcu]), Pi.single_eq_of_ne (Ne.symm hcu)]; simp
      simp_rw [hterm]
      by_cases hf : isFreeCell r0.val c0.val = true
      · rw [dite_eq_left hf]
        unfold isFreeCell at hf; simp only [decide_eq_true_eq] at hf
        let blk : Fin 64 := ⟨r0.val / 16, by omega⟩
        let loc : Fin 16 := ⟨r0.val % 16, by omega⟩
        let off : Fin (V2.ZK3.Concrete.width blk.val loc.val) :=
          ⟨c0.val - (27 - V2.ZK3.Concrete.width blk.val loc.val), by
            have := V2.ZK3.Concrete.widthCap blk.val loc.val
            have hbk : blk.val = r0.val / 16 := rfl
            have hlc : loc.val = r0.val % 16 := rfl
            rw [hbk, hlc] at this ⊢; omega⟩
        let u0 : V2.ZK3.Concrete.Free := ⟨(blk, loc), off⟩
        have hu0_r : finProdFinEquiv u0.1 = r0 := by
          apply Fin.ext; simp [u0, finProdFinEquiv, blk, loc]; omega
        have hu0_c : V2.ZK3.Concrete.col u0 = c0 := by
          apply Fin.ext; change 27 - V2.ZK3.Concrete.width blk.val loc.val + (c0.val - (27 - V2.ZK3.Concrete.width blk.val loc.val)) = c0.val
          have hbk : blk.val = r0.val / 16 := rfl
          have hlc : loc.val = r0.val % 16 := rfl
          rw [hbk, hlc]; omega
        rw [Finset.sum_eq_single u0]
        · rw [ite_eq_left ⟨hu0_c, hu0_r⟩]
          dsimp only [x, rustToModelOrder]
          simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
          have hval : (rustFreeEquiv u0).val = freeCellIndex c0.val r0.val := by
            change freeCellIndex (V2.ZK3.Concrete.col u0).val (finProdFinEquiv u0.1).val = _
            rw [hu0_c, hu0_r]
          rw [hval]
        · intro u _ hne
          rw [ite_eq_right]
          rintro ⟨hc', hr'⟩
          exact hne (V2.ZK3.Concrete.independent (Prod.ext (hc'.trans hu0_c.symm)
            (congrArg Payment.swapDigits (hr'.trans hu0_r.symm))))
        · simp
      · rw [dite_eq_right hf]
        apply Finset.sum_eq_zero; intro u _
        rw [ite_eq_right]; rintro ⟨rfl, rfl⟩
        apply hf; unfold isFreeCell
        have hv' : (finProdFinEquiv u.1).val = 16 * u.1.1.val + u.1.2.val := by simp [finProdFinEquiv]; omega
        have hdiv : (finProdFinEquiv u.1).val / 16 = u.1.1.val := by have := u.1.2.isLt; omega
        have hmod : (finProdFinEquiv u.1).val % 16 = u.1.2.val := by have := u.1.2.isLt; omega
        have hge : 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val ≤ (V2.ZK3.Concrete.col u).val := by
          change 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val ≤ 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val + u.2.val; omega
        simp [hr0, (V2.ZK3.Concrete.col u).isLt, hdiv, hmod, hge]
    · rw [dite_eq_right hr0]
      have hr1023 : r0 = (1023 : Fin 1024) := Fin.ext (by have := r0.isLt; omega)
      subst hr1023
      have hp1023 : Payment.perm (Payment.number.symm (1023 : Fin 1024)) = Payment.number.symm (1023 : Fin 1024) := by
        change Payment.number.symm (Payment.swapDigits 1023) = Payment.number.symm 1023; congr 1
      rw [hp1023]
      have hterm (u : V2.ZK3.Concrete.Free) :
          x (V2.ZK3.Concrete.source u) * dirNK u c0 (Payment.number.symm (1023 : Fin 1024)) =
            if V2.ZK3.Concrete.col u = c0 ∧ inactiveNK (V2.ZK3.Concrete.coeff u).val = true then
              -x (V2.ZK3.Concrete.source u)
            else 0 := by
        unfold dirNK V2.ZK3.Concrete.unit
        simp only [Pi.sub_apply]
        have hne_c : V2.ZK3.Concrete.coeff u ≠ (1023 : Fin 1024) := by
          intro h
          have h1023 : finProdFinEquiv u.1 = (1023 : Fin 1024) := by
            have := congrArg Payment.swapDigits h
            rw [V2.ZK3.Concrete.coeff, Payment.involution, show Payment.swapDigits (1023 : Fin 1024) = 1023 by apply Fin.ext; decide] at this
            exact this
          have hv' : 16 * u.1.1.val + u.1.2.val = 1023 := by
            have := congrArg Fin.val h1023; simp [finProdFinEquiv] at this; omega
          have hw0 : V2.ZK3.Concrete.width u.1.1.val u.1.2.val = 0 := by
            have h1 : u.1.1.val = 63 := by have := u.1.2.isLt; omega
            have h2 : u.1.2.val = 15 := by have := u.1.2.isLt; omega
            rw [h1, h2]; decide
          have := u.2.isLt; omega
        have hu1 : (Pi.single (V2.ZK3.Concrete.col u) (Pi.single (Payment.number.symm (V2.ZK3.Concrete.coeff u)) (1 : M)) : IOP.Witness M) c0
            (Payment.number.symm (1023 : Fin 1024)) = 0 := by
          by_cases hc : c0 = V2.ZK3.Concrete.col u
          · subst hc; rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun h => hne_c (Payment.number.symm.injective h).symm)]
          · rw [Pi.single_eq_of_ne hc]; rfl
        rw [hu1, zero_sub]
        by_cases hcu : V2.ZK3.Concrete.col u = c0
        · rw [hcu]
          by_cases hin : inactiveNK (V2.ZK3.Concrete.coeff u).val = true
          · rw [ite_eq_left hin, ite_eq_left ⟨rfl, hin⟩, Pi.single_eq_same, Pi.single_eq_same]; ring
          · rw [ite_eq_right hin, ite_eq_right (by simp [hin])]; simp
        · have hnot_and : ¬ (V2.ZK3.Concrete.col u = c0 ∧ inactiveNK (V2.ZK3.Concrete.coeff u).val = true) :=
            fun h => hcu h.1
          rw [ite_eq_right hnot_and]
          have hsub0 : (if inactiveNK (V2.ZK3.Concrete.coeff u) = true then
              (Pi.single (V2.ZK3.Concrete.col u) (Pi.single (Payment.number.symm (1023 : Fin 1024)) (1 : M)) : IOP.Witness M)
              else 0) c0 (Payment.number.symm (1023 : Fin 1024)) = 0 := by
            by_cases hin : inactiveNK (V2.ZK3.Concrete.coeff u).val = true
            · rw [ite_eq_left hin, Pi.single_eq_of_ne (Ne.symm hcu)]; rfl
            · rw [ite_eq_right hin]; rfl
          rw [hsub0, neg_zero, mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_neg_distrib]
      have hneg_ite : ∀ u : V2.ZK3.Concrete.Free,
          (if V2.ZK3.Concrete.col u = c0 ∧ inactiveNK (V2.ZK3.Concrete.coeff u).val = true then -x (V2.ZK3.Concrete.source u) else 0) =
          -(if V2.ZK3.Concrete.col u = c0 ∧ inactiveNK (V2.ZK3.Concrete.coeff u).val = true then x (V2.ZK3.Concrete.source u) else 0) := by
        intro u; by_cases h : V2.ZK3.Concrete.col u = c0 ∧ inactiveNK (V2.ZK3.Concrete.coeff u).val = true
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, neg_zero]
      simp_rw [hneg_ite, Finset.sum_neg_distrib]
      apply congrArg Neg.neg
      refine sum_filter_bij
        (fun u : V2.ZK3.Concrete.Free => V2.ZK3.Concrete.col u = c0 ∧ inactiveNK (V2.ZK3.Concrete.coeff u).val = true)
        (fun r0 : Fin 1023 => inactiveNK (Payment.swapDigits r0.castSucc).val = true ∧ isFreeCell r0.val c0.val = true)
        (fun u => x (V2.ZK3.Concrete.source u))
        (fun r0 => ms[freeCellIndex c0.val r0.val]?.getD 0)
        (fun u _ => ⟨(finProdFinEquiv u.1).val, by
          have hlt := (finProdFinEquiv u.1).isLt
          by_contra hge
          have heq : (finProdFinEquiv u.1).val = 1023 := by omega
          have hv' : 16 * u.1.1.val + u.1.2.val = 1023 := by simp [finProdFinEquiv] at heq; omega
          have hw0 : V2.ZK3.Concrete.width u.1.1.val u.1.2.val = 0 := by
            have h1 : u.1.1.val = 63 := by have := u.1.2.isLt; omega
            have h2 : u.1.2.val = 15 := by have := u.1.2.isLt; omega
            rw [h1, h2]; decide
          have := u.2.isLt; omega⟩)
        ?_ ?_ ?_ ?_
      · intro u ⟨hc', hin⟩
        refine ⟨hin, ?_⟩
        unfold isFreeCell
        have hv' : (finProdFinEquiv u.1).val = 16 * u.1.1.val + u.1.2.val := by simp [finProdFinEquiv]; omega
        have hdiv : (finProdFinEquiv u.1).val / 16 = u.1.1.val := by have := u.1.2.isLt; omega
        have hmod : (finProdFinEquiv u.1).val % 16 = u.1.2.val := by have := u.1.2.isLt; omega
        have hlt1023 : (finProdFinEquiv u.1).val < 1023 := by
          have hlt := (finProdFinEquiv u.1).isLt
          by_contra hge
          have heq : (finProdFinEquiv u.1).val = 1023 := by omega
          have hw0 : V2.ZK3.Concrete.width u.1.1.val u.1.2.val = 0 := by rw [← hdiv, ← hmod, heq]; decide
          have := u.2.isLt; omega
        have hge : 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val ≤ c0.val := by
          rw [← hc']; change 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val ≤ 27 - V2.ZK3.Concrete.width u.1.1.val u.1.2.val + u.2.val; omega
        simp [hlt1023, c0.isLt, hdiv, hmod, hge]
      · intro u1 ⟨hc1, _⟩ u2 ⟨hc2, _⟩ heq
        have hv : (finProdFinEquiv u1.fst).val = (finProdFinEquiv u2.fst).val :=
          congrArg (Fin.val (n := 1023)) heq
        exact V2.ZK3.Concrete.independent (Prod.ext (hc1.trans hc2.symm)
          (congrArg Payment.swapDigits (Fin.ext hv)))
      · intro r0 ⟨hin, hf⟩
        unfold isFreeCell at hf; simp only [decide_eq_true_eq] at hf
        let blk : Fin 64 := ⟨r0.val / 16, by omega⟩
        let loc : Fin 16 := ⟨r0.val % 16, by omega⟩
        let off : Fin (V2.ZK3.Concrete.width blk.val loc.val) :=
          ⟨c0.val - (27 - V2.ZK3.Concrete.width blk.val loc.val), by
            have := V2.ZK3.Concrete.widthCap blk.val loc.val
            have hbk : blk.val = r0.val / 16 := rfl
            have hlc : loc.val = r0.val % 16 := rfl
            rw [hbk, hlc] at this ⊢; omega⟩
        let u0 : V2.ZK3.Concrete.Free := ⟨(blk, loc), off⟩
        have hu0_r : finProdFinEquiv u0.1 = r0.castSucc := by
          apply Fin.ext; simp [u0, finProdFinEquiv, blk, loc]; omega
        have hu0_c : V2.ZK3.Concrete.col u0 = c0 := by
          apply Fin.ext; change 27 - V2.ZK3.Concrete.width blk.val loc.val + (c0.val - (27 - V2.ZK3.Concrete.width blk.val loc.val)) = c0.val
          have hbk : blk.val = r0.val / 16 := rfl
          have hlc : loc.val = r0.val % 16 := rfl
          rw [hbk, hlc]; omega
        have hu0_v : (finProdFinEquiv u0.1).val = r0.val := by rw [hu0_r]; rfl
        exact ⟨u0, ⟨hu0_c, by simpa [V2.ZK3.Concrete.coeff, hu0_r] using hin⟩, Fin.ext hu0_v⟩
      · intro u ⟨hc', _⟩
        dsimp only [x, rustToModelOrder]
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
        change ms[freeCellIndex (V2.ZK3.Concrete.col u).val (finProdFinEquiv u.1).val]?.getD 0 = _
        rw [hc']
  -- Combine `hfm_eval` with `hcells`, `hbal`, `hfree0`, `hbal_in`!
  simp only [Pi.add_apply]
  rw [← ht c r, hfm_eval c r]
  by_cases hr : r.val < 1023
  · rw [dite_eq_left hr]
    have hcr := hcells c.val r.val c.isLt hr
    by_cases hf : isFreeCell r.val c.val = true
    · rw [dite_eq_left hf]; rw [ite_eq_left hf] at hcr; rw [hcr, hfree0 c.val r.val c.isLt hr hf, zero_add]
    · rw [dite_eq_right hf]; rw [ite_eq_right hf] at hcr; rw [hcr, add_zero]
  · rw [dite_eq_right hr]
    have hr1023 : r.val = 1023 := by omega
    rw [hr1023]
    -- Show `absM31 (traceCell tr' c 1023) = absM31 (traceCell tr c 1023) - ∑_{r0<1023, inactive ∧ free} ms[...]`
    have hbal_tr : absM31 (traceCell tr c.val 1023) =
        -(∑ r0 : Fin 1023,
          if inactiveNK (Payment.swapDigits r0.castSucc).val = true then
            absM31 (traceCell tr c.val r0.val)
          else 0) := by
      have h := hbal_in c
      rw [Fin.sum_univ_castSucc] at h
      have h1023_sw : Payment.swapDigits (Fin.last 1023) = ⟨1023, by decide⟩ := by apply Fin.ext; decide
      rw [h1023_sw, lastInactive_pin5, ite_eq_left rfl, Fin.val_last] at h
      exact eq_neg_of_add_eq_zero_right h
    have hbal_tr' : absM31 (traceCell tr' c.val 1023) =
        -(∑ r0 : Fin 1023,
          if inactiveNK (Payment.swapDigits r0.castSucc).val = true then
            absM31 (traceCell tr' c.val r0.val)
          else 0) := by
      have h := hsum0 c.val c.isLt
      rw [Fin.sum_univ_castSucc] at h
      have h1023_sw : Payment.swapDigits (Fin.last 1023) = ⟨1023, by decide⟩ := by apply Fin.ext; decide
      rw [h1023_sw, lastInactive_pin5, ite_eq_left rfl, Fin.val_last] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [hbal_tr, hbal_tr', ← neg_add, ← Finset.sum_add_distrib]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro r0 _
    have hcr := hcells c.val r0.val c.isLt r0.isLt
    by_cases hin : inactiveNK (Payment.swapDigits r0.castSucc).val = true
    · by_cases hf : isFreeCell r0.val c.val = true
      · rw [ite_eq_left hf] at hcr
        simp [hin, hf, hcr, hfree0 c.val r0.val c.isLt r0.isLt hf]
      · rw [ite_eq_right hf] at hcr
        simp [hin, hf, hcr]
    · simp [hin]

/-! ### Part B: Formal Random-Oracle transport from Rust's running counter to fixed pairs `{2j, 2j+1}` -/

/-- Single-block low-31-bit scan on a `RDigest` (matching `firstBlockDraw` when `d = value blk`). -/
def first8Digest (d : RDigest) : Option M :=
  V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) 8
    (fun j : Fin 8 => ⟨((limbs32 d) j).val % 2^31, Nat.mod_lt _ (by decide)⟩)

/-- Fixed-pair model sampler on an oracle block tape `B : Fin L → RDigest` (`L ≥ 2 * n`):
reads disjoint pairs `{2*j, 2*j+1}` matching `Priv.P9.Expanders.counter`. -/
def modelPairsTape : ∀ (n L : ℕ) (_ : 2 * n ≤ L), (Fin L → RDigest) → Option (Fin n → M)
  | 0, _, _, _ => some Fin.elim0
  | n + 1, L, hL, B =>
    let d0 := B ⟨0, by omega⟩
    let d1 := B ⟨1, by omega⟩
    let tail : Fin (L - 2) → RDigest := fun i => B ⟨i.val + 2, by omega⟩
    match first8Digest d0 with
    | some m => (modelPairsTape n (L - 2) (by omega) tail).map (Fin.cons (α := fun _ => M) m)
    | none =>
      match first8Digest d1 with
      | some m => (modelPairsTape n (L - 2) (by omega) tail).map (Fin.cons (α := fun _ => M) m)
      | none => none

/-- Rust's 2-block running-counter sampler on an oracle block tape `B : Fin L → RDigest` (`L ≥ 2 * n`):
advances by 1 on a first-block hit (`first8Digest (B 0) = some m`) and by 2 on a second-block hit! -/
def rustRunningTape : ∀ (n L : ℕ) (_ : 2 * n ≤ L), (Fin L → RDigest) → Option (Fin n → M)
  | 0, _, _, _ => some Fin.elim0
  | n + 1, L, hL, B =>
    let d0 := B ⟨0, by omega⟩
    let d1 := B ⟨1, by omega⟩
    let tail1 : Fin (L - 1) → RDigest := fun i => B ⟨i.val + 1, by omega⟩
    let tail2 : Fin (L - 2) → RDigest := fun i => B ⟨i.val + 2, by omega⟩
    match first8Digest d0 with
    | some m => (rustRunningTape n (L - 1) (by omega) tail1).map (Fin.cons (α := fun _ => M) m)
    | none =>
      match first8Digest d1 with
      | some m => (rustRunningTape n (L - 2) (by omega) tail2).map (Fin.cons (α := fun _ => M) m)
      | none => none

private theorem uniform_tail_map (L M : ℕ) (hLM : L = M + 1) :
    (uniformPMF (Fin L → RDigest)).map
        (fun B => (B ⟨0, by omega⟩, fun i : Fin M => B ⟨i.val + 1, by omega⟩)) =
      (uniformPMF RDigest).bind (fun d =>
        (uniformPMF (Fin M → RDigest)).map (fun t => (d, t))) := by
  let e : (Fin L → RDigest) ≃ RDigest × (Fin M → RDigest) :=
    { toFun := fun B => (B ⟨0, by omega⟩, fun i => B ⟨i.val + 1, by omega⟩)
      invFun := fun p j => if h : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
      left_inv := fun B => by
        funext j; dsimp only; split_ifs with h
        · congr 1; exact Fin.ext h.symm
        · congr 1; apply Fin.ext; change j.val - 1 + 1 = j.val; omega
      right_inv := fun ⟨d, t⟩ => by
        ext
        · simp
        · simp }
  have h1 : (uniformPMF (Fin L → RDigest)).map e =
      uniformPMF (RDigest × (Fin M → RDigest)) := by
    ext x
    rw [PMF.map_apply, tsum_eq_single (e.symm x)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, uniformPMF_apply,
        Fintype.card_congr e]
    · intro b hb; rw [ite_eq_right (fun h => hb (e.injective (h.symm.trans (e.apply_symm_apply x).symm)))]
  rw [show (fun B : Fin L → RDigest => (B ⟨0, by omega⟩, fun i : Fin M => B ⟨i.val + 1, by omega⟩)) = e from rfl, h1]
  ext ⟨d, t⟩
  rw [uniformPMF_apply, PMF.bind_apply]
  rw [tsum_eq_single d]
  · rw [PMF.map_apply, tsum_eq_single t]
    · simp [uniformPMF_apply, Fintype.card_prod, ENNReal.mul_inv]
    · intro b hb; rw [ite_eq_right (by intro h; exact hb (Prod.mk.inj h).2.symm)]
  · intro b hb
    have hz : ((uniformPMF (Fin M → RDigest)).map (fun t' => (b, t'))) (d, t) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro t'; rw [ite_eq_right (by intro h; exact hb (Prod.mk.inj h).1.symm)]
    rw [hz, mul_zero]

private theorem modelPairsTape_indep_L :
    ∀ (n L1 L2 : ℕ) (h1 : 2 * n ≤ L1) (h2 : 2 * n ≤ L2),
      (uniformPMF (Fin L1 → RDigest)).map (modelPairsTape n L1 h1) =
      (uniformPMF (Fin L2 → RDigest)).map (modelPairsTape n L2 h2) := by
  intro n
  induction n with
  | zero =>
    intro L1 L2 h1 h2
    exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm
  | succ n ih =>
    intro L1 L2 h1 h2
    have hsplit (L : ℕ) (hL : 2 * (n + 1) ≤ L) :
        (uniformPMF (Fin L → RDigest)).map (modelPairsTape (n + 1) L hL) =
          (uniformPMF RDigest).bind (fun d0 =>
            (uniformPMF RDigest).bind (fun d1 =>
              match first8Digest d0 with
              | some m => ((uniformPMF (Fin (L - 2) → RDigest)).map (modelPairsTape n (L - 2) (by omega))).map (Option.map (Fin.cons (α := fun _ => M) m))
              | none =>
                match first8Digest d1 with
                | some m => ((uniformPMF (Fin (L - 2) → RDigest)).map (modelPairsTape n (L - 2) (by omega))).map (Option.map (Fin.cons (α := fun _ => M) m))
                | none => PMF.pure none)) := by
      have hf : modelPairsTape (n + 1) L hL =
          (fun p : RDigest × (Fin (L - 1) → RDigest) =>
            let d0 := p.1
            let d1 := p.2 ⟨0, by omega⟩
            let tail : Fin (L - 2) → RDigest := fun i => p.2 ⟨i.val + 1, by omega⟩
            match first8Digest d0 with
            | some m => (modelPairsTape n (L - 2) (by omega) tail).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest d1 with
              | some m => (modelPairsTape n (L - 2) (by omega) tail).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘
          (fun B : Fin L → RDigest => (B ⟨0, by omega⟩, fun i : Fin (L - 1) => B ⟨i.val + 1, by omega⟩)) := by
        funext B; rfl
      rw [hf, ← PMF.map_comp, uniform_tail_map L (L - 1) (by omega), PMF.map_bind]
      congr 1; funext d0
      have hf2 : (fun t : Fin (L - 1) → RDigest =>
            match first8Digest d0 with
            | some m => (modelPairsTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest (t ⟨0, by omega⟩) with
              | some m => (modelPairsTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
              | none => none) =
          (fun p : RDigest × (Fin (L - 2) → RDigest) =>
            match first8Digest d0 with
            | some m => (modelPairsTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest p.1 with
              | some m => (modelPairsTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘
          (fun t : Fin (L - 1) → RDigest => (t ⟨0, by omega⟩, fun i : Fin (L - 2) => t ⟨i.val + 1, by omega⟩)) := by
        funext t; rfl
      rw [PMF.map_comp]
      have hcomp_d0 : ((fun p : RDigest × (Fin (L - 1) → RDigest) =>
            let d0 := p.1
            let d1 := p.2 ⟨0, by omega⟩
            let tail : Fin (L - 2) → RDigest := fun i => p.2 ⟨i.val + 1, by omega⟩
            match first8Digest d0 with
            | some m => (modelPairsTape n (L - 2) (by omega) tail).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest d1 with
              | some m => (modelPairsTape n (L - 2) (by omega) tail).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘ fun t : Fin (L - 1) → RDigest => (d0, t)) =
          (fun p : RDigest × (Fin (L - 2) → RDigest) =>
            match first8Digest d0 with
            | some m => (modelPairsTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest p.1 with
              | some m => (modelPairsTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘
          (fun t : Fin (L - 1) → RDigest => (t ⟨0, by omega⟩, fun i : Fin (L - 2) => t ⟨i.val + 1, by omega⟩)) := by funext t; rfl
      rw [hcomp_d0, ← PMF.map_comp, uniform_tail_map (L - 1) (L - 2) (by omega), PMF.map_bind]
      congr 1; funext d1
      rw [PMF.map_comp]
      dsimp only [Function.comp_def]
      cases first8Digest d0 with
      | some m =>
        change (uniformPMF (Fin (L - 2) → RDigest)).map
          (Option.map (Fin.cons (α := fun _ => M) m) ∘ modelPairsTape n (L - 2) (by omega)) = _
        rw [← PMF.map_comp]
      | none =>
        cases first8Digest d1 with
        | some m =>
          change (uniformPMF (Fin (L - 2) → RDigest)).map
            (Option.map (Fin.cons (α := fun _ => M) m) ∘ modelPairsTape n (L - 2) (by omega)) = _
          rw [← PMF.map_comp]
        | none =>
          change (uniformPMF (Fin (L - 2) → RDigest)).map (fun _ => none) = PMF.pure none
          simp [PMF.map, Function.comp_def, PMF.bind_const]
    rw [hsplit L1 h1, hsplit L2 h2]
    congr 1; funext d0; congr 1; funext d1
    cases first8Digest d0 with
    | some m => rw [ih (L1 - 2) (L2 - 2) (by omega) (by omega)]
    | none =>
      cases first8Digest d1 with
      | some m => rw [ih (L1 - 2) (L2 - 2) (by omega) (by omega)]
      | none => rfl

/-- **Headline A2 RO-transport theorem (exact zero-loss distribution equality)**:
Over uniform independent random-oracle blocks `Fin L → RDigest` (`L ≥ 2 * n`), Rust's
single-running-counter 2-block sampler (`rustRunningTape`, advancing by 1 on a first-block
hit and by 2 on a second-block hit) has the **exact same PMF** on `Option (Fin n → M)` as
the model's fixed-disjoint-pair sampler (`modelPairsTape`, reading `{2j, 2j+1}`).
Statistical distance = `0`. -/
theorem rustRunning2Block_pmf_eq_modelPairs :
    ∀ (n L : ℕ) (hL : 2 * n ≤ L),
      (uniformPMF (Fin L → RDigest)).map (rustRunningTape n L hL) =
      (uniformPMF (Fin L → RDigest)).map (modelPairsTape n L hL) := by
  intro n
  induction n with
  | zero => intro L hL; rfl
  | succ n ih =>
    intro L hL
    -- Split index 0 off `Fin L → RDigest`
    have hf_rust : rustRunningTape (n + 1) L hL =
        (fun p : RDigest × (Fin (L - 1) → RDigest) =>
          match first8Digest p.1 with
          | some m => (rustRunningTape n (L - 1) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
          | none =>
            match first8Digest (p.2 ⟨0, by omega⟩) with
            | some m => (rustRunningTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none => none) ∘
        (fun B : Fin L → RDigest => (B ⟨0, by omega⟩, fun i : Fin (L - 1) => B ⟨i.val + 1, by omega⟩)) := by
      funext B; rfl
    have hf_mod : modelPairsTape (n + 1) L hL =
        (fun p : RDigest × (Fin (L - 1) → RDigest) =>
          match first8Digest p.1 with
          | some m => (modelPairsTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
          | none =>
            match first8Digest (p.2 ⟨0, by omega⟩) with
            | some m => (modelPairsTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none => none) ∘
        (fun B : Fin L → RDigest => (B ⟨0, by omega⟩, fun i : Fin (L - 1) => B ⟨i.val + 1, by omega⟩)) := by
      funext B; rfl
    rw [hf_rust, hf_mod, ← PMF.map_comp, ← PMF.map_comp, uniform_tail_map L (L - 1) (by omega),
      PMF.map_bind, PMF.map_bind]
    congr 1; funext d0
    cases h0 : first8Digest d0 with
    | some m =>
      -- LHS: map (Option.map (Fin.cons (α := fun _ => M) m)) over rustRunningTape n (L - 1)
      -- RHS: map (Option.map (Fin.cons (α := fun _ => M) m)) over modelPairsTape n (L - 2) on tail of tail
      have hlhs : (uniformPMF (Fin (L - 1) → RDigest)).map
            (fun t => (rustRunningTape n (L - 1) (by omega) t).map (Fin.cons (α := fun _ => M) m)) =
          ((uniformPMF (Fin (L - 1) → RDigest)).map (rustRunningTape n (L - 1) (by omega))).map
            (Option.map (Fin.cons (α := fun _ => M) m)) := by
        rw [PMF.map_comp]; rfl
      have hrhs : (uniformPMF (Fin (L - 1) → RDigest)).map
            (fun t => (modelPairsTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)) =
          ((uniformPMF (Fin (L - 2) → RDigest)).map (modelPairsTape n (L - 2) (by omega))).map
            (Option.map (Fin.cons (α := fun _ => M) m)) := by
        have hcomp : (fun t : Fin (L - 1) → RDigest =>
              (modelPairsTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)) =
            (fun p : RDigest × (Fin (L - 2) → RDigest) =>
              (modelPairsTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)) ∘
            (fun t : Fin (L - 1) → RDigest => (t ⟨0, by omega⟩, fun i : Fin (L - 2) => t ⟨i.val + 1, by omega⟩)) := by funext t; rfl
        rw [hcomp, ← PMF.map_comp, uniform_tail_map (L - 1) (L - 2) (by omega), PMF.map_bind]
        have hconst : ∀ _ : RDigest,
            ((uniformPMF (Fin (L - 2) → RDigest)).map fun x => (d0, x)).map
              (fun p : RDigest × (Fin (L - 2) → RDigest) => (modelPairsTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)) =
            ((uniformPMF (Fin (L - 2) → RDigest)).map (modelPairsTape n (L - 2) (by omega))).map
              (Option.map (Fin.cons (α := fun _ => M) m)) := by
          intro _; rw [PMF.map_comp, PMF.map_comp]; rfl
        have hconst' : ∀ d1 : RDigest,
            ((uniformPMF (Fin (L - 2) → RDigest)).map fun x => (d1, x)).map
              (fun p : RDigest × (Fin (L - 2) → RDigest) => (modelPairsTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)) =
            ((uniformPMF (Fin (L - 2) → RDigest)).map (modelPairsTape n (L - 2) (by omega))).map
              (Option.map (Fin.cons (α := fun _ => M) m)) := by
          intro _; rw [PMF.map_comp, PMF.map_comp]; rfl
        simp_rw [hconst']; rw [PMF.bind_const]
      rw [PMF.map_comp, PMF.map_comp]
      have hl_fn : ((fun p : RDigest × (Fin (L - 1) → RDigest) =>
            match first8Digest p.1 with
            | some m => (rustRunningTape n (L - 1) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest (p.2 ⟨0, by omega⟩) with
              | some m => (rustRunningTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘ fun t : Fin (L - 1) → RDigest => (d0, t)) =
          (fun t => (rustRunningTape n (L - 1) (by omega) t).map (Fin.cons (α := fun _ => M) m)) := by
        funext t; dsimp only [Function.comp]; rw [h0]
      have hr_fn : ((fun p : RDigest × (Fin (L - 1) → RDigest) =>
            match first8Digest p.1 with
            | some m => (modelPairsTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest (p.2 ⟨0, by omega⟩) with
              | some m => (modelPairsTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘ fun t : Fin (L - 1) → RDigest => (d0, t)) =
          (fun t => (modelPairsTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)) := by
        funext t; dsimp only [Function.comp]; rw [h0]
      rw [hl_fn, hr_fn, hlhs, hrhs, ih (L - 1) (by omega), modelPairsTape_indep_L n (L - 1) (L - 2) (by omega) (by omega)]
    | none =>
      -- Both sides read d1 := t 0 and recurse on tail2 : Fin (L - 2) → RDigest
      have hf2_rust : (fun t : Fin (L - 1) → RDigest =>
            match first8Digest (t ⟨0, by omega⟩) with
            | some m => (rustRunningTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none => none) =
          (fun p : RDigest × (Fin (L - 2) → RDigest) =>
            match first8Digest p.1 with
            | some m => (rustRunningTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
            | none => none) ∘
          (fun t : Fin (L - 1) → RDigest => (t ⟨0, by omega⟩, fun i : Fin (L - 2) => t ⟨i.val + 1, by omega⟩)) := by funext t; rfl
      have hf2_mod : (fun t : Fin (L - 1) → RDigest =>
            match first8Digest (t ⟨0, by omega⟩) with
            | some m => (modelPairsTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none => none) =
          (fun p : RDigest × (Fin (L - 2) → RDigest) =>
            match first8Digest p.1 with
            | some m => (modelPairsTape n (L - 2) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
            | none => none) ∘
          (fun t : Fin (L - 1) → RDigest => (t ⟨0, by omega⟩, fun i : Fin (L - 2) => t ⟨i.val + 1, by omega⟩)) := by funext t; rfl
      rw [PMF.map_comp, PMF.map_comp]
      have hl_fn : ((fun p : RDigest × (Fin (L - 1) → RDigest) =>
            match first8Digest p.1 with
            | some m => (rustRunningTape n (L - 1) (by omega) p.2).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest (p.2 ⟨0, by omega⟩) with
              | some m => (rustRunningTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘ fun t : Fin (L - 1) → RDigest => (d0, t)) =
          (fun t => match first8Digest (t ⟨0, by omega⟩) with
            | some m => (rustRunningTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none => none) := by
        funext t; dsimp only [Function.comp]; rw [h0]
      have hr_fn : ((fun p : RDigest × (Fin (L - 1) → RDigest) =>
            match first8Digest p.1 with
            | some m => (modelPairsTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest (p.2 ⟨0, by omega⟩) with
              | some m => (modelPairsTape n (L - 2) (by omega) (fun i => p.2 ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘ fun t : Fin (L - 1) → RDigest => (d0, t)) =
          (fun t => match first8Digest (t ⟨0, by omega⟩) with
            | some m => (modelPairsTape n (L - 2) (by omega) (fun i => t ⟨i.val + 1, by omega⟩)).map (Fin.cons (α := fun _ => M) m)
            | none => none) := by
        funext t; dsimp only [Function.comp]; rw [h0]
      rw [hl_fn, hr_fn, hf2_rust, hf2_mod, ← PMF.map_comp, ← PMF.map_comp, uniform_tail_map (L - 1) (L - 2) (by omega),
          PMF.map_bind, PMF.map_bind]
      congr 1; funext d1
      rw [PMF.map_comp, PMF.map_comp]
      dsimp only [Function.comp_def]
      cases first8Digest d1 with
      | some m =>
        have hl : (uniformPMF (Fin (L - 2) → RDigest)).map
              (fun t => (rustRunningTape n (L - 2) (by omega) t).map (Fin.cons (α := fun _ => M) m)) =
            ((uniformPMF (Fin (L - 2) → RDigest)).map (rustRunningTape n (L - 2) (by omega))).map
              (Option.map (Fin.cons (α := fun _ => M) m)) := by rw [PMF.map_comp]; rfl
        have hr : (uniformPMF (Fin (L - 2) → RDigest)).map
              (fun t => (modelPairsTape n (L - 2) (by omega) t).map (Fin.cons (α := fun _ => M) m)) =
            ((uniformPMF (Fin (L - 2) → RDigest)).map (modelPairsTape n (L - 2) (by omega))).map
              (Option.map (Fin.cons (α := fun _ => M) m)) := by rw [PMF.map_comp]; rfl
        rw [hl, hr, ih (L - 2) (by omega)]
      | none => rfl

/-- Exact model-pair formula: `modelPairsTape n (2 * n)` equals the `Fin n`-coordinatewise
two-block evaluation `fun j => baseWord (B (2*j), B (2*j+1))` sequenced to `Option (Fin n → M)`. -/
def modelPairsCoord (n : ℕ) (B : Fin (2 * n) → RDigest) : Option (Fin n → M) :=
  if h : ∀ j : Fin n,
      (match first8Digest (B ⟨2 * j.val, by omega⟩) with
       | some m => some m
       | none => first8Digest (B ⟨2 * j.val + 1, by omega⟩)).isSome then
    some (fun j =>
      (match first8Digest (B ⟨2 * j.val, by omega⟩) with
       | some m => some m
       | none => first8Digest (B ⟨2 * j.val + 1, by omega⟩)).get (h j))
  else none

private theorem modelPairsTape_eq_coord :
    ∀ (n : ℕ) (B : Fin (2 * n) → RDigest),
      modelPairsTape n (2 * n) le_rfl B = modelPairsCoord n B := by
  intro n
  induction n with
  | zero =>
    intro B; unfold modelPairsTape modelPairsCoord
    rw [dite_eq_left (fun j => Fin.elim0 j)]
    congr 1; funext j; exact Fin.elim0 j
  | succ n ih =>
    intro B
    let d0 := B ⟨0, by omega⟩
    let d1 := B ⟨1, by omega⟩
    let tail : Fin (2 * n) → RDigest := fun i => B ⟨i.val + 2, by omega⟩
    have hcell0 : (match first8Digest d0 with | some m => some m | none => first8Digest d1) =
        (match first8Digest (B ⟨2 * (0 : Fin (n + 1)).val, by omega⟩) with
         | some m => some m | none => first8Digest (B ⟨2 * (0 : Fin (n + 1)).val + 1, by omega⟩)) := rfl
    have hcell_succ (j : Fin n) :
        (match first8Digest (tail ⟨2 * j.val, by omega⟩) with
         | some m => some m | none => first8Digest (tail ⟨2 * j.val + 1, by omega⟩)) =
        (match first8Digest (B ⟨2 * j.succ.val, by omega⟩) with
         | some m => some m | none => first8Digest (B ⟨2 * j.succ.val + 1, by omega⟩)) := by
      have h1 : 2 * j.val + 2 = 2 * j.succ.val := by simp [Fin.val_succ]; omega
      have h2 : 2 * j.val + 1 + 2 = 2 * j.succ.val + 1 := by simp [Fin.val_succ]; omega
      simp only [tail, h1, h2]
    unfold modelPairsTape
    have hsub : 2 * (n + 1) - 2 = 2 * n := by omega
    -- Rewrite via ih on tail
    change (match first8Digest d0 with
      | some m => (modelPairsTape n (2 * n) le_rfl tail).map (Fin.cons (α := fun _ => M) m)
      | none => match first8Digest d1 with
        | some m => (modelPairsTape n (2 * n) le_rfl tail).map (Fin.cons (α := fun _ => M) m)
        | none => none) = modelPairsCoord (n + 1) B
    rw [ih tail]
    unfold modelPairsCoord
    cases h0 : first8Digest d0 with
    | some m =>
      by_cases ht : ∀ j : Fin n,
          (match first8Digest (tail ⟨2 * j.val, by omega⟩) with
           | some m => some m | none => first8Digest (tail ⟨2 * j.val + 1, by omega⟩)).isSome
      · have hall : ∀ j : Fin (n + 1),
            (match first8Digest (B ⟨2 * j.val, by omega⟩) with
             | some m => some m | none => first8Digest (B ⟨2 * j.val + 1, by omega⟩)).isSome := by
          intro j; refine Fin.cases ?_ (fun k => (hcell_succ k) ▸ ht k) j
          rw [← hcell0, h0]; rfl
        rw [dite_eq_left ht, dite_eq_left hall]; dsimp only; rw [Option.map_some]
        congr 1; funext j; refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cons_zero]
          have h0' : (match first8Digest (B ⟨2 * (0 : Fin (n + 1)).val, by omega⟩) with
              | some m => some m | none => first8Digest (B ⟨2 * (0 : Fin (n + 1)).val + 1, by omega⟩)) = some m := by
            rw [← hcell0, h0]
          exact Option.some_inj.mp (by rw [Option.some_get, h0'])
        · simp only [Fin.cons_succ]
          exact Option.some_inj.mp (by rw [Option.some_get, Option.some_get, hcell_succ k])
      · have hnot : ¬ ∀ j : Fin (n + 1),
            (match first8Digest (B ⟨2 * j.val, by omega⟩) with
             | some m => some m | none => first8Digest (B ⟨2 * j.val + 1, by omega⟩)).isSome :=
          fun hall => ht (fun k => (hcell_succ k).symm ▸ hall k.succ)
        rw [dite_eq_right ht, dite_eq_right hnot]; rfl
    | none =>
      cases h1 : first8Digest d1 with
      | some m =>
        by_cases ht : ∀ j : Fin n,
            (match first8Digest (tail ⟨2 * j.val, by omega⟩) with
             | some m => some m | none => first8Digest (tail ⟨2 * j.val + 1, by omega⟩)).isSome
        · have hall : ∀ j : Fin (n + 1),
              (match first8Digest (B ⟨2 * j.val, by omega⟩) with
               | some m => some m | none => first8Digest (B ⟨2 * j.val + 1, by omega⟩)).isSome := by
            intro j; refine Fin.cases ?_ (fun k => (hcell_succ k) ▸ ht k) j
            rw [← hcell0, h0, h1]; rfl
          rw [dite_eq_left ht, dite_eq_left hall]; dsimp only; rw [Option.map_some]
          congr 1; funext j; refine Fin.cases ?_ (fun k => ?_) j
          · simp only [Fin.cons_zero]
            have h1' : (match first8Digest (B ⟨2 * (0 : Fin (n + 1)).val, by omega⟩) with
                | some m => some m | none => first8Digest (B ⟨2 * (0 : Fin (n + 1)).val + 1, by omega⟩)) = some m := by
              rw [← hcell0, h0, h1]
            exact Option.some_inj.mp (by rw [Option.some_get, h1'])
          · simp only [Fin.cons_succ]
            exact Option.some_inj.mp (by rw [Option.some_get, Option.some_get, hcell_succ k])
        · have hnot : ¬ ∀ j : Fin (n + 1),
              (match first8Digest (B ⟨2 * j.val, by omega⟩) with
               | some m => some m | none => first8Digest (B ⟨2 * j.val + 1, by omega⟩)).isSome :=
            fun hall => ht (fun k => (hcell_succ k).symm ▸ hall k.succ)
          rw [dite_eq_right ht, dite_eq_right hnot]; rfl
      | none =>
        have hnot : ¬ ∀ j : Fin (n + 1),
            (match first8Digest (B ⟨2 * j.val, by omega⟩) with
             | some m => some m | none => first8Digest (B ⟨2 * j.val + 1, by omega⟩)).isSome := by
          intro hall; have h0' := hall 0; rw [← hcell0, h0, h1] at h0'; simp at h0'
        rw [dite_eq_right hnot]

/-- Coordinate permutation invariance: permuting the `8,246` coordinates from Rust's
column-major visitation order (`rustFreeEquiv`) to `V2.ZK3.Concrete.source` preserves the exact
PMF (`TV = 0`). -/
private theorem rustRunning2Block_perm_eq_modelPairs_gen (n : ℕ) (e : Fin n ≃ Fin n) :
    ((uniformPMF (Fin (2 * n) → RDigest)).map (rustRunningTape n (2 * n) le_rfl)).map
        (Option.map (fun v j => v (e.symm j))) =
      (uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl) := by
  rw [rustRunning2Block_pmf_eq_modelPairs n (2 * n) le_rfl]
  let permPair : Fin (2 * n) ≃ Fin (2 * n) :=
    { toFun := fun k => ⟨2 * (e ⟨k.val / 2, by omega⟩).val + k.val % 2, by
        have := (e ⟨k.val / 2, by omega⟩).isLt; omega⟩
      invFun := fun k => ⟨2 * (e.symm ⟨k.val / 2, by omega⟩).val + k.val % 2, by
        have := (e.symm ⟨k.val / 2, by omega⟩).isLt; omega⟩
      left_inv := fun k => by
        apply Fin.ext; dsimp only
        have hd : (2 * (e ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2 = (e ⟨k.val / 2, by omega⟩).val := by omega
        have hm : (2 * (e ⟨k.val / 2, by omega⟩).val + k.val % 2) % 2 = k.val % 2 := by omega
        simp only [hd, hm, Fin.eta, Equiv.symm_apply_apply]; omega
      right_inv := fun k => by
        apply Fin.ext; dsimp only
        have hd : (2 * (e.symm ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2 = (e.symm ⟨k.val / 2, by omega⟩).val := by omega
        have hm : (2 * (e.symm ⟨k.val / 2, by omega⟩).val + k.val % 2) % 2 = k.val % 2 := by omega
        simp only [hd, hm, Fin.eta, Equiv.apply_symm_apply]; omega }
  let reindex : (Fin (2 * n) → RDigest) ≃ (Fin (2 * n) → RDigest) := Equiv.arrowCongr permPair (Equiv.refl RDigest)
  have hunif : (uniformPMF (Fin (2 * n) → RDigest)).map reindex =
      uniformPMF (Fin (2 * n) → RDigest) := by
    ext x
    rw [PMF.map_apply, tsum_eq_single (reindex.symm x)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, uniformPMF_apply]
    · intro b hb; rw [ite_eq_right (fun h => hb (reindex.injective (h.symm.trans (reindex.apply_symm_apply x).symm)))]
  have hcomm : ∀ B : Fin (2 * n) → RDigest,
      (modelPairsCoord n B).map (fun v j => v (e.symm j)) = modelPairsCoord n (reindex B) := by
    intro B
    have hpair (j : Fin n) :
        reindex B ⟨2 * j.val, by omega⟩ = B ⟨2 * (e.symm j).val, by omega⟩ ∧
        reindex B ⟨2 * j.val + 1, by omega⟩ = B ⟨2 * (e.symm j).val + 1, by omega⟩ := by
      constructor <;> (
        change B (permPair.symm _) = _
        congr 1; apply Fin.ext; dsimp only [permPair]
        have hd : (2 * j.val) / 2 = j.val := by omega
        have hd1 : (2 * j.val + 1) / 2 = j.val := by omega
        have hm0 : (2 * j.val) % 2 = 0 := by omega
        have hm1 : (2 * j.val + 1) % 2 = 1 := by omega
        simp [hd, hd1, hm0, hm1])
    unfold modelPairsCoord
    by_cases h : ∀ j : Fin n,
        (match first8Digest (B ⟨2 * j.val, by omega⟩) with
         | some m => some m | none => first8Digest (B ⟨2 * j.val + 1, by omega⟩)).isSome
    · have h' : ∀ j : Fin n,
          (match first8Digest (reindex B ⟨2 * j.val, by omega⟩) with
           | some m => some m | none => first8Digest (reindex B ⟨2 * j.val + 1, by omega⟩)).isSome := by
        intro j; rw [(hpair j).1, (hpair j).2]; exact h (e.symm j)
      rw [dite_eq_left h, dite_eq_left h', Option.map_some]
      congr 1; funext j; simp only [(hpair j).1, (hpair j).2]
    · have h' : ¬ ∀ j : Fin n,
          (match first8Digest (reindex B ⟨2 * j.val, by omega⟩) with
           | some m => some m | none => first8Digest (reindex B ⟨2 * j.val + 1, by omega⟩)).isSome := by
        intro hall; apply h; intro j
        have hj := hall (e j)
        rw [(hpair (e j)).1, (hpair (e j)).2] at hj
        have hjeq : e.symm (e j) = j := Equiv.symm_apply_apply e j
        simp only [hjeq] at hj; exact hj
      rw [dite_eq_right h, dite_eq_right h']; rfl
  have h1 : modelPairsTape n (2 * n) le_rfl = modelPairsCoord n :=
    funext (modelPairsTape_eq_coord n)
  rw [h1, PMF.map_comp]
  conv_rhs => rw [← hunif, PMF.map_comp]
  exact congrArg (fun f => (uniformPMF (Fin (2 * n) → RDigest)).map f) (funext hcomm)

theorem rustRunning2Block_perm_eq_modelPairs (e : Fin 8250 ≃ Fin 8250) :
    ((uniformPMF (Fin 16500 → RDigest)).map (rustRunningTape 8250 16500 (by decide))).map
        (Option.map (fun v j => v (e.symm j))) =
      (uniformPMF (Fin 16500 → RDigest)).map (modelPairsTape 8250 16500 (by decide)) :=
  rustRunning2Block_perm_eq_modelPairs_gen 8250 e

theorem rustRunning_keys_in_expanders (x : AllWords) (u : Fin 8) (seed : Block)
    (hseed : ∀ j : V2.ZK.Hybrid.Lazy.Forest.Blocks 8250, x (blockSource (u, .inr (.inl j))) = value seed)
    (k : ℕ) (hk : k < 16500) :
    ∃ j : V2.ZK.Hybrid.Lazy.Forest.Blocks 8250,
      traceNoiseKey seed k = blockKey x (u, .inr (.inl j)) := by
  let j : V2.ZK.Hybrid.Lazy.Forest.Blocks 8250 := (⟨k / 2, by omega⟩, ⟨k % 2, by omega⟩)
  refine ⟨j, ?_⟩
  have hc : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counter j = k := by
    unfold V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counter; dsimp only [j]; omega
  rw [← hc]
  exact trace_noise_key_matches_expanders x u j seed (hseed j)

/- Exact failure-probability bound on the 2-block running-counter sampler:
on uniform independent `Fin 16500 → RDigest`, the probability that any of the `8,250` draws fails
within 2 blocks is at most `8250 / 2^496` (and because `rustRunning2Block_pmf_eq_modelPairs` gives
`TV = 0` between `rustRunningTape` and `modelPairsTape`, this is the exact total variation distance
between Rust's unbounded running-counter sampler and the model's fixed-pair 2-block sampler). -/
set_option linter.constructorNameAsVariable false in
private theorem first8Digest_none_prob :
    ((uniformPMF RDigest).map first8Digest) none = 1 / (2 : ENNReal) ^ 248 := by
  have hcard_one : (Finset.univ.filter (fun d : RDigest => first8Digest d = none)).card = 2 ^ 8 := by
    have heq : ∀ d : RDigest,
        first8Digest d = none ↔ ∀ i : Fin 8, ((limbs32 d) i).val % 2 ^ 31 = 2 ^ 31 - 1 := by
      intro d
      have aux : ∀ (n : ℕ) (y : Fin n → Fin (2 ^ 31)),
          V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) n y = none ↔
          ∀ i : Fin n, (y i).val = 2 ^ 31 - 1 := by
        intro n; induction n with
        | zero => intro y; simp [V2.ZK.Hybrid.Lazy.PrivateDraws.first]
        | succ n ih =>
          intro y
          change (if (V2.ZK.draw baseEquiv (y 0)).isSome then V2.ZK.draw baseEquiv (y 0)
                  else V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw baseEquiv) n (Fin.tail y)) = none ↔ _
          have hdraw0 : (V2.ZK.draw baseEquiv (y 0)).isSome = false ↔ (y 0).val = 2 ^ 31 - 1 := by
            unfold V2.ZK.draw
            have hlim : 2 ^ 31 - 2 ^ 31 % p = 2 ^ 31 - 1 := by decide
            have hlt : (y 0).val < 2 ^ 31 := (y 0).isLt
            by_cases h : (y 0).val < 2 ^ 31 - 2 ^ 31 % p
            · rw [ite_eq_left h]; simp only [Option.isSome_some, Bool.true_eq_false, false_iff]; omega
            · rw [ite_eq_right h]; simp only [Option.isSome_none, true_iff]; omega
          by_cases hs : (V2.ZK.draw baseEquiv (y 0)).isSome
          · simp only [hs, ↓reduceIte]
            constructor
            · intro h; cases h0 : V2.ZK.draw baseEquiv (y 0) <;> simp [h0] at hs h
            · intro hall; exfalso
              have hfalse := hdraw0.mpr (hall 0)
              rw [hfalse] at hs; exact Bool.false_ne_true hs
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, ih]
            have h0eq : (y 0).val = 2 ^ 31 - 1 := hdraw0.mp (Bool.eq_false_iff.mpr hs)
            constructor
            · intro h i; cases i using Fin.cases with
              | zero => exact h0eq
              | succ j => exact h j
            · intro h j; exact h j.succ
      exact aux 8 _
    let S : Finset (Fin 8 → Fin (2 ^ 32)) :=
      Finset.univ.filter (fun v : Fin 8 → Fin (2 ^ 32) => ∀ i : Fin 8, (v i).val % 2 ^ 31 = 2 ^ 31 - 1)
    have hbij : (Finset.univ.filter (fun d : RDigest => first8Digest d = none)).card = S.card := by
      refine Finset.card_bij (fun d _ => limbs32 d) ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hd ⊢
        exact (heq d).mp hd
      · intro a _ b _ hab; exact limbs32.injective hab
      · intro v hv; refine ⟨limbs32.symm v, ?_, limbs32.apply_symm_apply v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hv ⊢
        rw [heq, limbs32.apply_symm_apply]; exact hv
    rw [hbij]
    have hS : S = Fintype.piFinset (fun _ : Fin 8 =>
        Finset.univ.filter (fun w : Fin (2 ^ 32) => w.val % 2 ^ 31 = 2 ^ 31 - 1)) := by
      ext v; simp [S, Fintype.mem_piFinset]
    rw [hS, Fintype.card_piFinset]
    have hpair : (Finset.univ.filter (fun w : Fin (2 ^ 32) => w.val % 2 ^ 31 = 2 ^ 31 - 1)).card = 2 := by
      have hset : Finset.univ.filter (fun w : Fin (2 ^ 32) => w.val % 2 ^ 31 = 2 ^ 31 - 1) =
          {⟨2 ^ 31 - 1, by decide⟩, ⟨2 ^ 32 - 1, by decide⟩} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        have hw := w.isLt; omega
      rw [hset, Finset.card_pair (by decide)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpair]
  have hcard_rd : Fintype.card RDigest = 2 ^ 256 := by
    change Fintype.card (Fin V2.Sound.RO.radix) = 2 ^ 256; rw [Fintype.card_fin]; rfl
  rw [PMF.map_apply, tsum_fintype]
  have heq_f : ∀ d : RDigest, (if none = first8Digest d then (uniformPMF RDigest) d else 0) =
      (if first8Digest d = none then (Fintype.card RDigest : ENNReal)⁻¹ else 0) := by
    intro d; by_cases h : first8Digest d = none
    · rw [ite_eq_left h.symm, ite_eq_left h, uniformPMF_apply]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  have hsum : (∑ d : RDigest, if none = first8Digest d then (uniformPMF RDigest) d else 0) =
      ((Finset.univ.filter (fun d : RDigest => first8Digest d = none)).card : ENNReal) /
        (Fintype.card RDigest : ENNReal) := by
    simp_rw [heq_f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  trans ((Finset.univ.filter (fun d : RDigest => first8Digest d = none)).card : ENNReal) /
      (Fintype.card RDigest : ENNReal)
  · convert hsum
  rw [hcard_one, hcard_rd]
  have hne1 : ((2 ^ 256 : ℕ) : ENNReal) ≠ 0 := by positivity
  have htop1 : ((2 ^ 256 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hne2 : ((2 : ENNReal) ^ 248) ≠ 0 := by positivity
  have htop2 : ((2 : ENNReal) ^ 248) ≠ ⊤ := by finiteness
  rw [ENNReal.div_eq_div_iff hne2 htop2 hne1 htop1, mul_one]
  norm_cast

private theorem modelPairsTape_none_le_gen :
    ∀ n : ℕ,
      ((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)) none ≤
        (n : ENNReal) / (2 : ENNReal) ^ 496 := by
  intro n; induction n with
  | zero =>
    rw [PMF.map_apply, tsum_fintype]
    simp only [modelPairsTape, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, zero_le]
  | succ n ih =>
    have hsplit :
        (uniformPMF (Fin (2 * (n + 1)) → RDigest)).map (modelPairsTape (n + 1) (2 * (n + 1)) le_rfl) =
          (uniformPMF RDigest).bind (fun d0 =>
            (uniformPMF RDigest).bind (fun d1 =>
              match first8Digest d0 with
              | some m => ((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)).map (Option.map (Fin.cons (α := fun _ => M) m))
              | none =>
                match first8Digest d1 with
                | some m => ((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)).map (Option.map (Fin.cons (α := fun _ => M) m))
                | none => PMF.pure none)) := by
      have hf : modelPairsTape (n + 1) (2 * (n + 1)) le_rfl =
          (fun p : RDigest × (Fin (2 * n + 1) → RDigest) =>
            let d0 := p.1
            let d1 := p.2 ⟨0, by omega⟩
            let tail : Fin (2 * n) → RDigest := fun i => p.2 ⟨i.val + 1, by omega⟩
            match first8Digest d0 with
            | some m => (modelPairsTape n (2 * n) le_rfl tail).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest d1 with
              | some m => (modelPairsTape n (2 * n) le_rfl tail).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘
          (fun B : Fin (2 * (n + 1)) → RDigest => (B ⟨0, by omega⟩, fun i : Fin (2 * n + 1) => B ⟨i.val + 1, by omega⟩)) := by
        funext B; rfl
      rw [hf, ← PMF.map_comp, uniform_tail_map (2 * (n + 1)) (2 * n + 1) (by omega), PMF.map_bind]
      congr 1; funext d0
      rw [PMF.map_comp]
      have hcomp : ((fun p : RDigest × (Fin (2 * n + 1) → RDigest) =>
            let d0 := p.1
            let d1 := p.2 ⟨0, by omega⟩
            let tail : Fin (2 * n) → RDigest := fun i => p.2 ⟨i.val + 1, by omega⟩
            match first8Digest d0 with
            | some m => (modelPairsTape n (2 * n) le_rfl tail).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest d1 with
              | some m => (modelPairsTape n (2 * n) le_rfl tail).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘ fun t : Fin (2 * n + 1) → RDigest => (d0, t)) =
          (fun p : RDigest × (Fin (2 * n) → RDigest) =>
            match first8Digest d0 with
            | some m => (modelPairsTape n (2 * n) le_rfl p.2).map (Fin.cons (α := fun _ => M) m)
            | none =>
              match first8Digest p.1 with
              | some m => (modelPairsTape n (2 * n) le_rfl p.2).map (Fin.cons (α := fun _ => M) m)
              | none => none) ∘
          (fun t : Fin (2 * n + 1) → RDigest => (t ⟨0, by omega⟩, fun i : Fin (2 * n) => t ⟨i.val + 1, by omega⟩)) := by
        funext t; rfl
      rw [hcomp, ← PMF.map_comp, uniform_tail_map (2 * n + 1) (2 * n) (by omega), PMF.map_bind]
      congr 1; funext d1
      rw [PMF.map_comp]
      dsimp only [Function.comp_def]
      cases first8Digest d0 with
      | some m =>
        change (uniformPMF (Fin (2 * n) → RDigest)).map
          (Option.map (Fin.cons (α := fun _ => M) m) ∘ modelPairsTape n (2 * n) le_rfl) = _
        rw [← PMF.map_comp]
      | none =>
        cases first8Digest d1 with
        | some m =>
          change (uniformPMF (Fin (2 * n) → RDigest)).map
            (Option.map (Fin.cons (α := fun _ => M) m) ∘ modelPairsTape n (2 * n) le_rfl) = _
          rw [← PMF.map_comp]
        | none =>
          change (uniformPMF (Fin (2 * n) → RDigest)).map (fun _ => none) = PMF.pure none
          simp [PMF.map, Function.comp_def, PMF.bind_const]
    rw [hsplit, PMF.bind_apply]
    have hmap_none (m : M) :
        (((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)).map
          (Option.map (Fin.cons (α := fun _ => M) m))) none =
        ((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)) none := by
      rw [PMF.map_apply, tsum_eq_single none]
      · simp
      · intro b hb; cases b with
        | none => exact absurd rfl hb
        | some v => simp
    have hbound_d0 (d0 : RDigest) :
        ((uniformPMF RDigest).bind (fun d1 =>
          match first8Digest d0 with
          | some m => ((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)).map (Option.map (Fin.cons (α := fun _ => M) m))
          | none =>
            match first8Digest d1 with
            | some m => ((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)).map (Option.map (Fin.cons (α := fun _ => M) m))
            | none => PMF.pure none)) none ≤
          (if first8Digest d0 = none then 1 / (2 : ENNReal) ^ 248 else 0) + (n : ENNReal) / (2 : ENNReal) ^ 496 := by
      rw [PMF.bind_apply]
      cases h0 : first8Digest d0 with
      | some m =>
        simp only [hmap_none, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, reduceCtorEq, ↓reduceIte, zero_add]
        exact ih
      | none =>
        simp only [↓reduceIte]
        have hstep (d1 : RDigest) :
            (uniformPMF RDigest) d1 * ((match first8Digest d1 with
              | some m => ((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)).map (Option.map (Fin.cons (α := fun _ => M) m))
              | none => PMF.pure (none : Option (Fin (n + 1) → M))) none) ≤
            (if none = first8Digest d1 then (uniformPMF RDigest) d1 else 0) +
            (uniformPMF RDigest) d1 * ((n : ENNReal) / (2 : ENNReal) ^ 496) := by
          cases h1 : first8Digest d1 with
          | some m =>
            simp only [hmap_none, reduceCtorEq, ↓reduceIte, zero_add]
            exact mul_le_mul_of_nonneg_left ih zero_le
          | none =>
            simp only [PMF.pure_apply_self, mul_one, ↓reduceIte]
            exact le_self_add
        calc ∑' d1 : RDigest, (uniformPMF RDigest) d1 * ((match first8Digest d1 with
              | some m => ((uniformPMF (Fin (2 * n) → RDigest)).map (modelPairsTape n (2 * n) le_rfl)).map (Option.map (Fin.cons (α := fun _ => M) m))
              | none => PMF.pure (none : Option (Fin (n + 1) → M))) none)
            ≤ ∑' d1 : RDigest, ((if none = first8Digest d1 then (uniformPMF RDigest) d1 else 0) +
                (uniformPMF RDigest) d1 * ((n : ENNReal) / (2 : ENNReal) ^ 496)) :=
              tsum_le_tsum hstep
          _ = (∑' d1 : RDigest, if none = first8Digest d1 then (uniformPMF RDigest) d1 else 0) +
              (∑' d1 : RDigest, (uniformPMF RDigest) d1 * ((n : ENNReal) / (2 : ENNReal) ^ 496)) :=
              tsum_add
          _ = ((uniformPMF RDigest).map first8Digest) none + ((n : ENNReal) / (2 : ENNReal) ^ 496) := by
              rw [PMF.map_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
              congr 1; apply tsum_congr; intro d1
              by_cases h : none = first8Digest d1 <;> simp [h]
          _ = 1 / (2 : ENNReal) ^ 248 + (n : ENNReal) / (2 : ENNReal) ^ 496 := by rw [first8Digest_none_prob]
    calc ∑' d0 : RDigest, (uniformPMF RDigest) d0 * _
        ≤ ∑' d0 : RDigest, (uniformPMF RDigest) d0 *
            ((if first8Digest d0 = none then 1 / (2 : ENNReal) ^ 248 else 0) + (n : ENNReal) / (2 : ENNReal) ^ 496) :=
          tsum_le_tsum (fun d0 => mul_le_mul_of_nonneg_left (hbound_d0 d0) zero_le)
      _ = (∑' d0 : RDigest, (uniformPMF RDigest) d0 * (if first8Digest d0 = none then 1 / (2 : ENNReal) ^ 248 else 0)) +
          (∑' d0 : RDigest, (uniformPMF RDigest) d0 * ((n : ENNReal) / (2 : ENNReal) ^ 496)) := by
          simp_rw [mul_add]; exact tsum_add
      _ = ((uniformPMF RDigest).map first8Digest) none * (1 / (2 : ENNReal) ^ 248) +
          (n : ENNReal) / (2 : ENNReal) ^ 496 := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.map_apply, ← ENNReal.tsum_mul_right]
          congr 1; apply tsum_congr; intro d0
          by_cases h : first8Digest d0 = none
          · rw [ite_eq_left h, ite_eq_left h.symm]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, zero_mul]
      _ = 1 / (2 : ENNReal) ^ 496 + (n : ENNReal) / (2 : ENNReal) ^ 496 := by
          rw [first8Digest_none_prob, one_div,
            ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← pow_add, ← one_div]
      _ = ((n + 1 : ℕ) : ENNReal) / (2 : ENNReal) ^ 496 := by
          rw [← ENNReal.add_div, Nat.cast_add, Nat.cast_one, add_comm]

theorem rustRunning2Block_none_le :
    ((uniformPMF (Fin 16500 → RDigest)).map
      (rustRunningTape 8250 16500 (by decide))) none ≤ (8250 : ENNReal) / (2 : ENNReal) ^ 496 := by
  rw [rustRunning2Block_pmf_eq_modelPairs 8250 16500 (by decide)]
  exact modelPairsTape_none_le_gen 8250

theorem a2_campaign_bound_with_exact_transport :
    V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
      (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 < V2.ZK.dy 130 := by
  have hhi := V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_enclosure.2
  have hslack : (620901 / 10 ^ 45 : ℝ) + (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 < V2.ZK.dy 130 := by
    norm_num [V2.ZK.dy]
  linarith

#print axioms active_row_masks_24_eq_active
#print axioms freeCount_total_8246
#print axioms draw_matches_rustRunningStep
#print axioms apply_hiding_noise_24_full_refines
#print axioms apply_hiding_noise_24_eq_freeMap
#print axioms rustRunning2Block_pmf_eq_modelPairs
#print axioms rustRunning2Block_perm_eq_modelPairs
#print axioms rustRunning_keys_in_expanders
#print axioms rustRunning2Block_none_le
#print axioms a2_campaign_bound_with_exact_transport

end
end V2.ProverRefine3.NK
