import Prover4Base
import MerkleTreeRefine
import CommitC1C2Refine
import TranscriptAndOodRefine
import SumcheckRefine

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.f5w24_verify AspisV2Prover.f5w24_format
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-! ## Module 4b (Part 2): `prove_sumcheck_f5`, `claim_payload`, `empty_rows`,
and `commit_helpers` refinement to `prove_opening`

Completes the semantic / sumcheck / helper-commitment phase of `prove_f5w24_attempt` against
`AspisV2Prover/Funs.lean` (`4dced9af`), landing directly on `f5w24_prover.prove_opening` with
exact transcript states, exact 8,024-byte `sem_bytes` (`c1_root` ++ 28 semantic records), and
exact canonical polynomials `(base_coeffs, d_coeffs, h1_coeffs, h2_coeffs)`.
-/

private theorem array10_len {α : Type} (a : Array α 10#usize) : a.val.length = 10 := a.property
private theorem array17_len {α : Type} (a : Array α 17#usize) : a.val.length = 17 := a.property
private theorem array28_len {α : Type} (a : Array α 28#usize) : a.val.length = 28 := a.property
private theorem array30_len {α : Type} (a : Array α 30#usize) : a.val.length = 30 := a.property
private theorem array1024_len {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

private theorem quintic_one_canon' : CanonF Quintic.ONE := by
  rw [Quintic.ONE]; unfold CanonF CanonM31; decide

private theorem quintic_one_abs' : absF Quintic.ONE = 1 := by
  rw [Quintic.ONE]; simp [absF, limb, absM31, eval5]

private theorem usize_range_next_lt' (i b : Usize) (hlt : i.val < b.val) (hb : b.val ≤ 2 ^ 30) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := b } =
      Result.ok (some i, { start := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega)), «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt_ok : liftFun2 core.cmp.impls.PartialOrdUsize.lt i b = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact hlt
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone i = Result.ok i := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  have hle_max : i.val + (1#usize).val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.max, h] <;> omega
  have hfc : core.iter.range.UScalarStep.forward_checked i 1#usize =
      Result.ok (some (UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega)))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    refine Eq.trans (dite_eq_left hle_max) ?_
    exact congrArg (Result.ok ∘ some) (UScalar.val_eq_imp _ _ rfl)
  rw [hlt_ok, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]

private theorem usize_range_next_eq' (b : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := b, «end» := b } =
      Result.ok (none, { start := b, «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt b b = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem u32_range_next_lt' (i b : U32) (hlt : i.val < b.val) (hb : b.val ≤ 2 ^ 30) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := i, «end» := b } =
      Result.ok (some i, { start := UScalar.ofNatCore (i.val + 1) (by change i.val + 1 < 2 ^ 32; omega), «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.clone.CloneU32
  dsimp only
  have hlt_ok : liftFun2 core.cmp.impls.PartialOrdU32.lt i b = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdU32.lt]; exact hlt
  have hcl : liftFun1 core.clone.impls.CloneU32.clone i = Result.ok i := by
    simp [liftFun1, core.clone.impls.CloneU32.clone]
  have hle_max : i.val + (1#usize).val ≤ UScalar.max .U32 := by
    rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]; change i.val + 1 ≤ _; omega
  have hfc : core.iter.range.UScalarStep.forward_checked i 1#usize =
      Result.ok (some (UScalar.ofNatCore (i.val + 1) (by change i.val + 1 < 2 ^ 32; omega))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    refine Eq.trans (dite_eq_left hle_max) ?_
    exact congrArg (Result.ok ∘ some) (UScalar.val_eq_imp _ _ rfl)
  rw [hlt_ok, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]

private theorem u32_range_next_eq' (b : U32) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := b, «end» := b } =
      Result.ok (none, { start := b, «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.clone.CloneU32
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdU32.lt b b = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdU32.lt]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem array_index_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem array_update_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x := by
  refine ⟨Aeneas.Std.Array.set a i x, by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

private theorem array_index_mut_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_mut_usize a i = Result.ok (a.val[i.val]'hi, fun x => Aeneas.Std.Array.set a i x) := by
  simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hi]

private theorem array_repeat_get {α : Type} {n : Usize} (x : α) (i : ℕ) (hi : i < (Array.repeat n x).val.length) :
    (Array.repeat n x).val[i]'hi = x := by
  have h : (Array.repeat n x).val[i]? = some x := by
    rw [Array.repeat_val, List.getElem?_replicate, ite_eq_left (by simpa [Array.repeat_val] using hi)]
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private theorem vec_deref_val' {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val :=
  Slice.from_val _ _

private theorem rbind_ok {α β : Type} (x : α) (f : α → Result β) : (Result.ok x >>= f) = f x := bind_ok x f
private theorem rbind_lift {α β : Type} (x : α) (f : α → Result β) : (lift x >>= f) = f x := bind_lift x f
private theorem bind_step {α β : Type} {e : Result α} {v : α} {k : α → Result β} {r : Result β}
    (he : e = Result.ok v) (hk : k v = r) : Std.bind e k = r := by
  rw [he, bind_ok]; exact hk
private theorem lift_step {α β : Type} {v : α} {k : α → Result β} {r : Result β}
    (hk : k v = r) : Std.bind (lift v) k = r := by
  rw [bind_lift]; exact hk

private theorem lane_idx_lt {len half l a : ℕ} (hlen : len = 30 * half) (hl : l < 30) (ha : a < half) :
    l * half + a < len := by
  rw [hlen]
  calc l * half + a < l * half + half := Nat.add_lt_add_left ha _
    _ = (l + 1) * half := by rw [Nat.succ_mul]
    _ ≤ 30 * half := Nat.mul_le_mul_right half hl

private theorem lane_idx_hi_lt {len half l a : ℕ} (hlen : len = 30 * (2 * half)) (hl : l < 30) (ha : a < half) :
    l * (2 * half) + half + a < len := by
  rw [hlen]
  have ha2 : half + a < 2 * half := by omega
  calc l * (2 * half) + half + a = l * (2 * half) + (half + a) := by omega
    _ < l * (2 * half) + 2 * half := Nat.add_lt_add_left ha2 _
    _ = (l + 1) * (2 * half) := by ring
    _ ≤ 30 * (2 * half) := Nat.mul_le_mul_right (2 * half) hl

private theorem row_shape_empty_lo (row : U8) (h : row.val ≤ 3) :
    row_shape_f5 row = Result.ok (some (0#u8, 0#usize)) := by
  unfold row_shape_f5
  rw [ite_eq_left (show 0#u8 ≤ row from Nat.zero_le _), ite_eq_left (show row ≤ 3#u8 from h)]

private theorem row_shape_empty_mid (row : U8) (h1 : 5 ≤ row.val) (h2 : row.val ≤ 15) :
    row_shape_f5 row = Result.ok (some (0#u8, 0#usize)) := by
  unfold row_shape_f5
  rw [ite_eq_left (show 0#u8 ≤ row from Nat.zero_le _),
      ite_eq_right (show ¬ row ≤ 3#u8 from by change ¬ row.val ≤ 3; omega),
      ite_eq_left (show 5#u8 ≤ row from h1),
      ite_eq_left (show row ≤ 15#u8 from h2)]

private theorem row_shape_4 : row_shape_f5 4#u8 = Result.ok (some (1#u8, 32#usize)) := by
  unfold row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 4#u8), ite_eq_right (by decide : ¬ 4#u8 ≤ 3#u8),
      ite_eq_right (by decide : ¬ 5#u8 ≤ 4#u8)]
  rfl

private theorem row_shape_16 : row_shape_f5 16#u8 = Result.ok (some (2#u8, 20#usize)) := by
  unfold row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 16#u8), ite_eq_right (by decide : ¬ 16#u8 ≤ 3#u8),
      ite_eq_left (by decide : 5#u8 ≤ 16#u8), ite_eq_right (by decide : ¬ 16#u8 ≤ 15#u8)]
  change Result.ok (some (2#u8, f5w24_format.F_BYTES)) = Result.ok (some (2#u8, 20#usize))
  rw [f5w24_format.F_BYTES]

private theorem row_shape_sc (row : U8) (h1 : 17 ≤ row.val) (h2 : row.val ≤ 26) :
    row_shape_f5 row = Result.ok (some (2#u8, 540#usize)) := by
  unfold row_shape_f5
  rw [ite_eq_left (show 0#u8 ≤ row from Nat.zero_le _),
      ite_eq_right (show ¬ row ≤ 3#u8 from by change ¬ row.val ≤ 3; omega),
      ite_eq_left (show 5#u8 ≤ row from by change 5 ≤ row.val; omega),
      ite_eq_right (show ¬ row ≤ 15#u8 from by change ¬ row.val ≤ 15; omega)]
  split
  · exfalso; change 17 ≤ 4 at h1; omega
  · exfalso; change 17 ≤ 16 at h1; omega
  · exfalso; change 27 ≤ 26 at h2; omega
  · rw [ite_eq_left (show 17#u8 ≤ row from h1), ite_eq_left (show row ≤ 26#u8 from h2), bind_lift]
    refine congrArg (fun x => Result.ok (some (2#u8, x))) (UScalar.val_eq_imp _ _ ?_)
    rw [f5w24_format.SEM_ROUND_COEFFS, f5w24_format.F_BYTES, Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big 540 (by decide))

private theorem row_shape_27 : row_shape_f5 27#u8 = Result.ok (some (3#u8, 2400#usize)) := by
  unfold row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 27#u8), ite_eq_right (by decide : ¬ 27#u8 ≤ 3#u8),
      ite_eq_left (by decide : 5#u8 ≤ 27#u8), ite_eq_right (by decide : ¬ 27#u8 ≤ 15#u8)]
  change (do let i ← lift (Usize.wrapping_mul 4#usize f5w24_format.COLS)
             let i1 ← lift (Usize.wrapping_mul i f5w24_format.F_BYTES)
             Result.ok (some (3#u8, i1))) = Result.ok (some (3#u8, 2400#usize))
  rw [bind_lift, bind_lift]
  refine congrArg (fun x => Result.ok (some (3#u8, x))) (UScalar.val_eq_imp _ _ ?_)
  rw [f5w24_format.COLS, f5w24_format.F_BYTES]
  have h1 : (Usize.wrapping_mul 4#usize 30#usize).val = 120 := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big 120 (by decide))
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def, h1]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big 2400 (by decide))

private theorem flip_here_match (r : U32) :
    (match r with | 6#uscalar => Result.ok true | 7#uscalar => Result.ok true | _ => Result.ok false) =
      Result.ok (decide (r.val = 6 ∨ r.val = 7)) := by
  split
  · rfl
  · rfl
  · rename_i _ h6 h7
    have hne6 : r.val ≠ 6 := fun hv => h6 (UScalar.val_eq_imp _ _ hv)
    have hne7 : r.val ≠ 7 := fun hv => h7 (UScalar.val_eq_imp _ _ hv)
    simp [hne6, hne7]

/-! ### 1. Exact bit-level identities for `succPointF` and `xor12PointF` on partial assignments -/

private theorem succPointF_no_carry (r : ℕ) (hr : r < 10) (pref : Fin (r + 1) → F)
    (a : ℕ) (ha : a + 1 < 2 ^ (9 - r)) :
    succPointF (fun c : Fin 10 => if hc : c.val < r + 1 then pref ⟨c.val, hc⟩ else if a.testBit (9 - c.val) then 1 else 0) =
    (fun c : Fin 10 => if hc : c.val < r + 1 then pref ⟨c.val, hc⟩ else if (a + 1).testBit (9 - c.val) then 1 else 0) := by
  let pt : Fin 10 → F := fun c => if hc : c.val < r + 1 then pref ⟨c.val, hc⟩ else if a.testBit (9 - c.val) then 1 else 0
  have hcarry : ∀ k : ℕ, k ≤ 9 - r →
      succCarry pt k = if (∀ b < k, a.testBit b = true) then 1 else 0 := by
    intro k; induction k with
    | zero => intro _; simp [succCarry]
    | succ k ih =>
      intro hk
      rw [succCarry, dite_eq_left (by omega), ih (by omega)]
      have hge : ¬ (9 - k < r + 1) := by omega
      have h9 : 9 - (9 - k) = k := by omega
      have hptk : pt ⟨9 - k, by omega⟩ = if a.testBit k then 1 else 0 := by
        dsimp only [pt]; rw [dite_eq_right hge, h9]
      rw [hptk]
      by_cases hall : ∀ b < k, a.testBit b = true
      · rw [ite_eq_left hall, mul_one]
        cases hbk : a.testBit k
        · rw [ite_eq_right (by decide : ¬ (false = true))]
          rw [ite_eq_right (fun h => by have := h k (by omega); simp [hbk] at this)]
        · rw [ite_eq_left rfl]
          rw [ite_eq_left (fun b hb => by by_cases h : b = k; exact h ▸ hbk; exact hall b (by omega))]
      · rw [ite_eq_right hall, mul_zero, ite_eq_right (fun h => hall (fun b hb => h b (by omega)))]
  -- Since a + 1 < 2^(9 - r), not all of the low (9 - r) bits of a are 1, so carry at 9 - r is 0!
  have hnot_all : ¬ (∀ b < 9 - r, a.testBit b = true) := by
    intro hall
    have hge : 2 ^ (9 - r) - 1 ≤ a := by
      have hsum : ∀ n : ℕ, (∀ b < n, a.testBit b = true) → 2 ^ n - 1 ≤ a % 2 ^ n := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ihn =>
          intro hn
          have h1 := ihn (fun b hb => hn b (by omega))
          have hbit : a.testBit n = true := hn n (by omega)
          have hmod_eq : a % 2 ^ (n + 1) = a % 2 ^ n + (if a.testBit n then 2 ^ n else 0) := by
            have hdiv : (a / 2 ^ n) % 2 = 1 := by
              rw [Nat.testBit_eq_decide_div_mod_eq] at hbit; simpa using hbit
            have h2 : a % (2 ^ n * 2) = a % 2 ^ n + 2 ^ n * ((a / 2 ^ n) % 2) := by rw [Nat.mod_mul]
            rw [pow_succ, h2, hdiv, hbit]; simp
          rw [hmod_eq, hbit, ite_eq_left rfl, pow_succ]; omega
      have := hsum (9 - r) hall
      have hle : a % 2 ^ (9 - r) ≤ a := Nat.mod_le a _
      omega
    omega
  have hcarry_hi : ∀ k : ℕ, 9 - r ≤ k → k ≤ 9 → succCarry pt k = 0 := by
    intro k hk1 hk2
    have h0 : succCarry pt (9 - r) = 0 := by rw [hcarry (9 - r) le_rfl, ite_eq_right hnot_all]
    induction k with
    | zero =>
      have hzr : 9 - r = 0 := by omega
      rw [hzr] at h0; exact h0
    | succ k ih =>
      by_cases he : k + 1 = 9 - r
      · rwa [he]
      · rw [succCarry, dite_eq_left (by omega), ih (by omega) (by omega), mul_zero]
  funext c; unfold succPointF
  by_cases hc : c.val < r + 1
  · have hc0 : succCarry pt (9 - c.val) = 0 := hcarry_hi (9 - c.val) (by omega) (by omega)
    change pt c + succCarry pt (9 - c.val) - 2 * (pt c * succCarry pt (9 - c.val)) = _
    rw [hc0]; dsimp only [pt]; simp [hc]
  · have hlt : 9 - c.val < 9 - r := by omega
    change pt c + succCarry pt (9 - c.val) - 2 * (pt c * succCarry pt (9 - c.val)) = _
    rw [hcarry (9 - c.val) (by omega)]
    have hptc : pt c = if a.testBit (9 - c.val) then 1 else 0 := by dsimp only [pt]; rw [dite_eq_right hc]
    rw [hptc, dite_eq_right hc]
    -- Bit b of (a + 1) equals a.testBit b XOR (∀ j < b, a.testBit j = true)
    have hadd1_bit : ∀ (x b : ℕ), (x + 1).testBit b = xor (x.testBit b) (decide (∀ j < b, x.testBit j = true)) := by
      intro x b; induction b generalizing x with
      | zero => simp [Nat.testBit_zero]; cases Nat.mod_two_eq_zero_or_one x with | inl h => simp [h, Nat.add_mod] | inr h => simp [h, Nat.add_mod]
      | succ b ih =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        by_cases hodd : x % 2 = 1
        · have hx0 : x.testBit 0 = true := by simp [Nat.testBit_zero, hodd]
          have hdiv : (x + 1) / 2 = x / 2 + 1 := by omega
          rw [hdiv, ih (x / 2)]
          congr 1; apply decide_eq_decide.mpr
          constructor
          · intro h j hj; cases j with | zero => exact hx0 | succ j => rw [Nat.testBit_succ]; exact h j (by omega)
          · intro h j hj; have := h (j + 1) (by omega); rwa [Nat.testBit_succ] at this
        · have hev : x % 2 = 0 := by omega
          have hx0 : x.testBit 0 = false := by simp [Nat.testBit_zero, hev]
          have hdiv : (x + 1) / 2 = x / 2 := by omega
          rw [hdiv]
          have hfalse : ¬ (∀ j < b + 1, x.testBit j = true) := fun h => by have := h 0 (by omega); simp [hx0] at this
          rw [decide_eq_false hfalse, Bool.xor_false]
    rw [hadd1_bit a (9 - c.val)]
    by_cases hall : ∀ j < 9 - c.val, a.testBit j = true
    · rw [ite_eq_left hall, decide_eq_true hall]
      cases hb : a.testBit (9 - c.val)
      · simp
      · simp; ring
    · rw [ite_eq_right hall, decide_eq_false hall]
      cases hb : a.testBit (9 - c.val) <;> simp

private theorem xor12_partial_eq (r : ℕ) (hr : r < 10) (pref : Fin (r + 1) → F)
    (a : ℕ) (_ha : a < 2 ^ (9 - r)) :
    let flips : ℕ := (if r < 6 then 8 else 0) + (if r < 7 then 4 else 0)
    xor12PointF (fun c : Fin 10 => if hc : c.val < r + 1 then pref ⟨c.val, hc⟩ else if a.testBit (9 - c.val) then 1 else 0) =
    (fun c : Fin 10 =>
      if hc : c.val < r + 1 then (if c.val = 6 ∨ c.val = 7 then 1 - pref ⟨c.val, hc⟩ else pref ⟨c.val, hc⟩)
      else if (a ^^^ flips).testBit (9 - c.val) then 1 else 0) := by
  dsimp only; funext c; unfold xor12PointF
  by_cases hc : c.val < r + 1
  · simp only [dite_eq_left hc]
  · simp only [dite_eq_right hc]
    have hflips_bit : ∀ b : ℕ, ((if r < 6 then 8 else 0) + (if r < 7 then 4 else 0)).testBit b =
        decide ((b = 3 ∧ r < 6) ∨ (b = 2 ∧ r < 7)) := by
      intro b
      by_cases h6 : r < 6
      · have h7 : r < 7 := by omega
        simp only [h6, h7, ↓reduceIte, show (8 : ℕ) + 4 = 12 by decide]
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | rfl | rfl | hge
        · decide
        · decide
        · decide
        · decide
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 12 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) hge))]
          simp [show b ≠ 2 by omega, show b ≠ 3 by omega]
      · by_cases h7 : r < 7
        · simp only [h6, h7, ↓reduceIte, zero_add]
          rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | rfl | hge
          · decide
          · decide
          · decide
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hge))]
            simp [show b ≠ 2 by omega]
        · simp [h6, h7]
    rw [Nat.testBit_xor, hflips_bit (9 - c.val)]
    by_cases h67 : c.val = 6 ∨ c.val = 7
    · rw [ite_eq_left h67]
      have hcond : (9 - c.val = 3 ∧ r < 6) ∨ (9 - c.val = 2 ∧ r < 7) := by rcases h67 with h | h <;> omega
      rw [decide_eq_true hcond]; cases a.testBit (9 - c.val) <;> simp
    · rw [ite_eq_right h67]
      have hcond : ¬ ((9 - c.val = 3 ∧ r < 6) ∨ (9 - c.val = 2 ∧ r < 7)) := by omega
      rw [decide_eq_false hcond]; cases a.testBit (9 - c.val) <;> simp

/-! ### 2. `prove_sumcheck_f5` headline refinement -/

/-- Unique degree-≤27 polynomial coefficients matching `vals : Fin 28 → F` on `0, 1, ..., 27`. -/
def interp28 (vals : Fin 28 → F) : Fin 28 → F :=
  if h : ∃ c : Fin 28 → F, ∀ t : Fin 28, evalPoly28 c (t.val : F) = vals t then
    Classical.choose h
  else fun _ => 0

/-- Exact 10-round Fiat-Shamir sumcheck transcript recursion (rows `17..26`). -/
def sumcheckTrace (O : Bytes → Block)
    (cols : f5w24_prover.ColumnsRef) (d : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wide : Fin 17 → F) (st0 : Block) :
    (k : ℕ) → k ≤ 10 → Block × Bytes × (Fin k → F)
  | 0, _ => (st0, [], Fin.elim0)
  | k + 1, hk =>
    let (st, bs, pref) := sumcheckTrace O cols d termFn wide st0 k (by omega)
    let vals : Fin 28 → F := fun t => sumcheckRoundEval cols d termFn wide k (by omega) pref (t.val : F)
    let coeffF : Fin 28 → F := interp28 vals
    let encF (x : F) : Bytes :=
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis x i).val)).flatten
    let payload : Bytes :=
      encF (coeffF 0) ++ (List.ofFn (fun j : Fin 26 => encF (coeffF ⟨j.val + 2, by omega⟩))).flatten
    let recBytes : Bytes := [2] ++ le32 540 ++ payload
    let absorbed := O (octets (value st) ++ [0, (160 + (17 + k)).toUInt8] ++ recBytes)
    let xk : F := RO.reduce sampleBasis (value (O (octets (value absorbed) ++ [1])))
    let st1 := O (octets (value absorbed) ++ [2])
    (st1, bs ++ recBytes, fun c : Fin (k + 1) => if hc : c.val < k then pref ⟨c.val, hc⟩ else xk)

private theorem sumcheckTrace_zero (O : Bytes → Block)
    (cols : f5w24_prover.ColumnsRef) (d : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wide : Fin 17 → F) (st0 : Block) (hk : 0 ≤ 10) :
    sumcheckTrace O cols d termFn wide st0 0 hk = (st0, [], Fin.elim0) := rfl

private theorem sumcheckTrace_succ (O : Bytes → Block)
    (cols : f5w24_prover.ColumnsRef) (d : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wide : Fin 17 → F) (st0 : Block) (k : ℕ) (hk : k + 1 ≤ 10) :
    sumcheckTrace O cols d termFn wide st0 (k + 1) hk =
      let (st, bs, pref) := sumcheckTrace O cols d termFn wide st0 k (by omega)
      let vals : Fin 28 → F := fun t => sumcheckRoundEval cols d termFn wide k (by omega) pref (t.val : F)
      let coeffF : Fin 28 → F := interp28 vals
      let encF (x : F) : Bytes :=
        (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis x i).val)).flatten
      let payload : Bytes :=
        encF (coeffF 0) ++ (List.ofFn (fun j : Fin 26 => encF (coeffF ⟨j.val + 2, by omega⟩))).flatten
      let recBytes : Bytes := [2] ++ le32 540 ++ payload
      let absorbed := O (octets (value st) ++ [0, (160 + (17 + k)).toUInt8] ++ recBytes)
      let xk : F := RO.reduce sampleBasis (value (O (octets (value absorbed) ++ [1])))
      let st1 := O (octets (value absorbed) ++ [2])
      (st1, bs ++ recBytes, fun c : Fin (k + 1) => if hc : c.val < k then pref ⟨c.val, hc⟩ else xk) := rfl

private theorem sumcheckTrace_congr (O : Bytes → Block) (cols : f5w24_prover.ColumnsRef)
    (d : Fin 1024 → F) (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wide : Fin 17 → F) (st0 : Block) {m n : ℕ} (hm : m ≤ 10) (hn : n ≤ 10) (h : m = n) :
    (sumcheckTrace O cols d termFn wide st0 m hm).1 = (sumcheckTrace O cols d termFn wide st0 n hn).1 ∧
    (sumcheckTrace O cols d termFn wide st0 m hm).2.1 = (sumcheckTrace O cols d termFn wide st0 n hn).2.1 ∧
    ∀ i (hi : i < m), (sumcheckTrace O cols d termFn wide st0 m hm).2.2 ⟨i, hi⟩ =
      (sumcheckTrace O cols d termFn wide st0 n hn).2.2 ⟨i, h ▸ hi⟩ := by
  subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem mlePartial_linear' (f : Fin 1024 → F) (r : ℕ) (hr : r < 10)
    (pref : Fin r → F) (x : F) (a : ℕ) (ha : a < 2 ^ (9 - r)) :
    mlePartial f (r + 1) (by omega)
      (fun c : Fin (r + 1) => if hc : c.val < r then pref ⟨c.val, hc⟩ else x) a =
    mlePartial f r (by omega) pref a +
      x * (mlePartial f r (by omega) pref (a + 2 ^ (9 - r)) - mlePartial f r (by omega) pref a) := by
  unfold mlePartial mleEval
  have hterm : ∀ row : Fin 1024,
      mleWeight (fun c : Fin 10 =>
        if hc : c.val < r + 1 then (if h1 : c.val < r then pref ⟨c.val, h1⟩ else x)
        else if a.testBit (9 - c.val) then 1 else 0) row.val =
      (1 - x) * mleWeight (fun c : Fin 10 =>
        if hc : c.val < r then pref ⟨c.val, hc⟩
        else if a.testBit (9 - c.val) then 1 else 0) row.val +
      x * mleWeight (fun c : Fin 10 =>
        if hc : c.val < r then pref ⟨c.val, hc⟩
        else if (a + 2 ^ (9 - r)).testBit (9 - c.val) then 1 else 0) row.val := by
    intro row
    let c_r : Fin 10 := ⟨r, hr⟩
    have hsplit : ∀ (q : Fin 10 → F),
        mleWeight q row.val =
          (if row.val.testBit (9 - r) then q c_r else 1 - q c_r) *
          ∏ c ∈ Finset.univ.erase c_r, if row.val.testBit (9 - c.val) then q c else 1 - q c := by
      intro q; unfold mleWeight; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ c_r)).symm
    rw [hsplit, hsplit, hsplit]
    have hbit_a : a.testBit (9 - r) = false := Nat.testBit_lt_two_pow ha
    have hbit_a1 : (a + 2 ^ (9 - r)).testBit (9 - r) = true := by
      rw [add_comm, show 2 ^ (9 - r) + a = 2 ^ (9 - r) * 1 + a by ring,
          Nat.testBit_two_pow_mul_add 1 ha]; simp
    have hrest_eq : ∀ (a' : ℕ), (∀ c : Fin 10, r < c.val → a'.testBit (9 - c.val) = a.testBit (9 - c.val)) →
        ∏ c ∈ Finset.univ.erase c_r,
          (if row.val.testBit (9 - c.val) then
            (if hc : c.val < r then pref ⟨c.val, hc⟩ else if a'.testBit (9 - c.val) then 1 else 0)
           else 1 - (if hc : c.val < r then pref ⟨c.val, hc⟩ else if a'.testBit (9 - c.val) then 1 else 0)) =
        ∏ c ∈ Finset.univ.erase c_r,
          (if row.val.testBit (9 - c.val) then
            (if hc : c.val < r + 1 then (if h1 : c.val < r then pref ⟨c.val, h1⟩ else x)
             else if a.testBit (9 - c.val) then 1 else 0)
           else 1 - (if hc : c.val < r + 1 then (if h1 : c.val < r then pref ⟨c.val, h1⟩ else x)
             else if a.testBit (9 - c.val) then 1 else 0)) := by
      intro a' ha'; apply Finset.prod_congr rfl; intro c hc
      have hne : c.val ≠ r := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
      by_cases hlt : c.val < r
      · simp [hlt, show c.val < r + 1 by omega]
      · have hgt : r < c.val := by omega
        simp [hlt, show ¬ c.val < r + 1 by omega, ha' c hgt]
    have h1 := hrest_eq a (fun _ _ => rfl)
    have h2 := hrest_eq (a + 2 ^ (9 - r)) (fun c hgt => by
      rw [add_comm, show 2 ^ (9 - r) + a = 2 ^ (9 - r) * 1 + a by ring,
          Nat.testBit_two_pow_mul_add 1 ha]; simp [show 9 - c.val < 9 - r by omega])
    rw [h1, h2]
    simp only [c_r, lt_self_iff_false, ↓reduceDIte, show r < r + 1 by omega, hbit_a, hbit_a1,
      Bool.false_eq_true, ↓reduceIte]
    cases row.val.testBit (9 - r) <;> simp
  simp_rw [hterm, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ (q : Fin 10 → F), ∑ row : Fin 1024, (1 - x) * mleWeight q row.val * f row =
      (1 - x) * ∑ row : Fin 1024, mleWeight q row.val * f row := by
    intro q; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro row _; ring
  have h2 : ∀ (q : Fin 10 → F), ∑ row : Fin 1024, x * mleWeight q row.val * f row =
      x * ∑ row : Fin 1024, mleWeight q row.val * f row := by
    intro q; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro row _; ring
  rw [h1, h2]; ring

attribute [local irreducible] sumcheckTrace

private theorem basis_value_sd {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f) ^ i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]
  rfl

private theorem quinticBytes_eq_encF (q : Quintic) (hq : CanonF q) :
    quinticBytes q = (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (absF q) i).val)).flatten := by
  have hcoords : ∀ i : Fin 5, (Payload.quinticBasis (absF q) i).val = (limb q i.val).val := by
    intro i
    have hpb : Payload.quinticBasis (absF q) = fun j : Fin 5 => absM31 (limb q j.val) := by
      apply Payload.quinticBasis.symm.injective
      rw [Equiv.symm_apply_apply, Payload.quinticBasis, basis_value_sd]
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
        pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      unfold absF eval5; simp only [← add_assoc]
    rw [hpb]; unfold absM31
    have hc : CanonM31 (limb q i.val) := by
      fin_cases i; exact hq.1; exact hq.2.1; exact hq.2.2.1; exact hq.2.2.2.1; exact hq.2.2.2.2
    exact ZMod.val_natCast_of_lt hc
  unfold quinticBytes
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    Fin.val_zero, Fin.val_succ, hcoords, List.append_assoc]

private theorem poly28_unique_gen {K : Type*} [CommRing K] [IsDomain K]
    (v : Fin 28 → K) (hinj : Function.Injective v)
    (c₁ c₂ : Fin 28 → K)
    (hmatch : ∀ t : Fin 28, (∑ k : Fin 28, c₁ k * (v t) ^ k.val) = (∑ k : Fin 28, c₂ k * (v t) ^ k.val)) :
    ∀ j : Fin 28, c₁ j = c₂ j := by
  let P : Polynomial K := ∑ k : Fin 28, Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val
  have hcoeff : ∀ j : Fin 28, P.coeff j.val = c₁ j - c₂ j := fun j => by
    change (Polynomial.lcoeff K j.val) (∑ k : Fin 28, Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val) = _
    rw [map_sum, Finset.sum_eq_single j]
    · change (Polynomial.C (c₁ j - c₂ j) * Polynomial.X ^ j.val).coeff j.val = _
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hne
      change (Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val).coeff j.val = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm (Fin.val_ne_of_ne hne))]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hdeg : P.natDegree < 28 := by
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.natDegree_zero]; decide
    · rw [Polynomial.natDegree_lt_iff_degree_lt hP0]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 28)]
      intro k _
      calc (Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val).degree
          ≤ (Polynomial.C (c₁ k - c₂ k)).degree + (Polynomial.X ^ k.val).degree := Polynomial.degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + (k.val : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
        _ = (k.val : WithBot ℕ) := zero_add _
        _ < (28 : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.isLt
  have hroots : ∀ t : Fin 28, P.eval (v t) = 0 := fun t => by
    change (Polynomial.evalRingHom (v t)) (∑ k : Fin 28, Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val) = 0
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hmatch t)
  have hP0 : P = 0 := by
    by_contra hne
    have hcard : (Finset.univ.image v).card ≤ P.roots.card := by
      have hsub : (Finset.univ.image v).val ⊆ P.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        obtain ⟨t, _, rfl⟩ := hx
        exact (Polynomial.mem_roots hne).mpr (hroots t)
      exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    have h28 : (Finset.univ.image v).card = 28 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hle := Polynomial.card_roots' P
    omega
  intro j
  have := hcoeff j
  rw [hP0, Polynomial.coeff_zero] at this
  exact sub_eq_zero.mp this.symm

private theorem poly28_unique_eq_interp28 (c vals : Fin 28 → F)
    (hmatch : ∀ t : Fin 28, evalPoly28 c (t.val : F) = vals t) :
    ∀ j : Fin 28, c j = interp28 vals j := by
  have hinj : Function.Injective (fun t : Fin 28 => (t.val : F)) := by
    intro a b hab
    have hnat : (a.val : M) = (b.val : M) := (algebraMap M F).injective (by simpa using hab)
    have hza := congrArg ZMod.val hnat
    rw [ZMod.val_natCast, ZMod.val_natCast] at hza
    exact Fin.ext (by have := a.isLt; have := b.isLt; change a.val % 2147483647 = b.val % 2147483647 at hza; omega)
  have hex : ∃ c' : Fin 28 → F, ∀ t : Fin 28, evalPoly28 c' (t.val : F) = vals t := ⟨c, hmatch⟩
  unfold interp28; rw [dite_eq_left hex]
  exact poly28_unique_gen (fun t : Fin 28 => (t.val : F)) hinj c (Classical.choose hex)
    (fun t => (hmatch t).trans (Classical.choose_spec hex t).symm)

/-- **Headline `prove_sumcheck_f5` refinement**: under `TerminalF5W24Spec`, `SumcheckDeg27`, and the
initial hypercube-sum identity, `prove_sumcheck_f5` never fails, produces exact canonical
`(alpha, final_val)` matching `sumcheckTrace` and `sumcheckIntegrand`, and appends the exact
10 × 545 = 5,450 encoded round bytes. -/
theorem prove_sumcheck_f5_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hclr : VecClearSpec)
    (state : Block) (sem_bytes : alloc.vec.Vec U8) (hsem_len : sem_bytes.val.length ≤ 10000)
    (initial_claim : Quintic) (hinit_c : CanonF initial_claim)
    (cols : f5w24_prover.ColumnsRef) (hcols : ColumnsRefCanon cols)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (hterm : TerminalF5W24Spec pub termFn)
    (wide : Array Quintic 17#usize)
    (hwide : ∀ j : Fin 17, CanonF (wide.val[j.val]'(by rw [array17_len]; exact j.isLt)))
    (d_coeffs : Array Quintic 1024#usize)
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (hdeg : SumcheckDeg27 cols
      (fun j => absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))) termFn
      (fun j => absF (wide.val[j.val]'(by rw [array17_len]; exact j.isLt))))
    (hinit_val : absF initial_claim =
      ∑ a ∈ Finset.range 1024,
        sumcheckIntegrand cols
          (fun j => absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))) termFn
          (fun j => absF (wide.val[j.val]'(by rw [array17_len]; exact j.isLt)))
          (fun c : Fin 10 => if a.testBit (9 - c.val) then 1 else 0)) :
    let df := fun j : Fin 1024 => absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
    let wf := fun j : Fin 17 => absF (wide.val[j.val]'(by rw [array17_len]; exact j.isLt))
    let (st_final, rec_bytes, alpha_spec) := sumcheckTrace O cols df termFn wf state 10 le_rfl
    ∃ (alpha : Array Quintic 10#usize) (final_val : Quintic) (bytes1 : alloc.vec.Vec U8),
      f5w24_prover.prove_sumcheck_f5 inst hash state sem_bytes initial_claim cols pub wide d_coeffs =
        Result.ok (core.result.Result.Ok (alpha, final_val), st_final, bytes1) ∧
      (∀ i : Fin 10, CanonF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
      (∀ i : Fin 10, absF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt)) = alpha_spec i) ∧
      CanonF final_val ∧
      absF final_val = sumcheckIntegrand cols df termFn wf alpha_spec ∧
      ProverRefine2.bytes bytes1.val = ProverRefine2.bytes sem_bytes.val ++ rec_bytes := by
  dsimp only
  let df : Fin 1024 → F := fun j => absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
  let wf : Fin 17 → F := fun j => absF (wide.val[j.val]'(by rw [array17_len]; exact j.isLt))
  obtain ⟨tables0, htab0_ok, htab0_inv⟩ := folded_f5_new_refines cols hcols
  -- Helper: inner loop 3 sets point[round+1+bit] = bit(assignment, remaining - 1 - bit)
  have hset_bits : ∀ (round remaining : U32) (hr : round.val < 10) (hrem : remaining.val = 9 - round.val)
      (assign : Usize) (ha : assign.val < 2 ^ remaining.val) (pt0 : Array Quintic 10#usize)
      (hpt0_c : ∀ i : Fin 10, CanonF (pt0.val[i.val]'(by rw [array10_len]; exact i.isLt))),
      ∃ pt1 : Array Quintic 10#usize,
        f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0
          { start := 0#u32, «end» := remaining } pt0 round remaining assign = Result.ok pt1 ∧
        (∀ i : Fin 10, CanonF (pt1.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
        (∀ i : Fin 10, i.val ≤ round.val →
          pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt0.val[i.val]'(by rw [array10_len]; exact i.isLt)) ∧
        ∀ i : Fin 10, round.val < i.val →
          absF (pt1.val[i.val]'(by rw [array10_len]; exact i.isLt)) = if assign.val.testBit (9 - i.val) then 1 else 0 := by
    intro round remaining hr hrem assign ha pt0 hpt0_c
    have hloop3 : ∀ (k : ℕ) (bit : U32) (_ : bit.val + k = remaining.val) (cur : Array Quintic 10#usize)
        (hcur_c : ∀ i : Fin 10, CanonF (cur.val[i.val]'(by rw [array10_len]; exact i.isLt)))
        (hlo : ∀ i : Fin 10, i.val ≤ round.val →
          cur.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt0.val[i.val]'(by rw [array10_len]; exact i.isLt))
        (hmid : ∀ i : Fin 10, round.val < i.val → i.val < round.val + 1 + bit.val →
          absF (cur.val[i.val]'(by rw [array10_len]; exact i.isLt)) = if assign.val.testBit (9 - i.val) then 1 else 0),
        ∃ pt1 : Array Quintic 10#usize,
          f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0
            { start := bit, «end» := remaining } cur round remaining assign = Result.ok pt1 ∧
          (∀ i : Fin 10, CanonF (pt1.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
          (∀ i : Fin 10, i.val ≤ round.val →
            pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt0.val[i.val]'(by rw [array10_len]; exact i.isLt)) ∧
          ∀ i : Fin 10, round.val < i.val →
            absF (pt1.val[i.val]'(by rw [array10_len]; exact i.isLt)) = if assign.val.testBit (9 - i.val) then 1 else 0 := by
      intro k; induction k with
      | zero =>
        intro bit hbk cur hcur_c hlo hmid
        have hbe : bit = remaining := UScalar.val_eq_imp _ _ (by omega)
        subst hbe
        refine ⟨cur, ?_, hcur_c, hlo, fun i hi => hmid i hi (by omega)⟩
        unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0.body
        rw [u32_range_next_eq', prod_bind_ok, bind_ok]
      | succ k ih3 =>
        intro bit hbk cur hcur_c hlo hmid
        have hblt : bit.val < remaining.val := by omega
        let bit1 : U32 := UScalar.ofNatCore (bit.val + 1) (by change bit.val + 1 < 2 ^ 32; omega)
        have hnext := u32_range_next_lt' bit remaining hblt (by omega)
        let coord := UScalar.cast .Usize (U32.wrapping_add (U32.wrapping_add round 1#u32) bit)
        have hcoord : coord.val = round.val + 1 + bit.val := by
          have h1 : (U32.wrapping_add round 1#u32).val = round.val + 1 := u32_add_no_wrap _ _ (by change round.val + 1 < _; omega)
          have h2 : (U32.wrapping_add (U32.wrapping_add round 1#u32) bit).val = round.val + 1 + bit.val := by
            rw [u32_add_no_wrap (U32.wrapping_add round 1#u32) bit (by rw [h1]; omega), h1]
          unfold coord; rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by rw [h2]; omega)), h2]
        let sh := U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) bit
        have hsh : sh.val = remaining.val - 1 - bit.val := by
          have h1 : (U32.wrapping_sub remaining 1#u32).val = remaining.val - 1 := u32_sub_no_wrap _ _ (by change 1 ≤ remaining.val; omega)
          unfold sh; rw [u32_sub_no_wrap _ _ (by rw [h1]; omega), h1]
        let bval := Usize.wrapping_shr assign sh &&& 1#usize
        have hbval : bval.val = if assign.val.testBit (9 - coord.val) then 1 else 0 := by
          have hsh_lt : sh.val < UScalarTy.Usize.numBits := by
            rw [hsh]; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
          have hshr : (Usize.wrapping_shr assign sh).val = assign.val / 2 ^ sh.val := by
            change (assign.bv >>> (sh.val % UScalarTy.Usize.numBits)).toNat = _
            rw [Nat.mod_eq_of_lt hsh_lt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
          have hand : (Usize.wrapping_shr assign sh &&& 1#usize).val = (assign.val / 2 ^ sh.val) % 2 := by
            have h1 : ∀ a b : Usize, (a &&& b).val = a.val &&& b.val := fun a b => BitVec.toNat_and a.bv b.bv
            rw [h1, hshr]
            change (assign.val / 2 ^ sh.val) &&& (2 ^ 1 - 1) = _
            rw [Nat.and_two_pow_sub_one_eq_mod, pow_one]
          unfold bval; rw [hand, show sh.val = 9 - coord.val by omega]
          cases htb : assign.val.testBit (9 - coord.val)
          · have h0 : (assign.val / 2 ^ (9 - coord.val)) % 2 = 0 := by
              rw [Nat.testBit_eq_decide_div_mod_eq] at htb; simp at htb; omega
            simp [h0]
          · have h1 : (assign.val / 2 ^ (9 - coord.val)) % 2 = 1 := by
              rw [Nat.testBit_eq_decide_div_mod_eq] at htb; simpa using htb
            simp [h1]
        let qv : Quintic := if bval = 1#usize then Quintic.ONE else Quintic.ZERO
        have hqv_c : CanonF qv := by unfold qv; split_ifs <;> [exact quintic_one_canon'; exact quintic_zero_canon]
        have hqv_a : absF qv = if assign.val.testBit (9 - coord.val) then 1 else 0 := by
          unfold qv; cases htb : assign.val.testBit (9 - coord.val)
          · have hne : bval ≠ 1#usize := fun h => by have := congrArg UScalar.val h; rw [hbval, htb] at this; simp at this
            rw [ite_eq_right hne, quintic_zero_abs]; simp
          · have heq : bval = 1#usize := UScalar.val_eq_imp _ _ (by rw [hbval, htb]; rfl)
            rw [ite_eq_left heq, quintic_one_abs']; simp
        obtain ⟨cur1, hup, hcur1_v⟩ := array_update_ok' cur coord qv (by rw [array10_len]; omega)
        have hcur1_at : ∀ (k' : ℕ) (hk' : k' < 10),
            cur1.val[k']'(by rw [array10_len]; exact hk') = if k' = coord.val then qv else cur.val[k']'(by rw [array10_len]; exact hk') := by
          intro k' hk'; by_cases hkc : k' = coord.val
          · subst hkc; simp [hcur1_v]
          · rw [ite_eq_right hkc]; simp only [hcur1_v]; exact List.getElem_set_ne (Ne.symm hkc) _
        obtain ⟨pt1, hrest, cpt1, hlo1, hhi1⟩ := ih3 bit1 (by change bit.val + 1 + k = remaining.val; omega) cur1
          (fun i => by rw [hcur1_at i.val i.isLt]; split_ifs <;> [exact hqv_c; exact hcur_c i])
          (fun i hi => by rw [hcur1_at i.val i.isLt, ite_eq_right (by omega)]; exact hlo i hi)
          (fun i hi1 hi2 => by
            rw [hcur1_at i.val i.isLt]
            by_cases hic : i.val = coord.val
            · rw [ite_eq_left hic, hqv_a, hic]
            · rw [ite_eq_right hic]; exact hmid i hi1 (by change i.val < round.val + 1 + (bit.val + 1) at hi2; omega))
        refine ⟨pt1, ?_, cpt1, hlo1, hhi1⟩
        have hbody : f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0.body round remaining assign
            { start := bit, «end» := remaining } cur =
            Result.ok (ControlFlow.cont ({ start := bit1, «end» := remaining }, cur1)) := by
          unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift]
          dsimp only [coord, sh, bval, qv] at hup ⊢
          by_cases hbv : Usize.wrapping_shr assign (U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) bit) &&& 1#usize = 1#usize
          · rw [ite_eq_left hbv] at hup; rw [ite_eq_left hbv, bind_ok, hup, bind_ok]
          · rw [ite_eq_right hbv] at hup; rw [ite_eq_right hbv, bind_ok, hup, bind_ok]
        unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
    exact hloop3 remaining.val 0#u32 (by simp) pt0 hpt0_c (fun _ _ => rfl) (fun _ h1 h2 => by simp at h2; omega)
  -- Helper: loop 4 encodes poly[2..28) into payload
  have hser_poly : ∀ (poly : Array Quintic 28#usize) (p0 : alloc.vec.Vec U8) (hp0 : p0.val.length = 20),
      ∃ pout : alloc.vec.Vec U8,
        f5w24_prover.prove_sumcheck_f5_loop0_loop1 { start := 2#usize, «end» := 28#usize } poly p0 = Result.ok pout ∧
        pout.val.length = 540 ∧
        ProverRefine2.bytes pout.val = ProverRefine2.bytes p0.val ++
          (List.ofFn (fun j : Fin 26 => quinticBytes (poly.val[j.val + 2]'(by rw [array28_len]; omega)))).flatten := by
    intro poly p0 hp0
    have hloop4 : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 28) (_ : 2 ≤ k.val)
        (cur : alloc.vec.Vec U8) (hclen : cur.val.length = 20 + 20 * (k.val - 2)),
        ∃ pout : alloc.vec.Vec U8,
          f5w24_prover.prove_sumcheck_f5_loop0_loop1 { start := k, «end» := 28#usize } poly cur = Result.ok pout ∧
          pout.val.length = 540 ∧
          ProverRefine2.bytes pout.val = ProverRefine2.bytes cur.val ++
            (List.ofFn (fun j : Fin rem => quinticBytes (poly.val[k.val + j.val]'(by rw [array28_len]; omega)))).flatten := by
      intro rem; induction rem with
      | zero =>
        intro k hk _ cur hclen
        have hke : k = 28#usize := UScalar.val_eq_imp _ _ (by change k.val = 28; omega)
        subst hke
        refine ⟨cur, ?_, by omega, by simp⟩
        unfold f5w24_prover.prove_sumcheck_f5_loop0_loop1; rw [loop]; dsimp only
        unfold f5w24_prover.prove_sumcheck_f5_loop0_loop1.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro k hk hk2 cur hclen
        have hklt : k.val < 28 := by omega
        let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt' k 28#usize (by change k.val < 28; exact hklt) (by decide)
        have hgk := array_index_ok' poly k (by rw [array28_len]; exact hklt)
        obtain ⟨ba, hba_ok, hba_b⟩ := f_to_le_bytes (poly.val[k.val]'(by rw [array28_len]; exact hklt))
        obtain ⟨cur1, hext, hcur1_v⟩ := vec_extend_u8 cur (Array.to_slice ba)
          (by rw [Array.val_to_slice, ba.property]; change cur.val.length + 20 ≤ 2 ^ 30; omega)
        have hcur1_len : cur1.val.length = 20 + 20 * (k1.val - 2) := by
          rw [hcur1_v, List.length_append, Array.val_to_slice, ba.property]
          change cur.val.length + 20 = 20 + 20 * (k.val + 1 - 2); omega
        obtain ⟨pout, hrest, hpl, hpb⟩ := ih k1 (by change k.val + 1 + rem = 28; omega) (by change 2 ≤ k.val + 1; omega) cur1 hcur1_len
        refine ⟨pout, ?_, hpl, ?_⟩
        · have hbody : f5w24_prover.prove_sumcheck_f5_loop0_loop1.body poly { start := k, «end» := 28#usize } cur =
              Result.ok (ControlFlow.cont ({ start := k1, «end» := 28#usize }, cur1)) := by
            unfold f5w24_prover.prove_sumcheck_f5_loop0_loop1.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [hgk, bind_ok, hba_ok, bind_ok, bind_lift, hext, bind_ok]
          unfold f5w24_prover.prove_sumcheck_f5_loop0_loop1; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · rw [hpb, hcur1_v, bytes_append, Array.val_to_slice, hba_b, List.ofFn_succ, List.flatten_cons, List.append_assoc]
          congr 2; apply congrArg List.flatten; apply congrArg List.ofFn
          funext j; congr 2; change k.val + 1 + j.val = k.val + (j.val + 1); omega
    obtain ⟨pout, hok, hlen, hbytes⟩ := hloop4 26 2#usize (by decide) le_rfl p0 (by simpa using hp0)
    refine ⟨pout, hok, hlen, ?_⟩
    rw [hbytes]; apply congrArg (ProverRefine2.bytes p0.val ++ ·)
    apply congrArg List.flatten; apply congrArg List.ofFn
    funext j; congr 2; change 2 + j.val = j.val + 2; omega
  -- Helper: outer loop over rounds `r = 0..9`
  have houter : ∀ (rem : ℕ) (r : U32) (_ : r.val + rem = 10)
      (cur_st : Block) (cur_bs : alloc.vec.Vec U8) (hcur_bs_len : cur_bs.val.length ≤ 10000 + 545 * r.val)
      (tables : f5w24_prover.FoldedF5) (lp la : alloc.vec.Vec Quintic)
      (pt : Array Quintic 10#usize) (run : Quintic)
      (htrace : cur_st = (sumcheckTrace O cols df termFn wf state r.val (by omega)).1)
      (hbs_tr : ProverRefine2.bytes cur_bs.val =
        ProverRefine2.bytes sem_bytes.val ++ (sumcheckTrace O cols df termFn wf state r.val (by omega)).2.1)
      (htab : r.val < 10 → FoldedF5Inv cols r.val (by omega) (sumcheckTrace O cols df termFn wf state r.val (by omega)).2.2 tables)
      (hpt_c : ∀ i : Fin 10, CanonF (pt.val[i.val]'(by rw [array10_len]; exact i.isLt)))
      (hpt_p : ∀ i : Fin 10, (hi : i.val < r.val) →
        absF (pt.val[i.val]'(by rw [array10_len]; exact i.isLt)) =
          (sumcheckTrace O cols df termFn wf state r.val (by omega)).2.2 ⟨i.val, hi⟩)
      (hrun_c : CanonF run)
      (hrun_v : absF run = ∑ a ∈ Finset.range (2 ^ (10 - r.val)),
        sumcheckIntegrand cols df termFn wf (fun c : Fin 10 =>
          if hc : c.val < r.val then (sumcheckTrace O cols df termFn wf state r.val (by omega)).2.2 ⟨c.val, hc⟩
          else if a.testBit (9 - c.val) then 1 else 0)),
      ∃ (alpha : Array Quintic 10#usize) (final_val : Quintic) (bytes1 : alloc.vec.Vec U8),
        f5w24_prover.prove_sumcheck_f5_loop0 inst { start := r, «end» := 10#u32 } hash cur_st cur_bs cols pub wide d_coeffs
          tables lp la pt run none =
            Result.ok ((sumcheckTrace O cols df termFn wf state 10 le_rfl).1, bytes1, alpha, final_val, none) ∧
        (∀ i : Fin 10, CanonF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
        (∀ i : Fin 10, absF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt)) =
          (sumcheckTrace O cols df termFn wf state 10 le_rfl).2.2 i) ∧
        CanonF final_val ∧
        absF final_val = sumcheckIntegrand cols df termFn wf (sumcheckTrace O cols df termFn wf state 10 le_rfl).2.2 ∧
        ProverRefine2.bytes bytes1.val =
          ProverRefine2.bytes sem_bytes.val ++ (sumcheckTrace O cols df termFn wf state 10 le_rfl).2.1 := by
    intro rem; induction rem with
    | zero =>
      intro r hr cur_st cur_bs _ tables lp la pt run htrace hbs_tr _ hpt_c hpt_p hrun_c hrun_v
      have hre : r = 10#u32 := UScalar.val_eq_imp _ _ (by change r.val = 10; omega)
      have hr10 : r.val = 10 := by omega
      have htr10 := sumcheckTrace_congr O cols df termFn wf state (by omega : r.val ≤ 10) le_rfl hr10
      refine ⟨pt, run, cur_bs, ?_, hpt_c, ?_, hrun_c, ?_, ?_⟩
      · rw [hre]
        unfold f5w24_prover.prove_sumcheck_f5_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.prove_sumcheck_f5_loop0.body
        rw [u32_range_next_eq', prod_bind_ok, bind_ok]; dsimp only
        rw [htrace, htr10.1]
      · intro i
        have hi : i.val < r.val := by omega
        rw [hpt_p i hi, htr10.2.2 i.val hi]
      · rw [hrun_v, show 10 - r.val = 0 by omega, pow_zero, Finset.range_one, Finset.sum_singleton]
        congr 1; funext c
        rw [dite_eq_left (by omega : c.val < r.val), htr10.2.2 c.val (by omega)]
      · rw [hbs_tr, htr10.2.1]
    | succ rem ih =>
      intro r hr cur_st cur_bs hcur_bs_len tables lp la pt run htrace hbs_tr htab_cond hpt_c hpt_p hrun_c hrun_v
      have hrlt : r.val < 10 := by omega
      have htab := htab_cond hrlt
      let r1 : U32 := UScalar.ofNatCore (r.val + 1) (by change r.val + 1 < 2 ^ 32; omega)
      have hnext := u32_range_next_lt' r 10#u32 (by change r.val < 10; exact hrlt) (by decide)
      let pref := (sumcheckTrace O cols df termFn wf state r.val (by omega)).2.2
      let remaining := U32.wrapping_sub 9#u32 r
      have hrem_v : remaining.val = 9 - r.val := u32_sub_no_wrap 9#u32 r (by change r.val ≤ 9; omega)
      let half := Usize.wrapping_shl 1#usize remaining
      have hhalf_v : half.val = 2 ^ (9 - r.val) := by
        have hrem_lt : remaining.val < UScalarTy.Usize.numBits := by
          rw [hrem_v]; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
        have hpow_bd : 2 ^ (9 - r.val) ≤ 512 := by
          have : 2 ^ (9 - r.val) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
        unfold half; change ((1#usize).bv <<< (remaining.val % UScalarTy.Usize.numBits)).toNat = _
        rw [Nat.mod_eq_of_lt hrem_lt, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hrem_v,
            show (1#usize).bv.toNat = 1 from rfl, one_mul, Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))]
      let flips0 : Usize := if r < 6#u32 then (0#usize ||| 8#usize) else 0#usize
      let flips : Usize := if r < 7#u32 then (flips0 ||| 4#usize) else flips0
      have hflips_v : flips.val = (if r.val < 6 then 8 else 0) + (if r.val < 7 then 4 else 0) := by
        unfold flips flips0
        by_cases h6 : r.val < 6
        · have h7 : r.val < 7 := by omega
          rw [ite_eq_left (show r < 6#u32 from h6), ite_eq_left (show r < 7#u32 from h7),
              ite_eq_left h6, ite_eq_left h7]; decide
        · by_cases h7 : r.val < 7
          · rw [ite_eq_right (show ¬ r < 6#u32 from h6), ite_eq_left (show r < 7#u32 from h7),
                ite_eq_right h6, ite_eq_left h7]; decide
          · rw [ite_eq_right (show ¬ r < 6#u32 from h6), ite_eq_right (show ¬ r < 7#u32 from h7),
                ite_eq_right h6, ite_eq_right h7]; rfl
      let flip_here : Bool := decide (r.val = 6 ∨ r.val = 7)
      have hflip_here : flip_here = decide (r.val = 6 ∨ r.val = 7) := rfl
      let distinct_abs : Bool := if flip_here then true else core.option.Option.is_some tables.absorbed
      have hdist_abs : distinct_abs = decide (6 ≤ r.val) := by
        unfold distinct_abs; rw [hflip_here]
        have habs := htab.2.2.2.2
        by_cases h6 : r.val < 6
        · rw [ite_eq_left (by omega : r.val ≤ 6)] at habs
          simp [show ¬ (r.val = 6 ∨ r.val = 7) by omega, show ¬ 6 ≤ r.val by omega, habs, core.option.Option.is_some]
        · by_cases h67 : r.val = 6 ∨ r.val = 7
          · simp [h67, show 6 ≤ r.val by omega]
          · rw [ite_eq_right (by omega : ¬ r.val ≤ 6)] at habs
            rcases habs with ⟨v, hv, _⟩
            simp [h67, hv, show 6 ≤ r.val by omega, core.option.Option.is_some]
      -- Loop 1 (over sample = 0..27): evaluates `sumcheckRoundEval` at each `t ∈ Fin 28`
      have hloop1 : ∀ (b28 : U32) (_ : b28.val = 28) (rs : ℕ) (samp : U32) (_ : samp.val + rs = 28)
          (lp_c la_c : alloc.vec.Vec Quintic) (pt_c : Array Quintic 10#usize)
          (vals_c : Array Quintic 28#usize)
          (hptc_c : ∀ i : Fin 10, CanonF (pt_c.val[i.val]'(by rw [array10_len]; exact i.isLt)))
          (hptc_p : ∀ i : Fin 10, (hi : i.val < r.val) → absF (pt_c.val[i.val]'(by rw [array10_len]; exact i.isLt)) = pref ⟨i.val, hi⟩)
          (hvc_c : ∀ k : Fin 28, CanonF (vals_c.val[k.val]'(by rw [array28_len]; exact k.isLt)))
          (hvc_v : ∀ k : Fin 28, k.val < samp.val →
            absF (vals_c.val[k.val]'(by rw [array28_len]; exact k.isLt)) = sumcheckRoundEval cols df termFn wf r.val hrlt pref (k.val : F)),
          ∃ (lp_o la_o : alloc.vec.Vec Quintic) (pt_o : Array Quintic 10#usize) (vals_o : Array Quintic 28#usize),
            f5w24_prover.prove_sumcheck_f5_loop0_loop0 { start := samp, «end» := b28 } cols pub wide d_coeffs
              tables lp_c la_c pt_c none r remaining half flips flip_here distinct_abs vals_c =
                Result.ok (tables, lp_o, la_o, pt_o, none, vals_o) ∧
            (∀ i : Fin 10, CanonF (pt_o.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
            (∀ i : Fin 10, (hi : i.val < r.val) → absF (pt_o.val[i.val]'(by rw [array10_len]; exact i.isLt)) = pref ⟨i.val, hi⟩) ∧
            (∀ k : Fin 28, CanonF (vals_o.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
            ∀ k : Fin 28, absF (vals_o.val[k.val]'(by rw [array28_len]; exact k.isLt)) =
              sumcheckRoundEval cols df termFn wf r.val hrlt pref (k.val : F) := by
        intro b28 hb28 rs; induction rs with
        | zero =>
          intro samp hsamp lp_c la_c pt_c vals_c hptc_c hptc_p hvc_c hvc_v
          have hse : samp = b28 := UScalar.val_eq_imp _ _ (by omega)
          subst hse
          refine ⟨lp_c, la_c, pt_c, vals_c, ?_, hptc_c, hptc_p, hvc_c, fun k => hvc_v k (by omega)⟩
          unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0; rw [loop]; dsimp only
          unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0.body; rw [u32_range_next_eq', prod_bind_ok, bind_ok]
        | succ rs ihs =>
          intro samp hsamp lp_c la_c pt_c vals_c hptc_c hptc_p hvc_c hvc_v
          have hslt : samp.val < 28 := by omega
          have hs_can : CanonM31 samp := by unfold CanonM31; change samp.val < 2147483647; omega
          let samp1 : U32 := UScalar.ofNatCore (samp.val + 1) (by change samp.val + 1 < 2 ^ 32; omega)
          have hnext_s := u32_range_next_lt' samp b28 (by omega) (by omega)
          obtain ⟨qs, hqs, cqs, aqs⟩ := f_from_m31 samp hs_can
          have aqs_nat : absF qs = (samp.val : F) := by rw [aqs]; unfold absM31; simp
          let r_u : Usize := UScalar.cast .Usize r
          have hr_u : r_u.val = r.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by omega))
          obtain ⟨pt_a, hup_pt, hpt_a_v⟩ := array_update_ok' pt_c r_u qs (by rw [array10_len]; omega)
          have hpt_a_at : ∀ (k : ℕ) (hk : k < 10),
              pt_a.val[k]'(by rw [array10_len]; exact hk) = if k = r.val then qs else pt_c.val[k]'(by rw [array10_len]; exact hk) := by
            intro k hk; by_cases hkr : k = r.val
            · subst hkr; simp [hpt_a_v, hr_u]
            · rw [ite_eq_right hkr]; simp only [hpt_a_v, hr_u]; exact List.getElem_set_ne (Ne.symm hkr) _
          have hpt_a_c : ∀ i : Fin 10, CanonF (pt_a.val[i.val]'(by rw [array10_len]; exact i.isLt)) := fun i => by
            rw [hpt_a_at i.val i.isLt]; split_ifs <;> [exact cqs; exact hptc_c i]
          let pref_s : Fin (r.val + 1) → F := fun c => if hc : c.val < r.val then pref ⟨c.val, hc⟩ else (samp.val : F)
          obtain ⟨lp1, hlp1_ok, hlp1_len, hlp1_c, hlp1_v⟩ :=
            line_values_into_f5_refines hclr (alloc.vec.Vec.deref tables.plain) r.val hrlt tables.size htab.1
              (by simpa [alloc.vec.Vec.deref] using htab.2.1)
              (fun idx hidx => by simpa only [vec_deref_val'] using htab.2.2.1 idx (by simpa only [vec_deref_val'] using hidx)) samp hs_can false lp_c
          have h2pow_r : 2 ^ (10 - r.val) = 2 * 2 ^ (9 - r.val) := by
            rw [show 10 - r.val = (9 - r.val) + 1 by omega, pow_succ]; ring
          have hlp1_mle : ∀ (l : Fin 30) (a : ℕ) (ha : a < 2 ^ (9 - r.val)) (hlt : l.val * 2 ^ (9 - r.val) + a < lp1.val.length),
              absF (lp1.val[l.val * 2 ^ (9 - r.val) + a]'hlt) =
                mlePartial (colsEval cols l) (r.val + 1) (by omega) pref_s a := by
            intro l a ha hlt
            have h1 := hlp1_v l a ha hlt; simp only [Bool.false_eq_true, ↓reduceIte] at h1
            rw [h1, mlePartial_linear' (colsEval cols l) r.val hrlt pref (samp.val : F) a ha]
            have hp1 : absF ((alloc.vec.Vec.deref tables.plain).val[l.val * 2 ^ (10 - r.val) + a]'(
                lane_idx_lt (by rw [vec_deref_val', htab.2.1]) l.isLt (by omega))) =
                mlePartial (colsEval cols l) r.val (by omega) pref a := by
              simpa [alloc.vec.Vec.deref] using htab.2.2.2.1 l a (by omega) (lane_idx_lt htab.2.1 l.isLt (by omega))
            have hp2 : absF ((alloc.vec.Vec.deref tables.plain).val[l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a]'(by
                rw [h2pow_r]; exact lane_idx_hi_lt (by rw [vec_deref_val', htab.2.1, h2pow_r]) l.isLt ha)) =
                mlePartial (colsEval cols l) r.val (by omega) pref (a + 2 ^ (9 - r.val)) := by
              have hidx2 : l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a = l.val * 2 ^ (10 - r.val) + (a + 2 ^ (9 - r.val)) := by omega
              simp only [hidx2]
              simpa [alloc.vec.Vec.deref] using htab.2.2.2.1 l (a + 2 ^ (9 - r.val)) (by omega) (lane_idx_lt htab.2.1 l.isLt (by omega))
            rw [hp1, hp2]; have hs_f : algebraMap M F (absM31 samp) = (samp.val : F) := by unfold absM31; rw [map_natCast]
            rw [hs_f]
          -- Compute line_absorbed1 if distinct_abs
          let pref_s_x : Fin (r.val + 1) → F := fun c => if c.val = 6 ∨ c.val = 7 then 1 - pref_s c else pref_s c
          have hla_step : ∃ la1 : alloc.vec.Vec Quintic,
              (∀ iter1 : core.ops.range.Range U32,
                (if distinct_abs then
                  Std.bind
                    (match tables.absorbed with
                     | none =>
                       let s1 := alloc.vec.Vec.deref tables.plain
                       Std.bind (f5w24_prover.line_values_into_f5 s1 tables.size samp flip_here la_c)
                         (fun la2 => Result.ok (none, la2))
                     | some src =>
                       let s1 := alloc.vec.Vec.deref src
                       Std.bind (f5w24_prover.line_values_into_f5 s1 tables.size samp flip_here la_c)
                         (fun la2 => Result.ok (tables.absorbed, la2)))
                    (fun p => let (o2, v) := p; Result.ok (o2, v, iter1))
                 else Result.ok (tables.absorbed, la_c, iter1)) =
                  Result.ok (tables.absorbed, la1, iter1)) ∧
              (distinct_abs = true →
                la1.val.length = 30 * 2 ^ (9 - r.val) ∧
                (∀ idx (hidx : idx < la1.val.length), CanonF (la1.val[idx]'hidx)) ∧
                ∀ (l : Fin 30) (a : ℕ) (ha : a < 2 ^ (9 - r.val)) (hlt : l.val * 2 ^ (9 - r.val) + a < la1.val.length),
                  absF (la1.val[l.val * 2 ^ (9 - r.val) + a]'hlt) =
                    mlePartial (colsEval cols l) (r.val + 1) (by omega) pref_s_x a) := by
            by_cases hd6 : 6 ≤ r.val
            · have hda : distinct_abs = true := by rw [hdist_abs]; exact decide_eq_true hd6
              by_cases he6 : r.val = 6
              · have habs_none : tables.absorbed = none := by
                  have h := htab.2.2.2.2; rw [ite_eq_left (by omega : r.val ≤ 6)] at h; exact h
                obtain ⟨la1, hla1_ok, hla1_len, hla1_c, hla1_v⟩ :=
                  line_values_into_f5_refines hclr (alloc.vec.Vec.deref tables.plain) r.val hrlt tables.size htab.1
                    (by simpa [alloc.vec.Vec.deref] using htab.2.1)
                    (fun idx hidx => by simpa only [vec_deref_val'] using htab.2.2.1 idx (by simpa only [vec_deref_val'] using hidx)) samp hs_can flip_here la_c
                refine ⟨la1, fun iter1 => by rw [ite_eq_left hda, habs_none]; dsimp only; rw [hla1_ok, bind_ok, bind_ok], fun _ => ⟨hla1_len, hla1_c, fun l a ha hlt => ?_⟩⟩
                have hfl_t : flip_here = true := by rw [hflip_here]; exact decide_eq_true (Or.inl he6)
                have h1 := hla1_v l a ha hlt; rw [hfl_t] at h1; simp only [↓reduceIte] at h1
                have hs_f : algebraMap M F (absM31 samp) = (samp.val : F) := by unfold absM31; rw [map_natCast]
                rw [h1, hs_f]
                have hpx_eq : pref_s_x = (fun c : Fin (r.val + 1) => if hc : c.val < r.val then pref ⟨c.val, hc⟩ else 1 - (samp.val : F)) := by
                  funext c; unfold pref_s_x pref_s; by_cases hlt : c.val < r.val
                  · simp [hlt, show ¬ (c.val = 6 ∨ c.val = 7) by omega]
                  · have hc6 : c.val = 6 := by omega
                    simp [hc6, he6]
                rw [hpx_eq, mlePartial_linear' (colsEval cols l) r.val hrlt pref (1 - (samp.val : F)) a ha]
                have hp1 : absF ((alloc.vec.Vec.deref tables.plain).val[l.val * 2 ^ (10 - r.val) + a]'(
                    lane_idx_lt (by rw [vec_deref_val', htab.2.1]) l.isLt (by omega))) =
                    mlePartial (colsEval cols l) r.val (by omega) pref a := by
                  simpa [alloc.vec.Vec.deref] using htab.2.2.2.1 l a (by omega) (lane_idx_lt htab.2.1 l.isLt (by omega))
                have hp2 : absF ((alloc.vec.Vec.deref tables.plain).val[l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a]'(by
                    rw [h2pow_r]; exact lane_idx_hi_lt (by rw [vec_deref_val', htab.2.1, h2pow_r]) l.isLt ha)) =
                    mlePartial (colsEval cols l) r.val (by omega) pref (a + 2 ^ (9 - r.val)) := by
                  have hidx2 : l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a = l.val * 2 ^ (10 - r.val) + (a + 2 ^ (9 - r.val)) := by omega
                  simp only [hidx2]
                  simpa [alloc.vec.Vec.deref] using htab.2.2.2.1 l (a + 2 ^ (9 - r.val)) (by omega) (lane_idx_lt htab.2.1 l.isLt (by omega))
                rw [hp1, hp2]
              · have habs_some := htab.2.2.2.2; rw [ite_eq_right (by omega : ¬ r.val ≤ 6)] at habs_some
                obtain ⟨src, hsrc_eq, hsrc_len, hsrc_c, hsrc_v⟩ := habs_some
                obtain ⟨la1, hla1_ok, hla1_len, hla1_c, hla1_v⟩ :=
                  line_values_into_f5_refines hclr (alloc.vec.Vec.deref src) r.val hrlt tables.size htab.1
                    (by simpa [alloc.vec.Vec.deref] using hsrc_len)
                    (fun idx hidx => by simpa only [vec_deref_val'] using hsrc_c idx (by simpa only [vec_deref_val'] using hidx)) samp hs_can flip_here la_c
                refine ⟨la1, fun iter1 => by rw [ite_eq_left hda, hsrc_eq]; dsimp only; rw [hla1_ok, bind_ok, bind_ok], fun _ => ⟨hla1_len, hla1_c, fun l a ha hlt => ?_⟩⟩
                have hs_f : algebraMap M F (absM31 samp) = (samp.val : F) := by unfold absM31; rw [map_natCast]
                let tF : F := if flip_here then 1 - (samp.val : F) else (samp.val : F)
                have h1 := hla1_v l a ha hlt; rw [hs_f] at h1
                rw [h1]
                let pref_x : Fin r.val → F := fun c => if c.val = 6 ∨ c.val = 7 then 1 - pref c else pref c
                have hpx_eq : pref_s_x = (fun c : Fin (r.val + 1) => if hc : c.val < r.val then pref_x ⟨c.val, hc⟩ else tF) := by
                  funext c; unfold pref_s_x pref_s pref_x tF; rw [hflip_here]
                  by_cases hlt : c.val < r.val
                  · simp [hlt]
                  · have hcr : c.val = r.val := by omega
                    by_cases h7 : r.val = 7 <;> simp [hcr, h7, show r.val ≠ 6 by omega]
                rw [hpx_eq, mlePartial_linear' (colsEval cols l) r.val hrlt pref_x tF a ha]
                have hp1 : absF ((alloc.vec.Vec.deref src).val[l.val * 2 ^ (10 - r.val) + a]'(
                    lane_idx_lt (by rw [vec_deref_val', hsrc_len]) l.isLt (by omega))) =
                    mlePartial (colsEval cols l) r.val (by omega) pref_x a := by
                  simpa [alloc.vec.Vec.deref] using hsrc_v l a (by omega) (lane_idx_lt hsrc_len l.isLt (by omega))
                have hp2 : absF ((alloc.vec.Vec.deref src).val[l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a]'(by
                    rw [h2pow_r]; exact lane_idx_hi_lt (by rw [vec_deref_val', hsrc_len, h2pow_r]) l.isLt ha)) =
                    mlePartial (colsEval cols l) r.val (by omega) pref_x (a + 2 ^ (9 - r.val)) := by
                  have hidx2 : l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a = l.val * 2 ^ (10 - r.val) + (a + 2 ^ (9 - r.val)) := by omega
                  simp only [hidx2]
                  simpa [alloc.vec.Vec.deref] using hsrc_v l (a + 2 ^ (9 - r.val)) (by omega) (lane_idx_lt hsrc_len l.isLt (by omega))
                rw [hp1, hp2]
            · have hda : distinct_abs = false := by rw [hdist_abs]; exact decide_eq_false hd6
              refine ⟨la_c, fun iter1 => by rw [hda]; rfl, fun h => by simp [hda] at h⟩
          obtain ⟨la1, hla1_step, hla1_inv⟩ := hla_step
          -- Loop 2 (over assignment = 0..half-1): sums sumcheckIntegrand over all 2^(9 - r) boolean tails
          have hloop2 : ∀ (ra : ℕ) (a : Usize) (_ : a.val + ra = half.val)
              (pt_b : Array Quintic 10#usize) (acc : Quintic)
              (hptb_c : ∀ i : Fin 10, CanonF (pt_b.val[i.val]'(by rw [array10_len]; exact i.isLt)))
              (hptb_p : ∀ (i : Fin 10) (hi : i.val ≤ r.val),
                absF (pt_b.val[i.val]'(by rw [array10_len]; exact i.isLt)) = pref_s ⟨i.val, by omega⟩)
              (hacc_c : CanonF acc),
              ∃ (pt_f : Array Quintic 10#usize) (sum_o : Quintic),
                f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0 { start := a, «end» := half } cols pub wide d_coeffs
                  lp1 la1 pt_b none r remaining half flips distinct_abs acc =
                    Result.ok (pt_f, none, sum_o) ∧
                (∀ i : Fin 10, CanonF (pt_f.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
                (∀ (i : Fin 10) (hi : i.val ≤ r.val),
                  absF (pt_f.val[i.val]'(by rw [array10_len]; exact i.isLt)) = pref_s ⟨i.val, by omega⟩) ∧
                CanonF sum_o ∧
                absF sum_o = absF acc + ∑ d ∈ Finset.range ra,
                  sumcheckIntegrand cols df termFn wf (fun c : Fin 10 =>
                    if hc : c.val < r.val + 1 then pref_s ⟨c.val, hc⟩
                    else if (a.val + d).testBit (9 - c.val) then 1 else 0) := by
            intro ra; induction ra with
            | zero =>
              intro a ha pt_b acc hptb_c hptb_p hacc_c
              have hae : a = half := UScalar.val_eq_imp _ _ (by omega)
              subst hae
              refine ⟨pt_b, acc, ?_, hptb_c, hptb_p, hacc_c, by simp⟩
              unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0; rw [loop]; dsimp only
              unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0.body
              rw [usize_range_next_eq', prod_bind_ok, bind_ok]
            | succ ra iha =>
              intro a ha pt_b acc hptb_c hptb_p hacc_c
              have halt : a.val < half.val := by omega
              have hpow_bd : half.val ≤ 512 := by
                rw [hhalf_v]; have : 2 ^ (9 - r.val) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
              let a1 : Usize := UScalar.ofNatCore (a.val + 1) (usize_lt_pow_big _ (by omega))
              have hnext_a := usize_range_next_lt' a half halt (by omega)
              obtain ⟨pt1, hpt1_ok, hpt1_c, hpt1_lo, hpt1_hi⟩ :=
                hset_bits r remaining hrlt hrem_v a (by rw [hrem_v, ← hhalf_v]; exact halt) pt_b hptb_c
              let xpt : Fin 10 → F := fun c =>
                if hc : c.val < r.val + 1 then pref_s ⟨c.val, hc⟩ else if a.val.testBit (9 - c.val) then 1 else 0
              have hpt1_eq : (fun i : Fin 10 => absF (pt1.val[i.val]'(by rw [array10_len]; exact i.isLt))) = xpt := by
                funext i; unfold xpt; by_cases hi : i.val < r.val + 1
                · rw [dite_eq_left hi, hpt1_lo i (by omega), hptb_p i (by omega)]
                · rw [dite_eq_right hi, hpt1_hi i (by omega)]
              -- Claim 0: gather from lp1 at a
              obtain ⟨cl0, hcl0_ok, hcl0_v⟩ := gather_lane_claims_f5_refines (alloc.vec.Vec.deref lp1) half a
                hpow_bd halt (by simpa [alloc.vec.Vec.deref, hhalf_v] using hlp1_len)
              have hcl0_c : ∀ l : Fin 30, CanonF (cl0.val[l.val]'(by rw [array30_len]; exact l.isLt)) := fun l => by
                rw [hcl0_v l]; simpa only [vec_deref_val'] using hlp1_c _ (lane_idx_lt (by rw [hlp1_len, hhalf_v]) l.isLt halt)
              have hcl0_a : ∀ l : Fin 30, absF (cl0.val[l.val]'(by rw [array30_len]; exact l.isLt)) = mleEval (colsEval cols l) xpt := fun l => by
                rw [hcl0_v l]; simpa [alloc.vec.Vec.deref, hhalf_v, mlePartial, xpt] using
                  hlp1_mle l a.val (by rw [← hhalf_v]; exact halt) (lane_idx_lt hlp1_len l.isLt (by rw [← hhalf_v]; exact halt))
              -- Claim 1: next = gather from lp1 at a+1 if a+1 < half, else carried_claims at succ pt1
              have hcl1_step : ∃ cl1 : Array Quintic 30#usize,
                  (if Usize.wrapping_add a 1#usize < half then
                    f5w24_prover.gather_lane_claims_f5 (alloc.vec.Vec.deref lp1) half (Usize.wrapping_add a 1#usize)
                   else do let sp ← aspis_statement.pool_v1.f5_poseidon.successor_point_f pt1
                           f5w24_prover.carried_claims_f5 cols sp) = Result.ok cl1 ∧
                  (∀ l : Fin 30, CanonF (cl1.val[l.val]'(by rw [array30_len]; exact l.isLt))) ∧
                  ∀ l : Fin 30, absF (cl1.val[l.val]'(by rw [array30_len]; exact l.isLt)) =
                    mleEval (colsEval cols l) (succPointF xpt) := by
                have ha1_v : (Usize.wrapping_add a 1#usize).val = a.val + 1 := by
                  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
                  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change a.val + 1 ≤ 2 ^ 30; omega))
                by_cases hlt_n : a.val + 1 < half.val
                · have hlt_u : Usize.wrapping_add a 1#usize < half := by change (Usize.wrapping_add a 1#usize).val < half.val; omega
                  obtain ⟨cl1, hcl1_ok, hcl1_v⟩ := gather_lane_claims_f5_refines (alloc.vec.Vec.deref lp1) half
                    (Usize.wrapping_add a 1#usize) hpow_bd (by omega) (by simpa [alloc.vec.Vec.deref, hhalf_v] using hlp1_len)
                  refine ⟨cl1, by rw [ite_eq_left hlt_u, hcl1_ok], fun l => by
                    rw [hcl1_v l]; simpa only [vec_deref_val'] using hlp1_c _ (lane_idx_lt (by rw [hlp1_len, hhalf_v]) l.isLt (by omega)), fun l => ?_⟩
                  rw [hcl1_v l, succPointF_no_carry r.val hrlt pref_s a.val (by rw [← hhalf_v]; exact hlt_n)]
                  simpa [alloc.vec.Vec.deref, hhalf_v, ha1_v, mlePartial] using
                    hlp1_mle l (a.val + 1) (by rw [← hhalf_v]; exact hlt_n) (lane_idx_lt hlp1_len l.isLt (by rw [← hhalf_v]; exact hlt_n))
                · have hge_u : ¬ (Usize.wrapping_add a 1#usize < half) := by change ¬ (Usize.wrapping_add a 1#usize).val < half.val; omega
                  obtain ⟨sp, hsp_ok, csp, asp⟩ := successor_point_f_refines pt1 hpt1_c
                  obtain ⟨cl1, hcl1_ok, ccl1, acl1⟩ := carried_claims_f5_refines cols hcols sp csp
                  refine ⟨cl1, by rw [ite_eq_right hge_u, hsp_ok, bind_ok, hcl1_ok], ccl1, fun l => ?_⟩
                  rw [acl1 l]; congr 1; funext i; rw [asp i, hpt1_eq]
              obtain ⟨cl1, hcl1_ok, hcl1_c, hcl1_a⟩ := hcl1_step
              -- Claim 2: gather from la1 (if distinct_abs) or lp1 (else) at a ^^^ flips
              let axf := a ^^^ flips
              have haxf_v : axf.val = a.val ^^^ flips.val := UScalar.val_xor a flips
              have haxf_lt : axf.val < half.val := by
                rw [haxf_v, hhalf_v]
                apply Nat.xor_lt_two_pow (by rw [← hhalf_v]; exact halt)
                rw [hflips_v]
                by_cases h6 : r.val < 6
                · have h7 : r.val < 7 := by omega
                  rw [ite_eq_left h6, ite_eq_left h7]
                  exact lt_of_lt_of_le (by decide : 8 + 4 < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
                · by_cases h7 : r.val < 7
                  · rw [ite_eq_right h6, ite_eq_left h7]
                    exact lt_of_lt_of_le (by decide : 0 + 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
                  · rw [ite_eq_right h6, ite_eq_right h7]; positivity
              have hcl2_step : ∃ cl2 : Array Quintic 30#usize,
                  (if distinct_abs then f5w24_prover.gather_lane_claims_f5 (alloc.vec.Vec.deref la1) half axf
                   else f5w24_prover.gather_lane_claims_f5 (alloc.vec.Vec.deref lp1) half axf) = Result.ok cl2 ∧
                  (∀ l : Fin 30, CanonF (cl2.val[l.val]'(by rw [array30_len]; exact l.isLt))) ∧
                  ∀ l : Fin 30, absF (cl2.val[l.val]'(by rw [array30_len]; exact l.isLt)) =
                    mleEval (colsEval cols l) (xor12PointF xpt) := by
                by_cases h6 : 6 ≤ r.val
                · have hda : distinct_abs = true := by rw [hdist_abs]; exact decide_eq_true h6
                  obtain ⟨hla_l, hla_c, hla_v⟩ := hla1_inv hda
                  obtain ⟨cl2, hcl2_ok, hcl2_v⟩ := gather_lane_claims_f5_refines (alloc.vec.Vec.deref la1) half axf
                    hpow_bd haxf_lt (by simpa [alloc.vec.Vec.deref, hhalf_v] using hla_l)
                  refine ⟨cl2, by rw [ite_eq_left hda, hcl2_ok], fun l => by
                    rw [hcl2_v l]; simpa only [vec_deref_val'] using hla_c _ (lane_idx_lt (by rw [hla_l, hhalf_v]) l.isLt haxf_lt), fun l => ?_⟩
                  rw [hcl2_v l]
                  have hm := hla_v l axf.val (by rw [← hhalf_v]; exact haxf_lt) (lane_idx_lt hla_l l.isLt (by rw [← hhalf_v]; exact haxf_lt))
                  have hx := xor12_partial_eq r.val hrlt pref_s a.val (by rw [← hhalf_v]; exact halt)
                  rw [hx]; simpa [alloc.vec.Vec.deref, hhalf_v, haxf_v, hflips_v, mlePartial, pref_s_x] using hm
                · have hda : distinct_abs = false := by rw [hdist_abs]; exact decide_eq_false h6
                  obtain ⟨cl2, hcl2_ok, hcl2_v⟩ := gather_lane_claims_f5_refines (alloc.vec.Vec.deref lp1) half axf
                    hpow_bd haxf_lt (by simpa [alloc.vec.Vec.deref, hhalf_v] using hlp1_len)
                  refine ⟨cl2, by rw [hda]; simpa using hcl2_ok, fun l => by
                    rw [hcl2_v l]; simpa only [vec_deref_val'] using hlp1_c _ (lane_idx_lt (by rw [hlp1_len, hhalf_v]) l.isLt haxf_lt), fun l => ?_⟩
                  rw [hcl2_v l]
                  have hm := hlp1_mle l axf.val (by rw [← hhalf_v]; exact haxf_lt) (lane_idx_lt hlp1_len l.isLt (by rw [← hhalf_v]; exact haxf_lt))
                  have hx := xor12_partial_eq r.val hrlt pref_s a.val (by rw [← hhalf_v]; exact halt)
                  rw [hx]
                  have hsame : (fun c : Fin 10 =>
                      if hc : c.val < r.val + 1 then (if c.val = 6 ∨ c.val = 7 then 1 - pref_s ⟨c.val, hc⟩ else pref_s ⟨c.val, hc⟩)
                      else if (a.val ^^^ ((if r.val < 6 then 8 else 0) + (if r.val < 7 then 4 else 0))).testBit (9 - c.val) then 1 else 0) =
                    (fun c : Fin 10 =>
                      if hc : c.val < r.val + 1 then pref_s ⟨c.val, hc⟩
                      else if axf.val.testBit (9 - c.val) then 1 else 0) := by
                    funext c; by_cases hc : c.val < r.val + 1
                    · simp [hc, show ¬ (c.val = 6 ∨ c.val = 7) by omega]
                    · simp [hc, haxf_v, hflips_v]
                  rw [hsame]; simpa [alloc.vec.Vec.deref, hhalf_v, mlePartial] using hm
              obtain ⟨cl2, hcl2_ok, hcl2_c, hcl2_a⟩ := hcl2_step
              -- Call terminal_f5w24 + mask_at + wide[11] * term + acc
              let cl_arr := Array.make 3#usize [cl0, cl1, cl2]
              have hcl_arr_c : ∀ (p : Fin 3) (l : Fin 30),
                  CanonF ((cl_arr.val[p.val]'(by rw [cl_arr.property]; exact p.isLt)).val[l.val]'(by rw [array30_len]; exact l.isLt)) := by
                intro p l; fin_cases p; exact hcl0_c l; exact hcl1_c l; exact hcl2_c l
              obtain ⟨term_q, hterm_ok, cterm, aterm⟩ := hterm cl_arr pt1 wide hcl_arr_c hpt1_c hwide
              obtain ⟨msk, hmsk_ok, cmsk, amsk⟩ := mask_at_refines d_coeffs pt1 hd hpt1_c
              have hgw11 : Array.index_usize wide 11#usize = Result.ok (wide.val[11]'(by rw [array17_len]; decide)) :=
                array_index_ok' wide 11#usize (by rw [array17_len]; decide)
              obtain ⟨q2, hq2, cq2, aq2⟩ := f_mul (wide.val[11]'(by rw [array17_len]; decide)) term_q (hwide ⟨11, by decide⟩) cterm
              obtain ⟨q3, hq3, cq3, aq3⟩ := f_add msk q2 cmsk cq2
              obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_add acc q3 hacc_c cq3
              obtain ⟨pt_f, sum_o, hrest_a, hptf_c, hptf_p, csum_o, asum_o⟩ :=
                iha a1 (by change a.val + 1 + ra = half.val; omega) pt1 acc1 hpt1_c
                  (fun i hi => by rw [hpt1_lo i hi, hptb_p i hi]) cacc1
              refine ⟨pt_f, sum_o, ?_, hptf_c, hptf_p, csum_o, ?_⟩
              · have hbody_a : f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0.body cols pub wide d_coeffs
                    lp1 la1 none r remaining half flips distinct_abs { start := a, «end» := half } pt_b acc =
                    Result.ok (ControlFlow.cont ({ start := a1, «end» := half }, pt1, acc1)) := by
                  unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0.body
                  rw [hnext_a, prod_bind_ok]; dsimp only
                  rw [hpt1_ok, bind_ok, bind_lift]
                  have hcl1_ok' : (if Usize.wrapping_add a 1#usize < half then
                      do let s := alloc.vec.Vec.deref lp1; let i1 ← lift (Usize.wrapping_add a 1#usize)
                         f5w24_prover.gather_lane_claims_f5 s half i1
                    else do let sp ← aspis_statement.pool_v1.f5_poseidon.successor_point_f pt1
                            f5w24_prover.carried_claims_f5 cols sp) = Result.ok cl1 := by
                    simpa only [bind_lift] using hcl1_ok
                  have hcl2_ok' : (if distinct_abs then
                      do let s1 := alloc.vec.Vec.deref la1; let i1 ← lift (a ^^^ flips)
                         f5w24_prover.gather_lane_claims_f5 s1 half i1
                    else do let s1 := alloc.vec.Vec.deref lp1; let i1 ← lift (a ^^^ flips)
                            f5w24_prover.gather_lane_claims_f5 s1 half i1) = Result.ok cl2 := by
                    simpa only [bind_lift] using hcl2_ok
                  rw [hcl1_ok', bind_ok, hcl0_ok, bind_ok, hcl2_ok', bind_ok]
                  dsimp only [cl_arr] at hterm_ok
                  rw [hterm_ok, bind_ok]; dsimp only
                  rw [hmsk_ok, bind_ok, hgw11, bind_ok, hq2, bind_ok, hq3, bind_ok, hacc1, bind_ok]
                unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0; rw [loop]; dsimp only
                rw [hbody_a, bind_ok]; exact hrest_a
              · rw [asum_o, aacc1, aq3, aq2, amsk, aterm, hpt1_eq, Finset.sum_range_succ']
                have hcl_eq : (fun p : Fin 3 => fun l : Fin 30 =>
                    absF ((cl_arr.val[p.val]'(by rw [cl_arr.property]; exact p.isLt)).val[l.val]'(by rw [array30_len]; exact l.isLt))) =
                    (fun p l => mleEval (colsEval cols l) (if p.val = 0 then xpt else if p.val = 1 then succPointF xpt else xor12PointF xpt)) := by
                  funext p l; fin_cases p
                  · have h0 : cl_arr.val[0]'(by rw [cl_arr.property]; decide) = cl0 := rfl
                    simp only [↓reduceIte, h0]; exact hcl0_a l
                  · have h1 : cl_arr.val[1]'(by rw [cl_arr.property]; decide) = cl1 := rfl
                    simp only [one_ne_zero, ↓reduceIte, h1]; exact hcl1_a l
                  · have h2 : cl_arr.val[2]'(by rw [cl_arr.property]; decide) = cl2 := rfl
                    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, h2]; exact hcl2_a l
                rw [hcl_eq]
                have hterm0 : maskEval df xpt + wf ⟨11, by decide⟩ * termFn
                    (fun p l => mleEval (colsEval cols l) (if p.val = 0 then xpt else if p.val = 1 then succPointF xpt else xor12PointF xpt))
                    xpt wf =
                    sumcheckIntegrand cols df termFn wf (fun c : Fin 10 =>
                      if hc : c.val < r.val + 1 then pref_s ⟨c.val, hc⟩ else if (a.val + 0).testBit (9 - c.val) then 1 else 0) := by
                  unfold sumcheckIntegrand; simp [xpt]
                have hrest_sum : ∑ d ∈ Finset.range ra, sumcheckIntegrand cols df termFn wf (fun c : Fin 10 =>
                      if hc : c.val < r.val + 1 then pref_s ⟨c.val, hc⟩ else if (a1.val + d).testBit (9 - c.val) then 1 else 0) =
                    ∑ d ∈ Finset.range ra, sumcheckIntegrand cols df termFn wf (fun c : Fin 10 =>
                      if hc : c.val < r.val + 1 then pref_s ⟨c.val, hc⟩ else if (a.val + (d + 1)).testBit (9 - c.val) then 1 else 0) := by
                  apply Finset.sum_congr rfl; intro d _
                  have heq : a1.val + d = a.val + (d + 1) := by change a.val + 1 + d = a.val + (d + 1); omega
                  simp only [heq]
                rw [hrest_sum]; change absF acc + (maskEval df xpt + wf ⟨11, by decide⟩ * _) + _ = _
                rw [hterm0]; ring
          obtain ⟨pt1, sum_s, hloop2_ok, hpt1_c, hpt1_p, csum_s, asum_s⟩ :=
            hloop2 half.val 0#usize (by simp) pt_a Quintic.ZERO hpt_a_c
              (fun i hi => by
                rw [hpt_a_at i.val i.isLt]; unfold pref_s
                by_cases hir : i.val = r.val
                · rw [ite_eq_left hir, dite_eq_right (by change ¬ i.val < r.val; omega), aqs_nat]
                · rw [ite_eq_right hir, dite_eq_left (by change i.val < r.val; omega)]; exact hptc_p i (by omega))
              quintic_zero_canon
          have hsum_s_eq : absF sum_s = sumcheckRoundEval cols df termFn wf r.val hrlt pref (samp.val : F) := by
            rw [asum_s, quintic_zero_abs, zero_add, hhalf_v, sumcheckRoundEval]
            apply Finset.sum_congr rfl; intro a _; apply congrArg (sumcheckIntegrand cols df termFn wf); funext c
            simp only [Nat.zero_add, UScalar.ofNatCore_val_eq, pref_s]
            by_cases h1 : c.val < r.val
            · simp [h1, show c.val < r.val + 1 by omega]
            · by_cases h2 : c.val = r.val
              · simp [h2]
              · simp [h1, h2, show ¬ c.val < r.val + 1 by omega]
          let samp_u : Usize := UScalar.cast .Usize samp
          have hsamp_u : samp_u.val = samp.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by omega))
          obtain ⟨vals1, hup_v, hvals1_v⟩ := array_update_ok' vals_c samp_u sum_s (by rw [array28_len]; omega)
          have hvals1_at : ∀ (k : ℕ) (hk : k < 28),
              vals1.val[k]'(by rw [array28_len]; exact hk) = if k = samp.val then sum_s else vals_c.val[k]'(by rw [array28_len]; exact hk) := by
            intro k hk; by_cases hks : k = samp.val
            · subst hks; simp [hvals1_v, hsamp_u]
            · rw [ite_eq_right hks]; simp only [hvals1_v, hsamp_u]; exact List.getElem_set_ne (Ne.symm hks) _
          obtain ⟨lp_o, la_o, pt_o, vals_o, hrest_s, hpto_c, hpto_p, hvo_c, hvo_v⟩ :=
            ihs samp1 (by change samp.val + 1 + rs = 28; omega) lp1 la1 pt1 vals1 hpt1_c
              (fun i hi => by have := hpt1_p i (by omega); simp only [pref_s, hi, ↓reduceDIte] at this; exact this)
              (fun k => by rw [hvals1_at k.val k.isLt]; split_ifs <;> [exact csum_s; exact hvc_c k])
              (fun k hk => by
                rw [hvals1_at k.val k.isLt]
                by_cases hks : k.val = samp.val
                · rw [ite_eq_left hks, hsum_s_eq, hks]
                · rw [ite_eq_right hks]; exact hvc_v k (by change k.val < samp.val + 1 at hk; omega))
          refine ⟨lp_o, la_o, pt_o, vals_o, ?_, hpto_c, hpto_p, hvo_c, hvo_v⟩
          have hbody_s : f5w24_prover.prove_sumcheck_f5_loop0_loop0.body cols pub wide d_coeffs
              r remaining half flips flip_here distinct_abs { start := samp, «end» := b28 }
              tables lp_c la_c pt_c none vals_c =
              Result.ok (ControlFlow.cont ({ start := samp1, «end» := b28 }, tables, lp1, la1, pt1, none, vals1)) := by
            unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0.body
            refine bind_step hnext_s ?_
            refine bind_step hqs ?_
            refine lift_step ?_
            refine bind_step hup_pt ?_
            refine bind_step hlp1_ok ?_
            refine bind_step (hla1_step { start := samp1, «end» := b28 }) ?_
            refine bind_step hloop2_ok ?_
            refine lift_step ?_
            exact bind_step hup_v rfl
          unfold f5w24_prover.prove_sumcheck_f5_loop0_loop0; rw [loop]; dsimp only
          rw [hbody_s, bind_ok]; exact hrest_s
      obtain ⟨lp1, la1, pt1, vals1, hloop1_ok, hpt1_c, hpt1_p, hvals1_c, hvals1_v⟩ :=
        hloop1 28#u32 (by decide) 28 0#u32 (by decide) lp la pt (Array.repeat 28#usize Quintic.ZERO) hpt_c hpt_p
          (fun _ => by rw [array_repeat_get]; exact quintic_zero_canon) (fun _ h => by simp at h)
      -- Interpolate + boundary sum check (passes because poly(0) + poly(1) = run!)
      obtain ⟨poly, hpoly_ok, hpoly_c, hpoly_v⟩ := interpolate_28_f_refines vals1 hvals1_c
      obtain ⟨bsum, hbsum_ok, cbsum, absum⟩ := boundary_sum_28_f_refines poly hpoly_c
      have hpoly_match : ∀ t : Fin 28,
          evalPoly28 (fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) (t.val : F) =
            sumcheckRoundEval cols df termFn wf r.val hrlt pref (t.val : F) := fun t => by
        rw [hpoly_v t, hvals1_v t]
      have hbsum_eq : absF bsum = absF run := by
        rw [absum]
        have h0 := hpoly_match ⟨0, by decide⟩; have h1 := hpoly_match ⟨1, by decide⟩
        simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
        rw [h0, h1, hrun_v, sumcheckRoundEval, sumcheckRoundEval]
        -- Partition range (2^(10 - r)) into a < 2^(9 - r) (bit (9 - r) = 0) and a = 2^(9 - r) + a' (bit (9 - r) = 1)
        have h2pow : 2 ^ (10 - r.val) = 2 ^ (9 - r.val) + 2 ^ (9 - r.val) := by
          rw [show 10 - r.val = (9 - r.val) + 1 by omega, pow_succ]; ring
        rw [h2pow, Finset.sum_range_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · apply Finset.sum_congr rfl; intro a ha; congr 1; funext c
          have ha' : a < 2 ^ (9 - r.val) := Finset.mem_range.mp ha
          by_cases h1 : c.val < r.val
          · simp [h1]; rfl
          · by_cases h2 : c.val = r.val
            · simp [h2, Nat.testBit_lt_two_pow ha']
            · simp [h1, h2]
        · apply Finset.sum_congr rfl; intro a ha; congr 1; funext c
          have ha' : a < 2 ^ (9 - r.val) := Finset.mem_range.mp ha
          by_cases h1 : c.val < r.val
          · simp [h1]; rfl
          · by_cases h2 : c.val = r.val
            · have htb : (2 ^ (9 - r.val) + a).testBit (9 - r.val) = true := by
                rw [show 2 ^ (9 - r.val) + a = 2 ^ (9 - r.val) * 1 + a by ring, Nat.testBit_two_pow_mul_add 1 ha']; simp
              simp [h2, htb]
            · have htb : (2 ^ (9 - r.val) + a).testBit (9 - c.val) = a.testBit (9 - c.val) := by
                rw [show 2 ^ (9 - r.val) + a = 2 ^ (9 - r.val) * 1 + a by ring, Nat.testBit_two_pow_mul_add 1 ha']
                simp [show 9 - c.val < 9 - r.val by omega]
              simp [h1, h2, htb]
      have hne_false : core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic bsum run = Result.ok false := by
        rw [quintic_ne_refines bsum run cbsum hrun_c, hbsum_eq]; simp
      -- Serialize poly[0] and poly[2..27], encode_record_f5 (17 + r), hash transcript, draw x
      have hgp0 := array_index_ok' poly 0#usize (by rw [array28_len]; decide)
      obtain ⟨p0_a, hp0_ok, hp0_b⟩ := f_to_le_bytes (poly.val[0]'(by rw [array28_len]; decide))
      let p_init := alloc.vec.Vec.with_capacity U8 (Usize.wrapping_mul 27#usize F_BYTES)
      obtain ⟨p1, hp1_ext, hp1_v⟩ := vec_extend_u8 p_init (Array.to_slice p0_a) (by simp [p_init, alloc.vec.Vec.with_capacity, p0_a.property])
      obtain ⟨p2, hp2_ok, hp2_len, hp2_b⟩ := hser_poly poly p1 (by rw [hp1_v]; simp [p_init, alloc.vec.Vec.with_capacity, p0_a.property])
      let row_u8 : U8 := U8.wrapping_add 17#u8 (UScalar.cast .U8 r)
      have hrow_v : row_u8.val = 17 + r.val := by
        have hrc : (UScalar.cast .U8 r).val = r.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 256; omega)
        unfold row_u8; rw [U8.wrapping_add_val_eq, UScalar.size_def, hrc]
        exact Nat.mod_eq_of_lt (by change 17 + r.val < 256; omega)
      have hshape_row : row_shape_f5 row_u8 = Result.ok (some (2#u8, 540#usize)) :=
        row_shape_sc row_u8 (by omega) (by omega)
      obtain ⟨enc_v, henc_ok, henc_b⟩ := encode_record_f5_refines row_u8 2#u8 540#usize (alloc.vec.Vec.deref p2)
        hshape_row (by simpa [alloc.vec.Vec.deref] using hp2_len) (by decide) (usize_max_ge_big 545 (by decide))
      have hpoly_lag := poly28_unique_eq_interp28 (fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt)))
        (fun t => sumcheckRoundEval cols df termFn wf r.val hrlt pref (t.val : F)) hpoly_match
      have henc_spec : ProverRefine2.bytes enc_v.val =
          [2] ++ le32 540 ++
            ((List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (interp28
              (fun t => sumcheckRoundEval cols df termFn wf r.val hrlt pref (t.val : F)) 0) i).val)).flatten ++
            (List.ofFn (fun j : Fin 26 => (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis
              (interp28 (fun t => sumcheckRoundEval cols df termFn wf r.val hrlt pref (t.val : F)) ⟨j.val + 2, by omega⟩) i).val)).flatten)).flatten) := by
        have hp_init_val : p_init.val = [] := rfl
        rw [henc_b, vec_deref_val', hp2_b, hp1_v, hp_init_val, List.nil_append, Array.val_to_slice, hp0_b]
        rw [quinticBytes_eq_encF _ (hpoly_c ⟨0, by decide⟩), hpoly_lag ⟨0, by decide⟩]
        change [ProverRefine2.byte 2#u8] ++ le32 540 ++ _ = [2] ++ le32 540 ++ _
        have hb2 : ProverRefine2.byte 2#u8 = 2 := rfl
        rw [hb2]; congr 2; apply congrArg List.flatten; apply congrArg List.ofFn; funext j
        rw [quinticBytes_eq_encF _ (hpoly_c ⟨j.val + 2, by omega⟩), hpoly_lag ⟨j.val + 2, by omega⟩]
      have henc_len : enc_v.val.length = 545 := by
        have hbl : (ProverRefine2.bytes enc_v.val).length = enc_v.val.length := by simp [ProverRefine2.bytes]
        rw [← hbl, henc_b]; simp [le32, ProverRefine2.bytes, alloc.vec.Vec.deref, hp2_len]
      let absorbed := O (octets (value cur_st) ++ [0, (160 + (17 + r.val)).toUInt8] ++ ProverRefine2.bytes enc_v.val)
      let blk := O (octets (value absorbed) ++ [1])
      let st1 := O (octets (value absorbed) ++ [2])
      obtain ⟨x_ch, hx_ok, cx_ch, ax_ch⟩ := ordinary_sample_f_refines blk
      obtain ⟨bs1, hbs1_ext, hbs1_v⟩ := vec_extend_u8 cur_bs (alloc.vec.Vec.deref enc_v) (by
        rw [vec_deref_val', henc_len]; omega)
      -- Update point1[r] = x_ch and run1 = eval_poly_28_f poly x_ch
      let r_u : Usize := UScalar.cast .Usize r
      have hr_u : r_u.val = r.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by omega))
      have hmut := array_index_mut_ok' pt1 r_u (by rw [array10_len]; omega)
      let pt2 := Aeneas.Std.Array.set pt1 r_u x_ch
      obtain ⟨run1, hrun1_ok, crun1, arun1⟩ := eval_poly_28_f_refines poly x_ch hpoly_c cx_ch
      have hr1_eq : r1.val = r.val + 1 := rfl
      have htr_next : (sumcheckTrace O cols df termFn wf state r1.val (by omega)).1 = st1 ∧
          (sumcheckTrace O cols df termFn wf state r1.val (by omega)).2.1 =
            (sumcheckTrace O cols df termFn wf state r.val (by omega)).2.1 ++ ProverRefine2.bytes enc_v.val ∧
          (sumcheckTrace O cols df termFn wf state r1.val (by omega)).2.2 =
            (fun c : Fin r1.val => if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF x_ch) := by
        have hstep_tr : sumcheckTrace O cols df termFn wf state (r.val + 1) (by omega) =
            (st1, (sumcheckTrace O cols df termFn wf state r.val (by omega)).2.1 ++ ProverRefine2.bytes enc_v.val,
             fun c : Fin (r.val + 1) => if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF x_ch) := by
          rw [sumcheckTrace_succ]; dsimp only [pref]
          rw [← htrace, ← henc_spec, ax_ch]
        exact ⟨congrArg Prod.fst hstep_tr, congrArg (fun p => p.2.1) hstep_tr, congrArg (fun p => p.2.2) hstep_tr⟩
      have hrun1_val : absF run1 = ∑ a ∈ Finset.range (2 ^ (10 - r1.val)),
          sumcheckIntegrand cols df termFn wf (fun c : Fin 10 =>
            if hc : c.val < r1.val then (sumcheckTrace O cols df termFn wf state r1.val (by omega)).2.2 ⟨c.val, hc⟩
            else if a.testBit (9 - c.val) then 1 else 0) := by
        rw [arun1, hdeg r.val hrlt pref _ hpoly_match (absF x_ch), sumcheckRoundEval]
        have h9 : 10 - r1.val = 9 - r.val := by omega
        rw [h9]; apply Finset.sum_congr rfl; intro a _; apply congrArg (sumcheckIntegrand cols df termFn wf); funext c
        have htr22 := htr_next.2.2
        simp only [htr22]
        by_cases h1 : c.val < r.val
        · simp [h1, show c.val < r1.val by omega]
        · by_cases h2 : c.val = r.val
          · simp [h2, show r.val < r1.val by omega]
          · simp [h1, h2, show ¬ c.val < r1.val by omega]
      -- Fold tables if r < 9, else keep tables (rem = 0 in next step!)
      have hfold_step : ∃ tables3 : f5w24_prover.FoldedF5,
          (∀ {β : Type},
            (if r < 9#u32 then do let t3 ← f5w24_prover.FoldedF5.fold tables r x_ch
                                  Result.ok (ControlFlow.cont (β := β) (({ start := r1, «end» := 10#u32 } : core.ops.range.Range U32), st1, bs1, t3, lp1, la1, pt2, run1, (none : Option verifier.Error)))
             else Result.ok (ControlFlow.cont (β := β) (({ start := r1, «end» := 10#u32 } : core.ops.range.Range U32), st1, bs1, tables, lp1, la1, pt2, run1, (none : Option verifier.Error)))) =
              Result.ok (ControlFlow.cont (β := β) (({ start := r1, «end» := 10#u32 } : core.ops.range.Range U32), st1, bs1, tables3, lp1, la1, pt2, run1, (none : Option verifier.Error)))) ∧
          (r.val < 9 → FoldedF5Inv cols r1.val (by omega) (sumcheckTrace O cols df termFn wf state r1.val (by omega)).2.2 tables3) := by
        by_cases hr9 : r.val < 9
        · obtain ⟨t3, ht3_ok, ht3_inv⟩ := folded_f5_fold_refines cols r hrlt pref tables htab x_ch cx_ch
          refine ⟨t3, fun {_} => by rw [ite_eq_left (show r < 9#u32 from hr9), ht3_ok, bind_ok], fun _ => by rw [htr_next.2.2]; exact ht3_inv⟩
        · exact ⟨tables, fun {_} => by rw [ite_eq_right (show ¬ r < 9#u32 from hr9)], fun h => (hr9 h).elim⟩
      obtain ⟨tables3, hfold_ok, htab3⟩ := hfold_step
      have htab3_cond : r1.val < 10 → FoldedF5Inv cols r1.val (by omega) (sumcheckTrace O cols df termFn wf state r1.val (by omega)).2.2 tables3 :=
        fun hlt10 => htab3 (by change r.val + 1 < 10 at hlt10; omega)
      have hbody_r : f5w24_prover.prove_sumcheck_f5_loop0.body inst hash cols pub wide d_coeffs
          { start := r, «end» := 10#u32 } cur_st cur_bs tables lp la pt run none =
          Result.ok (ControlFlow.cont ({ start := r1, «end» := 10#u32 }, st1, bs1, tables3, lp1, la1, pt2, run1, none)) := by
        have hfl0 : (if r < 6#u32 then Result.ok (0#usize ||| 8#usize) else Result.ok 0#usize) = Result.ok flips0 := by
          unfold flips0; split_ifs <;> rfl
        have hfl1 : (if r < 7#u32 then Result.ok (flips0 ||| 4#usize) else Result.ok flips0) = Result.ok flips := by
          unfold flips; split_ifs <;> rfl
        have hda : (if flip_here then Result.ok (tables, true)
                    else Result.ok (tables, core.option.Option.is_some tables.absorbed)) = Result.ok (tables, distinct_abs) := by
          unfold distinct_abs; split_ifs <;> rfl
        have hrow_byte : ProverRefine2.byte (U8.wrapping_add 160#u8 row_u8) = (160 + (17 + r.val)).toUInt8 := by
          apply UInt8.toNat_inj.mp; unfold ProverRefine2.byte; simp only [UInt8.toNat_ofNat', Nat.toUInt8]
          rw [U8.wrapping_add_val_eq, UScalar.size_def, hrow_v]; simp
        have hd1 : inst.digest hash (Array.to_slice (Array.make 3#usize
            [Array.to_slice cur_st, Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row_u8]), alloc.vec.Vec.deref enc_v])) =
            Result.ok absorbed := by
          rw [hO.1, key_three, Array.val_to_slice, Array.val_to_slice, vec_deref_val']
          dsimp only [absorbed]; congr 1; rw [octets_value]
          simp only [ProverRefine2.bytes, Array.make_val, List.map_cons, List.map_nil, hrow_byte]; rfl
        have hd2 : inst.digest hash (Array.to_slice (Array.make 2#usize [Array.to_slice absorbed, Array.to_slice (Array.make 1#usize [1#u8])])) =
            Result.ok blk := by
          rw [hO.1, key_two, Array.val_to_slice, Array.val_to_slice]; dsimp only [blk]; rw [octets_value]; rfl
        have hd3 : inst.digest hash (Array.to_slice (Array.make 2#usize [Array.to_slice absorbed, Array.to_slice (Array.make 1#usize [2#u8])])) =
            Result.ok st1 := by
          rw [hO.1, key_two, Array.val_to_slice, Array.val_to_slice]; dsimp only [st1]; rw [octets_value]; rfl
        unfold f5w24_prover.prove_sumcheck_f5_loop0.body
        refine bind_step hnext ?_
        refine lift_step ?_
        refine lift_step ?_
        refine bind_step hfl0 ?_
        refine bind_step hfl1 ?_
        refine bind_step (flip_here_match r) ?_
        refine bind_step hda ?_
        refine bind_step hloop1_ok ?_
        refine bind_step hpoly_ok ?_
        refine bind_step hbsum_ok ?_
        refine bind_step hne_false ?_
        refine lift_step ?_
        refine bind_step hgp0 ?_
        refine bind_step hp0_ok ?_
        refine lift_step ?_
        refine bind_step hp1_ext ?_
        refine bind_step hp2_ok ?_
        refine lift_step ?_
        refine lift_step ?_
        refine bind_step henc_ok ?_
        refine lift_step ?_
        refine lift_step ?_
        refine lift_step ?_
        refine lift_step ?_
        refine bind_step hd1 ?_
        refine lift_step ?_
        refine lift_step ?_
        refine lift_step ?_
        refine bind_step hd2 ?_
        refine bind_step hx_ok ?_
        refine lift_step ?_
        refine lift_step ?_
        refine lift_step ?_
        refine bind_step hd3 ?_
        refine bind_step hbs1_ext ?_
        refine lift_step ?_
        refine bind_step hmut ?_
        refine bind_step hrun1_ok ?_
        exact hfold_ok
      have hpt2_c : ∀ i : Fin 10, CanonF (pt2.val[i.val]'(by rw [array10_len]; exact i.isLt)) := fun i => by
        by_cases hir : i.val = r.val
        · have : pt2.val[i.val]'(by rw [array10_len]; exact i.isLt) = x_ch := by
            simp [pt2, Aeneas.Std.Array.set_val_eq, hr_u, hir]
          rw [this]; exact cx_ch
        · have : pt2.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) := by
            simp only [pt2, Aeneas.Std.Array.set_val_eq, hr_u]; exact List.getElem_set_ne (Ne.symm hir) _
          rw [this]; exact hpt1_c i
      have hpt2_p : ∀ i : Fin 10, (hi : i.val < r1.val) →
          absF (pt2.val[i.val]'(by rw [array10_len]; exact i.isLt)) =
            (sumcheckTrace O cols df termFn wf state r1.val (by omega)).2.2 ⟨i.val, hi⟩ := fun i hi => by
        rw [htr_next.2.2]; dsimp only
        by_cases hir : i.val = r.val
        · have : pt2.val[i.val]'(by rw [array10_len]; exact i.isLt) = x_ch := by
            simp [pt2, Aeneas.Std.Array.set_val_eq, hr_u, hir]
          rw [this, dite_eq_right (by omega)]
        · have : pt2.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) := by
            simp only [pt2, Aeneas.Std.Array.set_val_eq, hr_u]; exact List.getElem_set_ne (Ne.symm hir) _
          rw [this, dite_eq_left (by change i.val < r.val + 1 at hi; omega)]; exact hpt1_p i (by change i.val < r.val + 1 at hi; omega)
      have hbs1_tr : ProverRefine2.bytes bs1.val =
          ProverRefine2.bytes sem_bytes.val ++ (sumcheckTrace O cols df termFn wf state r1.val (by omega)).2.1 := by
        rw [hbs1_v, bytes_append, vec_deref_val', hbs_tr, htr_next.2.1, List.append_assoc]
      have hbs1_len : bs1.val.length ≤ 10000 + 545 * r1.val := by
        rw [hbs1_v, List.length_append, vec_deref_val', henc_len]
        change cur_bs.val.length + 545 ≤ 10000 + 545 * (r.val + 1); omega
      obtain ⟨alpha, fv, bytes1, hrest, hαc, hαv, hfc, hfv, hbv⟩ :=
        ih r1 (by change r.val + 1 + rem = 10; omega) st1 bs1 hbs1_len tables3 lp1 la1 pt2 run1
          htr_next.1.symm hbs1_tr htab3_cond hpt2_c hpt2_p crun1 hrun1_val
      refine ⟨alpha, fv, bytes1, ?_, hαc, hαv, hfc, hfv, hbv⟩
      unfold f5w24_prover.prove_sumcheck_f5_loop0; rw [loop]; dsimp only
      rw [hbody_r, bind_ok]; exact hrest
  obtain ⟨alpha, fv, bytes1, hloop0_ok, hαc, hαv, hfc, hfv, hbv⟩ :=
    houter 10 0#u32 (by decide) state sem_bytes (by simpa using hsem_len) tables0
      (alloc.vec.Vec.with_capacity Quintic (Usize.wrapping_mul COLS 512#usize))
      (alloc.vec.Vec.with_capacity Quintic (Usize.wrapping_mul COLS 8#usize))
      (Array.repeat 10#usize Quintic.ZERO) initial_claim
      (by exact (congrArg Prod.fst (sumcheckTrace_zero O cols df termFn wf state (by decide))).symm)
      (by have h0 := sumcheckTrace_zero O cols df termFn wf state (by decide)
          rw [show (sumcheckTrace O cols df termFn wf state (0#u32).val (by decide)).2.1 = [] from congrArg (fun p => p.2.1) h0]
          simp)
      (fun _ => by
        have h0 : (sumcheckTrace O cols df termFn wf state (0#u32).val (by decide)).2.2 = Fin.elim0 := by
          funext c; exact Fin.elim0 c
        rw [h0]; exact htab0_inv)
      (fun _ => by rw [array_repeat_get]; exact quintic_zero_canon)
      (fun _ h => by simp at h) hinit_c
      (by rw [hinit_val]; change _ = ∑ a ∈ Finset.range 1024, _; apply Finset.sum_congr rfl; intro a _
          apply congrArg (sumcheckIntegrand cols df termFn wf); funext c; rw [dite_eq_right (by change ¬ c.val < 0; omega)])
  refine ⟨alpha, fv, bytes1, ?_, hαc, hαv, hfc, hfv, hbv⟩
  unfold f5w24_prover.prove_sumcheck_f5
  rw [htab0_ok, bind_ok, bind_lift, bind_lift]; dsimp only
  rw [hloop0_ok, bind_ok]; rfl

/-! ### 3. `claim_payload` and exact `empty_rows` refinements -/

/-- Mathematical extra claim for lane `l : Fin 30` at `alpha : Fin 10 → F`:
`∑ i : Fin 10, ∑ j : Fin 28, coeff_l[maskSlot i j] * alpha[i]^j`. -/
def extraClaim (coeffF : Fin 30 → Fin 1024 → F) (alpha : Fin 10 → F) (l : Fin 30) : F :=
  ∑ i : Fin 10, ∑ j : Fin 28, coeffF l ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ * alpha i ^ j.val

/-- **Headline `claim_payload` refinement**: returns a 2,400-byte vector encoding
`claims[0..3][0..30]` followed by `extras[0..30]` (matching row 27). -/
theorem claim_payload_refines
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[l.val]'(by rw [base_coeffs.property]; exact l.isLt)).val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (hh1 : ∀ j : Fin 1024, CanonF (h1_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (hh2 : ∀ j : Fin 1024, CanonF (h2_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (alpha : Array Quintic 10#usize)
    (ha : ∀ i : Fin 10, CanonF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt)))
    (claims : Array (Array Quintic 30#usize) 3#usize)
    (_hcl : ∀ (p : Fin 3) (l : Fin 30),
      CanonF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by rw [array30_len]; exact l.isLt))) :
    let coeffF : Fin 30 → Fin 1024 → F := fun l j =>
      if h27 : l.val < 27 then
        algebraMap M F (absM31 ((base_coeffs.val[l.val]'(by rw [base_coeffs.property]; exact h27)).val[j.val]'(by rw [array1024_len]; exact j.isLt)))
      else if l.val = 27 then absF (h1_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
      else if l.val = 28 then absF (h2_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
      else absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
    let af : Fin 10 → F := fun i => absF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))
    let encF (x : F) : Bytes := (List.ofFn (fun k : Fin 5 => le32 (Payload.quinticBasis x k).val)).flatten
    ∃ payload : alloc.vec.Vec U8,
      f5w24_prover.claim_payload base_coeffs h1_coeffs h2_coeffs d_coeffs alpha claims = Result.ok payload ∧
      payload.val.length = 2400 ∧
      ProverRefine2.bytes payload.val =
        (List.ofFn (fun p : Fin 3 =>
          (List.ofFn (fun l : Fin 30 =>
            quinticBytes ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by rw [array30_len]; exact l.isLt)))).flatten)).flatten ++
        (List.ofFn (fun l : Fin 30 => encF (extraClaim coeffF af l))).flatten := by
  dsimp only
  let coeffF : Fin 30 → Fin 1024 → F := fun l j =>
    if h27 : l.val < 27 then
      algebraMap M F (absM31 ((base_coeffs.val[l.val]'(by rw [base_coeffs.property]; exact h27)).val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    else if l.val = 27 then absF (h1_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
    else if l.val = 28 then absF (h2_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
    else absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
  let af : Fin 10 → F := fun i => absF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))
  let encF (x : F) : Bytes := (List.ofFn (fun k : Fin 5 => le32 (Payload.quinticBasis x k).val)).flatten
  -- Loop 0: alpha_pows[i][j] = alpha[i]^j
  have hpow_inner : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 28) (i : Usize) (hi : i.val < 10)
      (ap : Array (Array Quintic 28#usize) 10#usize) (p : Quintic)
      (hap_c : ∀ (i' : Fin 10) (j' : Fin 28),
        CanonF ((ap.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt)))
      (hap_v : ∀ (i' : Fin 10) (j' : Fin 28), (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) →
        absF ((ap.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt)) =
          af i' ^ j'.val)
      (hp_c : CanonF p) (hp_v : absF p = af ⟨i.val, hi⟩ ^ j.val),
      ∃ ap1 : Array (Array Quintic 28#usize) 10#usize,
        f5w24_prover.claim_payload_loop0_loop0 { start := j, «end» := 28#usize } alpha ap i p = Result.ok ap1 ∧
        (∀ (i' : Fin 10) (j' : Fin 28),
          CanonF ((ap1.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt))) ∧
        (∀ (i' : Fin 10) (j' : Fin 28), (i'.val < i.val ∨ i'.val = i.val) →
          absF ((ap1.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt)) =
            af i' ^ j'.val) := by
    intro rem; induction rem with
    | zero =>
      intro j hj i hi ap p hap_c hap_v _ _
      have hje : j = 28#usize := UScalar.val_eq_imp _ _ (by change j.val = 28; omega)
      subst hje
      refine ⟨ap, ?_, hap_c, fun i' j' h => hap_v i' j' (by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr ⟨h2, j'.isLt⟩)⟩
      unfold f5w24_prover.claim_payload_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.claim_payload_loop0_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj i hi ap p hap_c hap_v hp_c hp_v
      have hjlt : j.val < 28 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j 28#usize (by change j.val < 28; exact hjlt) (by decide)
      have hmut := array_index_mut_ok' ap i (by rw [array10_len]; exact hi)
      let row_i := ap.val[i.val]'(by rw [array10_len]; exact hi)
      obtain ⟨row1, hup, hrow1_v⟩ := array_update_ok' row_i j p (by rw [array28_len]; exact hjlt)
      have hga := array_index_ok' alpha i (by rw [array10_len]; exact hi)
      obtain ⟨p1, hp1_ok, cp1, ap1_v⟩ := f_mul p (alpha.val[i.val]'(by rw [array10_len]; exact hi)) hp_c (ha ⟨i.val, hi⟩)
      let ap_mid := Aeneas.Std.Array.set ap i row1
      have hap_at : ∀ (i' : Fin 10) (j' : Fin 28),
          (ap_mid.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt) =
            if i'.val = i.val ∧ j'.val = j.val then p
            else (ap.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt) := by
        intro i' j'
        by_cases hii : i'.val = i.val
        · have hr : ap_mid.val[i'.val]'(by rw [array10_len]; exact i'.isLt) = row1 := by
            simp [ap_mid, Aeneas.Std.Array.set_val_eq, hii]
          rw [hr]; by_cases hjj : j'.val = j.val
          · rw [ite_eq_left ⟨hii, hjj⟩]; simp [hrow1_v, hjj]
          · rw [ite_eq_right (fun h => hjj h.2)]; simp only [hrow1_v, row_i, hii]; exact List.getElem_set_ne (Ne.symm hjj) _
        · have hr : ap_mid.val[i'.val]'(by rw [array10_len]; exact i'.isLt) = ap.val[i'.val]'(by rw [array10_len]; exact i'.isLt) := by
            simp only [ap_mid, Aeneas.Std.Array.set_val_eq]; exact List.getElem_set_ne (Ne.symm hii) _
          rw [hr, ite_eq_right (fun h => hii h.1)]
      obtain ⟨ap_out, hrest, hapo_c, hapo_v⟩ := ih j1 (by change j.val + 1 + rem = 28; omega) i hi ap_mid p1
        (fun i' j' => by rw [hap_at i' j']; split_ifs <;> [exact hp_c; exact hap_c i' j'])
        (fun i' j' h => by
          rw [hap_at i' j']
          by_cases heq : i'.val = i.val ∧ j'.val = j.val
          · rw [ite_eq_left heq, hp_v, heq.2]
            exact congrArg (fun idx : Fin 10 => af idx ^ j.val) (Fin.ext heq.1.symm : (⟨i.val, hi⟩ : Fin 10) = i')
          · rw [ite_eq_right heq]; exact hap_v i' j' (by
              rcases h with h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h2, by change j'.val < j.val + 1 at h3; omega⟩))
        cp1 (by rw [ap1_v, hp_v]; change af ⟨i.val, hi⟩ ^ j.val * af ⟨i.val, hi⟩ = af ⟨i.val, hi⟩ ^ (j.val + 1); rw [pow_succ])
      refine ⟨ap_out, ?_, hapo_c, hapo_v⟩
      have hbody : f5w24_prover.claim_payload_loop0_loop0.body alpha i { start := j, «end» := 28#usize } ap p =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := 28#usize }, ap_mid, p1)) := by
        unfold f5w24_prover.claim_payload_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hmut, prod_bind_ok, hup, bind_ok, hga, bind_ok, hp1_ok, bind_ok]
      unfold f5w24_prover.claim_payload_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have hpow_outer : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10)
      (ap : Array (Array Quintic 28#usize) 10#usize)
      (hap_c : ∀ (i' : Fin 10) (j' : Fin 28),
        CanonF ((ap.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt)))
      (hap_v : ∀ (i' : Fin 10) (j' : Fin 28), i'.val < i.val →
        absF ((ap.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt)) =
          af i' ^ j'.val),
      ∃ ap1 : Array (Array Quintic 28#usize) 10#usize,
        f5w24_prover.claim_payload_loop0 { start := i, «end» := 10#usize } alpha ap = Result.ok ap1 ∧
        (∀ (i' : Fin 10) (j' : Fin 28),
          CanonF ((ap1.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt))) ∧
        (∀ (i' : Fin 10) (j' : Fin 28),
          absF ((ap1.val[i'.val]'(by rw [array10_len]; exact i'.isLt)).val[j'.val]'(by rw [array28_len]; exact j'.isLt)) =
            af i' ^ j'.val) := by
    intro rem; induction rem with
    | zero =>
      intro i hi ap hap_c hap_v
      have hie : i = 10#usize := UScalar.val_eq_imp _ _ (by change i.val = 10; omega)
      subst hie
      refine ⟨ap, ?_, hap_c, fun i' j' => hap_v i' j' i'.isLt⟩
      unfold f5w24_prover.claim_payload_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.claim_payload_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi ap hap_c hap_v
      have hilt : i.val < 10 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' i 10#usize (by change i.val < 10; exact hilt) (by decide)
      obtain ⟨ap_m, hm_ok, hm_c, hm_v⟩ := hpow_inner 28 0#usize (by decide) i hilt ap Quintic.ONE hap_c
        (fun i' j' h => by rcases h with h1 | ⟨_, h2⟩; exact hap_v i' j' h1; simp at h2)
        quintic_one_canon' (by rw [quintic_one_abs']; simp)
      obtain ⟨ap_o, ho_ok, ho_c, ho_v⟩ := ih i1 (by change i.val + 1 + rem = 10; omega) ap_m hm_c
        (fun i' j' h => hm_v i' j' (by change i'.val < i.val + 1 at h; omega))
      refine ⟨ap_o, ?_, ho_c, ho_v⟩
      have hbody : f5w24_prover.claim_payload_loop0.body alpha { start := i, «end» := 10#usize } ap =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := 10#usize }, ap_m)) := by
        unfold f5w24_prover.claim_payload_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hm_ok, bind_ok]
      unfold f5w24_prover.claim_payload_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact ho_ok
  obtain ⟨alpha_pows, hap_ok, hap_c, hap_v⟩ := hpow_outer 10 0#usize (by decide)
    (Array.repeat 10#usize (Array.repeat 28#usize Quintic.ZERO))
    (fun _ _ => by rw [array_repeat_get, array_repeat_get]; exact quintic_zero_canon)
    (fun _ _ h => by simp at h)
  -- Helper for start(i) and slot(i, j)
  have hstart_slot : ∀ (i : Usize) (hi : i.val < 10),
      ∃ st : Usize,
        (if i < 8#usize then do let i1 ← lift (Usize.wrapping_mul 32#usize i); Result.ok (Usize.wrapping_add 64#usize i1)
         else do let i1 ← lift (Usize.wrapping_sub i 8#usize); let i2 ← lift (Usize.wrapping_mul 32#usize i1)
                 Result.ok (Usize.wrapping_add 960#usize i2)) = Result.ok st ∧
        st.val = (if i.val < 8 then 64 + 32 * i.val else 960 + 32 * (i.val - 8)) := by
    intro i hi
    by_cases h8 : i.val < 8
    · have h1 : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 32 * i.val ≤ 2 ^ 30; omega))
      have h2 : (Usize.wrapping_add 64#usize (Usize.wrapping_mul 32#usize i)).val = 64 + 32 * i.val := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h1]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 64 + 32 * i.val ≤ 2 ^ 30; omega))
      refine ⟨Usize.wrapping_add 64#usize (Usize.wrapping_mul 32#usize i),
        by rw [ite_eq_left (show i < 8#usize from h8), bind_lift], by rw [h2, ite_eq_left h8]⟩
    · have h1 : (Usize.wrapping_sub i 8#usize).val = i.val - 8 := by
        rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
        have hsz : 16 ≤ 2 ^ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
        have heq_sub : i.val + (2 ^ UScalarTy.Usize.numBits - 8) = 2 ^ UScalarTy.Usize.numBits + (i.val - 8) := by omega
        change (i.val + (2 ^ UScalarTy.Usize.numBits - 8)) % 2 ^ UScalarTy.Usize.numBits = i.val - 8
        rw [heq_sub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (Usize.wrapping_mul 32#usize (Usize.wrapping_sub i 8#usize)).val = 32 * (i.val - 8) := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, h1]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 32 * (i.val - 8) ≤ 2 ^ 30; omega))
      have h3 : (Usize.wrapping_add 960#usize (Usize.wrapping_mul 32#usize (Usize.wrapping_sub i 8#usize))).val =
          960 + 32 * (i.val - 8) := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h2]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 960 + 32 * (i.val - 8) ≤ 2 ^ 30; omega))
      refine ⟨Usize.wrapping_add 960#usize (Usize.wrapping_mul 32#usize (Usize.wrapping_sub i 8#usize)),
        by rw [ite_eq_right (show ¬ i < 8#usize from h8), bind_lift, bind_lift], by rw [h3, ite_eq_right h8]⟩
  have hslot_k : ∀ (i st j : Usize) (hi : i.val < 10) (hj : j.val < 28)
      (hst : st.val = if i.val < 8 then 64 + 32 * i.val else 960 + 32 * (i.val - 8)),
      let q : Usize := UScalar.ofNatCore (j.val / 14) (usize_lt_pow_big _ (by omega))
      let k : Usize := Usize.wrapping_add (Usize.wrapping_add st j) (Usize.wrapping_mul 2#usize q)
      j / 14#usize = Result.ok q ∧ k.val = maskSlot i.val j.val := by
    intro i st j hi hj hst
    dsimp only
    let q : Usize := UScalar.ofNatCore (j.val / 14) (usize_lt_pow_big _ (by omega))
    have hdiv : j / 14#usize = Result.ok q := by
      have hbv : (14#usize).bv ≠ 0 := by decide
      change UScalar.div j 14#usize = Result.ok q
      unfold UScalar.div
      simp only [bne_iff_ne, ne_eq, hbv, not_false_eq_true, ↓reduceIte, BitVec.udiv_eq]
      apply congrArg Result.ok; apply UScalar.val_eq_imp
      have hudiv : ∀ a b : Usize, (a.bv / b.bv).toNat = a.val / b.val := fun _ _ => BitVec.toNat_udiv
      exact hudiv j 14#usize
    have h1 : (Usize.wrapping_add st j).val = st.val + j.val := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by split_ifs at hst <;> omega))
    have h2 : (Usize.wrapping_mul 2#usize q).val = 2 * (j.val / 14) := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 2 * (j.val / 14) ≤ 2 ^ 30; omega))
    have h3 : (Usize.wrapping_add (Usize.wrapping_add st j) (Usize.wrapping_mul 2#usize q)).val =
        maskSlot i.val j.val := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, h1, h2]
      rw [Nat.mod_eq_of_lt (usize_lt_pow_big _ (by split_ifs at hst <;> omega)), hst]; rfl
    exact ⟨hdiv, h3⟩
  -- Loop 1: compute extras[0..30)
  have hextra_base : ∀ (l : Fin 27),
      ∃ s : Quintic,
        f5w24_prover.claim_payload_loop1_loop0 { start := 0#usize, «end» := 10#usize } alpha_pows Quintic.ZERO
          (base_coeffs.val[l.val]'(by rw [base_coeffs.property]; exact l.isLt)) = Result.ok s ∧
        CanonF s ∧ absF s = extraClaim coeffF af ⟨l.val, by omega⟩ := by
    intro l
    let coeff := base_coeffs.val[l.val]'(by rw [base_coeffs.property]; exact l.isLt)
    have hinner : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 28) (i st : Usize) (hi : i.val < 10)
        (hst : st.val = if i.val < 8 then 64 + 32 * i.val else 960 + 32 * (i.val - 8))
        (acc : Quintic) (hacc : CanonF acc),
        ∃ out : Quintic,
          f5w24_prover.claim_payload_loop1_loop0_loop0 { start := j, «end» := 28#usize } alpha_pows acc coeff i st = Result.ok out ∧
          CanonF out ∧ absF out = absF acc + ∑ d : Fin rem,
            coeffF ⟨l.val, by omega⟩ ⟨maskSlot i.val (j.val + d.val), maskSlot_lt i.val (j.val + d.val) hi (by omega)⟩ *
              af ⟨i.val, hi⟩ ^ (j.val + d.val) := by
      intro rem; induction rem with
      | zero =>
        intro j hj i st hi hst acc hacc
        have hje : j = 28#usize := UScalar.val_eq_imp _ _ (by change j.val = 28; omega)
        subst hje
        refine ⟨acc, ?_, hacc, by simp⟩
        unfold f5w24_prover.claim_payload_loop1_loop0_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.claim_payload_loop1_loop0_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro j hj i st hi hst acc hacc
        have hjlt : j.val < 28 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt' j 28#usize (by change j.val < 28; exact hjlt) (by decide)
        obtain ⟨hdiv, hk_v⟩ := hslot_k i st j hi hjlt hst
        let qk : Usize := UScalar.ofNatCore (j.val / 14) (usize_lt_pow_big _ (by omega))
        let k : Usize := Usize.wrapping_add (Usize.wrapping_add st j) (Usize.wrapping_mul 2#usize qk)
        have hga := array_index_ok' alpha_pows i (by rw [array10_len]; exact hi)
        have hgq := array_index_ok' (alpha_pows.val[i.val]'(by rw [array10_len]; exact hi)) j (by rw [array28_len]; exact hjlt)
        have hmk := maskSlot_lt i.val j.val hi hjlt
        have hgc := array_index_ok' coeff k (by rw [array1024_len, hk_v]; exact hmk)
        obtain ⟨q1, hq1, cq1, aq1⟩ := f_mul_m31 _ _ (hap_c ⟨i.val, hi⟩ ⟨j.val, hjlt⟩) (hbase l ⟨k.val, by rw [hk_v]; exact hmk⟩)
        obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_add acc q1 hacc cq1
        obtain ⟨out, hrest, cout, aout⟩ := ih j1 (by change j.val + 1 + rem = 28; omega) i st hi hst acc1 cacc1
        refine ⟨out, ?_, cout, ?_⟩
        · have hbody : f5w24_prover.claim_payload_loop1_loop0_loop0.body alpha_pows coeff i st { start := j, «end» := 28#usize } acc =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := 28#usize }, acc1)) := by
            unfold f5w24_prover.claim_payload_loop1_loop0_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [bind_lift, hdiv, bind_ok, bind_lift, bind_lift]
            dsimp only [k, qk] at hgc hq1 hacc1
            rw [hga, bind_ok, hgq, bind_ok, hgc, bind_ok, hq1, bind_ok, hacc1, bind_ok]
          unfold f5w24_prover.claim_payload_loop1_loop0_loop0; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · rw [aout, aacc1, aq1, hap_v ⟨i.val, hi⟩ ⟨j.val, hjlt⟩]
          rw [Fin.sum_univ_succ (n := rem)]
          have hterm0 : coeffF ⟨l.val, by omega⟩ ⟨maskSlot i.val (j.val + (0 : Fin (rem + 1)).val), maskSlot_lt i.val (j.val + (0 : Fin (rem + 1)).val) hi (by omega)⟩ =
              algebraMap M F (absM31 (coeff.val[k.val]'(by rw [array1024_len, hk_v]; exact hmk))) := by
            have hk_eq : maskSlot i.val j.val = k.val := hk_v.symm
            unfold coeffF; simp only [Fin.val_zero, dite_eq_left l.isLt, coeff, Nat.add_zero, hk_eq]
          rw [hterm0]; simp only [Fin.val_zero, Nat.add_zero]
          have hrest_eq : ∑ d : Fin rem,
              coeffF ⟨l.val, by omega⟩ ⟨maskSlot i.val (j1.val + d.val), maskSlot_lt i.val (j1.val + d.val) hi (by change j.val + 1 + d.val < 28; omega)⟩ *
                af ⟨i.val, hi⟩ ^ (j1.val + d.val) =
            ∑ d : Fin rem,
              coeffF ⟨l.val, by omega⟩ ⟨maskSlot i.val (j.val + d.succ.val), maskSlot_lt i.val (j.val + d.succ.val) hi (by simp; omega)⟩ *
                af ⟨i.val, hi⟩ ^ (j.val + d.succ.val) := by
            apply Finset.sum_congr rfl; intro d _
            have heq : j1.val + d.val = j.val + d.succ.val := by change j.val + 1 + d.val = j.val + (d.val + 1); omega
            simp only [heq]
          rw [hrest_eq]; ring
    have houter_b : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10) (acc : Quintic) (hacc : CanonF acc),
        ∃ out : Quintic,
          f5w24_prover.claim_payload_loop1_loop0 { start := i, «end» := 10#usize } alpha_pows acc coeff = Result.ok out ∧
          CanonF out ∧ absF out = absF acc + ∑ d : Fin rem, ∑ j : Fin 28,
            coeffF ⟨l.val, by omega⟩ ⟨maskSlot (i.val + d.val) j.val, maskSlot_lt (i.val + d.val) j.val (by omega) j.isLt⟩ *
              af ⟨i.val + d.val, by omega⟩ ^ j.val := by
      intro rem; induction rem with
      | zero =>
        intro i hi acc hacc
        have hie : i = 10#usize := UScalar.val_eq_imp _ _ (by change i.val = 10; omega)
        subst hie
        refine ⟨acc, ?_, hacc, by simp⟩
        unfold f5w24_prover.claim_payload_loop1_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.claim_payload_loop1_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro i hi acc hacc
        have hilt : i.val < 10 := by omega
        let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt' i 10#usize (by change i.val < 10; exact hilt) (by decide)
        obtain ⟨st, hst_ok, hst_v⟩ := hstart_slot i hilt
        obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := hinner 28 0#usize (by decide) i st hilt hst_v acc hacc
        obtain ⟨out, hrest, cout, aout⟩ := ih i1 (by change i.val + 1 + rem = 10; omega) acc1 cacc1
        refine ⟨out, ?_, cout, ?_⟩
        · have hbody : f5w24_prover.claim_payload_loop1_loop0.body alpha_pows coeff { start := i, «end» := 10#usize } acc =
              Result.ok (ControlFlow.cont ({ start := i1, «end» := 10#usize }, acc1)) := by
            unfold f5w24_prover.claim_payload_loop1_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only; rw [hst_ok, bind_ok, hacc1, bind_ok]
          unfold f5w24_prover.claim_payload_loop1_loop0; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · rw [aout, aacc1, Fin.sum_univ_succ (n := rem)]
          have h28 : ∑ d : Fin 28,
              coeffF ⟨l.val, by omega⟩ ⟨maskSlot i.val ((0#usize).val + d.val), maskSlot_lt i.val ((0#usize).val + d.val) hilt (by change 0 + d.val < 28; omega)⟩ *
                af ⟨i.val, hilt⟩ ^ ((0#usize).val + d.val) =
              ∑ j : Fin 28, coeffF ⟨l.val, by omega⟩ ⟨maskSlot (i.val + (0 : Fin (rem + 1)).val) j.val, maskSlot_lt (i.val + (0 : Fin (rem + 1)).val) j.val (by omega) j.isLt⟩ *
                af ⟨i.val + (0 : Fin (rem + 1)).val, by omega⟩ ^ j.val := by
            apply Finset.sum_congr rfl; intro j _; simp
          have hrest_eq : ∑ d : Fin rem, ∑ j : Fin 28,
              coeffF ⟨l.val, by omega⟩ ⟨maskSlot (i1.val + d.val) j.val, maskSlot_lt (i1.val + d.val) j.val (by change i.val + 1 + d.val < 10; omega) j.isLt⟩ *
                af ⟨i1.val + d.val, by change i.val + 1 + d.val < 10; omega⟩ ^ j.val =
            ∑ d : Fin rem, ∑ j : Fin 28,
              coeffF ⟨l.val, by omega⟩ ⟨maskSlot (i.val + d.succ.val) j.val, maskSlot_lt (i.val + d.succ.val) j.val (by simp; omega) j.isLt⟩ *
                af ⟨i.val + d.succ.val, by simp; omega⟩ ^ j.val := by
            apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro j _
            have heq : i1.val + d.val = i.val + d.succ.val := by change i.val + 1 + d.val = i.val + (d.val + 1); omega
            simp only [heq]
          rw [h28, hrest_eq]; ring
    obtain ⟨s, hs_ok, cs, as_v⟩ := houter_b 10 0#usize (by decide) Quintic.ZERO quintic_zero_canon
    refine ⟨s, hs_ok, cs, ?_⟩
    rw [as_v, quintic_zero_abs, zero_add, extraClaim]
    apply Finset.sum_congr rfl; intro i _; simp
  have hextra_ext : ∀ (l : Usize) (hl1 : 27 ≤ l.val) (hl2 : l.val < 30),
      ∃ s : Quintic,
        f5w24_prover.claim_payload_loop1_loop1 { start := 0#usize, «end» := 10#usize } h1_coeffs h2_coeffs d_coeffs
          alpha_pows l Quintic.ZERO = Result.ok s ∧
        CanonF s ∧ absF s = extraClaim coeffF af ⟨l.val, hl2⟩ := by
    intro l hl1 hl2
    have hinner : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 28) (i st : Usize) (hi : i.val < 10)
        (hst : st.val = if i.val < 8 then 64 + 32 * i.val else 960 + 32 * (i.val - 8))
        (acc : Quintic) (hacc : CanonF acc),
        ∃ out : Quintic,
          f5w24_prover.claim_payload_loop1_loop1_loop0 { start := j, «end» := 28#usize } h1_coeffs h2_coeffs d_coeffs
            alpha_pows l acc i st = Result.ok out ∧
          CanonF out ∧ absF out = absF acc + ∑ d : Fin rem,
            coeffF ⟨l.val, hl2⟩ ⟨maskSlot i.val (j.val + d.val), maskSlot_lt i.val (j.val + d.val) hi (by omega)⟩ *
              af ⟨i.val, hi⟩ ^ (j.val + d.val) := by
      intro rem; induction rem with
      | zero =>
        intro j hj i st hi hst acc hacc
        have hje : j = 28#usize := UScalar.val_eq_imp _ _ (by change j.val = 28; omega)
        subst hje
        refine ⟨acc, ?_, hacc, by simp⟩
        unfold f5w24_prover.claim_payload_loop1_loop1_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.claim_payload_loop1_loop1_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro j hj i st hi hst acc hacc
        have hjlt : j.val < 28 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt' j 28#usize (by change j.val < 28; exact hjlt) (by decide)
        obtain ⟨hdiv, hk_v⟩ := hslot_k i st j hi hjlt hst
        let qk : Usize := UScalar.ofNatCore (j.val / 14) (usize_lt_pow_big _ (by omega))
        let k : Usize := Usize.wrapping_add (Usize.wrapping_add st j) (Usize.wrapping_mul 2#usize qk)
        have hga := array_index_ok' alpha_pows i (by rw [array10_len]; exact hi)
        have hgq := array_index_ok' (alpha_pows.val[i.val]'(by rw [array10_len]; exact hi)) j (by rw [array28_len]; exact hjlt)
        have hmk := maskSlot_lt i.val j.val hi hjlt
        let cval : Quintic :=
          if l.val = 27 then h1_coeffs.val[k.val]'(by rw [array1024_len, hk_v]; exact hmk)
          else if l.val = 28 then h2_coeffs.val[k.val]'(by rw [array1024_len, hk_v]; exact hmk)
          else d_coeffs.val[k.val]'(by rw [array1024_len, hk_v]; exact hmk)
        have hcval_c : CanonF cval := by
          unfold cval; split_ifs
          · exact hh1 ⟨k.val, by rw [hk_v]; exact hmk⟩
          · exact hh2 ⟨k.val, by rw [hk_v]; exact hmk⟩
          · exact hd ⟨k.val, by rw [hk_v]; exact hmk⟩
        have hcval_ok : (if l = 27#usize then do let q2 ← Array.index_usize h1_coeffs k; Result.ok (({ start := j1, «end» := 28#usize } : core.ops.range.Range Usize), q2)
            else do let q2 ← if l = 28#usize then Array.index_usize h2_coeffs k else Array.index_usize d_coeffs k
                    Result.ok (({ start := j1, «end» := 28#usize } : core.ops.range.Range Usize), q2)) = Result.ok (({ start := j1, «end» := 28#usize } : core.ops.range.Range Usize), cval) := by
          by_cases h27 : l.val = 27
          · have he27 : l = 27#usize := UScalar.val_eq_imp _ _ h27
            rw [ite_eq_left he27, array_index_ok' h1_coeffs k (by rw [array1024_len, hk_v]; exact hmk), bind_ok]
            simp [cval, h27]
          · have hne27 : l ≠ 27#usize := fun h => h27 (congrArg UScalar.val h)
            rw [ite_eq_right hne27]
            by_cases h28 : l.val = 28
            · have he28 : l = 28#usize := UScalar.val_eq_imp _ _ h28
              rw [ite_eq_left he28, array_index_ok' h2_coeffs k (by rw [array1024_len, hk_v]; exact hmk), bind_ok]
              simp [cval, h28]
            · have hne28 : l ≠ 28#usize := fun h => h28 (congrArg UScalar.val h)
              rw [ite_eq_right hne28, array_index_ok' d_coeffs k (by rw [array1024_len, hk_v]; exact hmk), bind_ok]
              simp [cval, h27, h28]
        obtain ⟨q2, hq2, cq2, aq2⟩ := f_mul _ cval (hap_c ⟨i.val, hi⟩ ⟨j.val, hjlt⟩) hcval_c
        obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_add acc q2 hacc cq2
        obtain ⟨out, hrest, cout, aout⟩ := ih j1 (by change j.val + 1 + rem = 28; omega) i st hi hst acc1 cacc1
        refine ⟨out, ?_, cout, ?_⟩
        · have hbody : f5w24_prover.claim_payload_loop1_loop1_loop0.body h1_coeffs h2_coeffs d_coeffs alpha_pows l i st
              { start := j, «end» := 28#usize } acc = Result.ok (ControlFlow.cont ({ start := j1, «end» := 28#usize }, acc1)) := by
            unfold f5w24_prover.claim_payload_loop1_loop1_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [bind_lift, hdiv, bind_ok, bind_lift, bind_lift]
            dsimp only [k, qk] at hcval_ok
            rw [hga, bind_ok, hgq, bind_ok, hcval_ok, prod_bind_ok, hq2, bind_ok, hacc1, bind_ok]
          unfold f5w24_prover.claim_payload_loop1_loop1_loop0; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · rw [aout, aacc1, aq2, hap_v ⟨i.val, hi⟩ ⟨j.val, hjlt⟩]
          rw [Fin.sum_univ_succ (n := rem)]
          have hterm0 : coeffF ⟨l.val, hl2⟩ ⟨maskSlot i.val (j.val + (0 : Fin (rem + 1)).val), maskSlot_lt i.val (j.val + (0 : Fin (rem + 1)).val) hi (by omega)⟩ = absF cval := by
            have hk_eq : maskSlot i.val j.val = k.val := hk_v.symm
            unfold coeffF cval
            rw [dite_eq_right (by omega : ¬ l.val < 27)]
            simp only [Fin.val_zero, Nat.add_zero]
            split_ifs <;> simp only [hk_eq]
          rw [hterm0]; simp only [Fin.val_zero, Nat.add_zero]
          have hrest_eq : ∑ d : Fin rem,
              coeffF ⟨l.val, hl2⟩ ⟨maskSlot i.val (j1.val + d.val), maskSlot_lt i.val (j1.val + d.val) hi (by change j.val + 1 + d.val < 28; omega)⟩ *
                af ⟨i.val, hi⟩ ^ (j1.val + d.val) =
            ∑ d : Fin rem,
              coeffF ⟨l.val, hl2⟩ ⟨maskSlot i.val (j.val + d.succ.val), maskSlot_lt i.val (j.val + d.succ.val) hi (by simp; omega)⟩ *
                af ⟨i.val, hi⟩ ^ (j.val + d.succ.val) := by
            apply Finset.sum_congr rfl; intro d _
            have heq : j1.val + d.val = j.val + d.succ.val := by change j.val + 1 + d.val = j.val + (d.val + 1); omega
            simp only [heq]
          rw [hrest_eq]; ring
    have houter_e : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10) (acc : Quintic) (hacc : CanonF acc),
        ∃ out : Quintic,
          f5w24_prover.claim_payload_loop1_loop1 { start := i, «end» := 10#usize } h1_coeffs h2_coeffs d_coeffs
            alpha_pows l acc = Result.ok out ∧
          CanonF out ∧ absF out = absF acc + ∑ d : Fin rem, ∑ j : Fin 28,
            coeffF ⟨l.val, hl2⟩ ⟨maskSlot (i.val + d.val) j.val, maskSlot_lt (i.val + d.val) j.val (by omega) j.isLt⟩ *
              af ⟨i.val + d.val, by omega⟩ ^ j.val := by
      intro rem; induction rem with
      | zero =>
        intro i hi acc hacc
        have hie : i = 10#usize := UScalar.val_eq_imp _ _ (by change i.val = 10; omega)
        subst hie
        refine ⟨acc, ?_, hacc, by simp⟩
        unfold f5w24_prover.claim_payload_loop1_loop1; rw [loop]; dsimp only
        unfold f5w24_prover.claim_payload_loop1_loop1.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro i hi acc hacc
        have hilt : i.val < 10 := by omega
        let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt' i 10#usize (by change i.val < 10; exact hilt) (by decide)
        obtain ⟨st, hst_ok, hst_v⟩ := hstart_slot i hilt
        obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := hinner 28 0#usize (by decide) i st hilt hst_v acc hacc
        obtain ⟨out, hrest, cout, aout⟩ := ih i1 (by change i.val + 1 + rem = 10; omega) acc1 cacc1
        refine ⟨out, ?_, cout, ?_⟩
        · have hbody : f5w24_prover.claim_payload_loop1_loop1.body h1_coeffs h2_coeffs d_coeffs alpha_pows l
              { start := i, «end» := 10#usize } acc = Result.ok (ControlFlow.cont ({ start := i1, «end» := 10#usize }, acc1)) := by
            unfold f5w24_prover.claim_payload_loop1_loop1.body
            rw [hnext, prod_bind_ok]; dsimp only; rw [hst_ok, bind_ok, hacc1, bind_ok]
          unfold f5w24_prover.claim_payload_loop1_loop1; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · rw [aout, aacc1, Fin.sum_univ_succ (n := rem)]
          have h28 : ∑ d : Fin 28,
              coeffF ⟨l.val, hl2⟩ ⟨maskSlot i.val ((0#usize).val + d.val), maskSlot_lt i.val ((0#usize).val + d.val) hilt (by change 0 + d.val < 28; omega)⟩ *
                af ⟨i.val, hilt⟩ ^ ((0#usize).val + d.val) =
              ∑ j : Fin 28, coeffF ⟨l.val, hl2⟩ ⟨maskSlot (i.val + (0 : Fin (rem + 1)).val) j.val, maskSlot_lt (i.val + (0 : Fin (rem + 1)).val) j.val (by omega) j.isLt⟩ *
                af ⟨i.val + (0 : Fin (rem + 1)).val, by omega⟩ ^ j.val := by
            apply Finset.sum_congr rfl; intro j _; simp
          have hrest_eq : ∑ d : Fin rem, ∑ j : Fin 28,
              coeffF ⟨l.val, hl2⟩ ⟨maskSlot (i1.val + d.val) j.val, maskSlot_lt (i1.val + d.val) j.val (by change i.val + 1 + d.val < 10; omega) j.isLt⟩ *
                af ⟨i1.val + d.val, by change i.val + 1 + d.val < 10; omega⟩ ^ j.val =
            ∑ d : Fin rem, ∑ j : Fin 28,
              coeffF ⟨l.val, hl2⟩ ⟨maskSlot (i.val + d.succ.val) j.val, maskSlot_lt (i.val + d.succ.val) j.val (by simp; omega) j.isLt⟩ *
                af ⟨i.val + d.succ.val, by simp; omega⟩ ^ j.val := by
            apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro j _
            have heq : i1.val + d.val = i.val + d.succ.val := by change i.val + 1 + d.val = i.val + (d.val + 1); omega
            simp only [heq]
          rw [h28, hrest_eq]; ring
    obtain ⟨s, hs_ok, cs, as_v⟩ := houter_e 10 0#usize (by decide) Quintic.ZERO quintic_zero_canon
    refine ⟨s, hs_ok, cs, ?_⟩
    rw [as_v, quintic_zero_abs, zero_add, extraClaim]
    apply Finset.sum_congr rfl; intro i _; simp
  have hextras_loop : ∀ (rem : ℕ) (l : Usize) (_ : l.val + rem = 30) (ex : Array Quintic 30#usize)
      (hex_c : ∀ k : Fin 30, CanonF (ex.val[k.val]'(by rw [array30_len]; exact k.isLt)))
      (hex_v : ∀ k : Fin 30, k.val < l.val → absF (ex.val[k.val]'(by rw [array30_len]; exact k.isLt)) = extraClaim coeffF af k),
      ∃ ex1 : Array Quintic 30#usize,
        f5w24_prover.claim_payload_loop1 { start := l, «end» := COLS } base_coeffs h1_coeffs h2_coeffs d_coeffs
          alpha_pows ex = Result.ok ex1 ∧
        (∀ k : Fin 30, CanonF (ex1.val[k.val]'(by rw [array30_len]; exact k.isLt))) ∧
        (∀ k : Fin 30, absF (ex1.val[k.val]'(by rw [array30_len]; exact k.isLt)) = extraClaim coeffF af k) := by
    intro rem; induction rem with
    | zero =>
      intro l hl ex hex_c hex_v
      have hle : l = COLS := UScalar.val_eq_imp _ _ (by rw [COLS]; change l.val = 30; omega)
      subst hle
      refine ⟨ex, ?_, hex_c, fun k => hex_v k (by rw [COLS]; exact k.isLt)⟩
      unfold f5w24_prover.claim_payload_loop1; rw [loop]; dsimp only
      unfold f5w24_prover.claim_payload_loop1.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro l hl ex hex_c hex_v
      have hllt : l.val < 30 := by omega
      let l1 : Usize := UScalar.ofNatCore (l.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' l COLS (by rw [COLS]; exact hllt) (by rw [COLS]; decide)
      have hs_ex : ∃ (s : Quintic) (ex_m : Array Quintic 30#usize),
          f5w24_prover.claim_payload_loop1.body base_coeffs h1_coeffs h2_coeffs d_coeffs alpha_pows
            { start := l, «end» := COLS } ex = Result.ok (ControlFlow.cont ({ start := l1, «end» := COLS }, ex_m)) ∧
          ex_m.val = ex.val.set l.val s ∧ CanonF s ∧ absF s = extraClaim coeffF af ⟨l.val, hllt⟩ := by
        by_cases h27 : l.val < 27
        · have hgb := array_index_ok' base_coeffs l (by rw [base_coeffs.property]; exact h27)
          obtain ⟨s, hs_ok, cs, as_v⟩ := hextra_base ⟨l.val, h27⟩
          obtain ⟨ex_m, hup, hex_mv⟩ := array_update_ok' ex l s (by rw [array30_len]; exact hllt)
          refine ⟨s, ex_m, ?_, hex_mv, cs, as_v⟩
          unfold f5w24_prover.claim_payload_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [ite_eq_left (show l < 27#usize from h27), hgb, bind_ok, hs_ok, bind_ok, hup, bind_ok]
        · obtain ⟨s, hs_ok, cs, as_v⟩ := hextra_ext l (by omega) hllt
          obtain ⟨ex_m, hup, hex_mv⟩ := array_update_ok' ex l s (by rw [array30_len]; exact hllt)
          refine ⟨s, ex_m, ?_, hex_mv, cs, as_v⟩
          unfold f5w24_prover.claim_payload_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [ite_eq_right (show ¬ l < 27#usize from h27), hs_ok, bind_ok, hup, bind_ok]
      obtain ⟨s, ex_m, hbody, hex_mv, cs, as_v⟩ := hs_ex
      have hex_m_at : ∀ k : Fin 30, ex_m.val[k.val]'(by rw [array30_len]; exact k.isLt) =
          if k.val = l.val then s else ex.val[k.val]'(by rw [array30_len]; exact k.isLt) := fun k => by
        by_cases hkl : k.val = l.val
        · rw [ite_eq_left hkl]; simp [hex_mv, hkl]
        · rw [ite_eq_right hkl]; simp only [hex_mv]; exact List.getElem_set_ne (Ne.symm hkl) _
      obtain ⟨ex_o, hrest, hexo_c, hexo_v⟩ := ih l1 (by change l.val + 1 + rem = 30; omega) ex_m
        (fun k => by rw [hex_m_at k]; split_ifs <;> [exact cs; exact hex_c k])
        (fun k hk => by
          rw [hex_m_at k]; by_cases hkl : k.val = l.val
          · rw [ite_eq_left hkl, as_v]; congr 1; exact Fin.ext hkl.symm
          · rw [ite_eq_right hkl]; exact hex_v k (by change k.val < l.val + 1 at hk; omega))
      refine ⟨ex_o, ?_, hexo_c, hexo_v⟩
      unfold f5w24_prover.claim_payload_loop1; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨extras, hex_ok, hex_c, hex_v⟩ := hextras_loop 30 0#usize (by decide)
    (Array.repeat 30#usize Quintic.ZERO)
    (fun _ => by rw [array_repeat_get]; exact quintic_zero_canon) (fun _ h => by simp at h)
  -- Loop 2: serialize claims[0..3][0..30)
  have hser_claims_row : ∀ (i : Usize) (hi : i.val < 3) (rem : ℕ) (j : Usize) (_ : j.val + rem = 30)
      (p : alloc.vec.Vec U8) (hp : p.val.length = 600 * i.val + 20 * j.val),
      ∃ p1 : alloc.vec.Vec U8,
        f5w24_prover.claim_payload_loop2_loop0 { start := j, «end» := COLS } claims p i = Result.ok p1 ∧
        p1.val.length = 600 * i.val + 600 ∧
        ProverRefine2.bytes p1.val = ProverRefine2.bytes p.val ++
          (List.ofFn (fun d : Fin rem => quinticBytes ((claims.val[i.val]'(by rw [claims.property]; exact hi)).val[j.val + d.val]'(by rw [array30_len]; omega)))).flatten := by
    intro i hi rem; induction rem with
    | zero =>
      intro j hj p hp
      have hje : j = COLS := UScalar.val_eq_imp _ _ (by rw [COLS]; change j.val = 30; omega)
      subst hje
      refine ⟨p, ?_, by rw [COLS] at hp; change p.val.length = 600 * i.val + 20 * 30 at hp; omega, by simp⟩
      unfold f5w24_prover.claim_payload_loop2_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.claim_payload_loop2_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj p hp
      have hjlt : j.val < 30 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j COLS (by rw [COLS]; exact hjlt) (by rw [COLS]; decide)
      have hgi := array_index_ok' claims i (by rw [claims.property]; exact hi)
      have hgj := array_index_ok' (claims.val[i.val]'(by rw [claims.property]; exact hi)) j (by rw [array30_len]; exact hjlt)
      obtain ⟨ba, hba_ok, hba_b⟩ := f_to_le_bytes ((claims.val[i.val]'(by rw [claims.property]; exact hi)).val[j.val]'(by rw [array30_len]; exact hjlt))
      obtain ⟨p_m, hext, hpm_v⟩ := vec_extend_u8 p (Array.to_slice ba)
        (by rw [Array.val_to_slice, ba.property]; change p.val.length + 20 ≤ 2 ^ 30; omega)
      obtain ⟨p_o, hrest, hpol, hpob⟩ := ih j1 (by change j.val + 1 + rem = 30; omega) p_m
        (by rw [hpm_v, List.length_append, Array.val_to_slice, ba.property]; change p.val.length + 20 = 600 * i.val + 20 * (j.val + 1); omega)
      refine ⟨p_o, ?_, hpol, ?_⟩
      · have hbody : f5w24_prover.claim_payload_loop2_loop0.body claims i { start := j, «end» := COLS } p =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := COLS }, p_m)) := by
          unfold f5w24_prover.claim_payload_loop2_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgi, bind_ok, hgj, bind_ok, hba_ok, bind_ok, bind_lift, hext, bind_ok]
        unfold f5w24_prover.claim_payload_loop2_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hpob, hpm_v, bytes_append, Array.val_to_slice, hba_b, List.ofFn_succ, List.flatten_cons, List.append_assoc]
        apply congrArg (ProverRefine2.bytes p.val ++ ·)
        apply congrArg (quinticBytes _ ++ ·)
        apply congrArg List.flatten; apply congrArg List.ofFn; funext d
        have heq : j1.val + d.val = j.val + d.succ.val := by change j.val + 1 + d.val = j.val + (d.val + 1); omega
        simp only [heq]
  have hser_claims : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 3) (p : alloc.vec.Vec U8) (hp : p.val.length = 600 * i.val),
      ∃ p1 : alloc.vec.Vec U8,
        f5w24_prover.claim_payload_loop2 { start := i, «end» := 3#usize } claims p = Result.ok p1 ∧
        p1.val.length = 1800 ∧
        ProverRefine2.bytes p1.val = ProverRefine2.bytes p.val ++
          (List.ofFn (fun d : Fin rem =>
            (List.ofFn (fun l : Fin 30 => quinticBytes ((claims.val[i.val + d.val]'(by rw [claims.property]; have := d.isLt; change i.val + d.val < 3; omega)).val[l.val]'(by rw [array30_len]; exact l.isLt)))).flatten)).flatten := by
    intro rem; induction rem with
    | zero =>
      intro i hi p hp
      have hie : i = 3#usize := UScalar.val_eq_imp _ _ (by change i.val = 3; omega)
      subst hie
      refine ⟨p, ?_, by omega, by simp⟩
      unfold f5w24_prover.claim_payload_loop2; rw [loop]; dsimp only
      unfold f5w24_prover.claim_payload_loop2.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi p hp
      have hilt : i.val < 3 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' i 3#usize (by change i.val < 3; exact hilt) (by decide)
      obtain ⟨p_m, hpm_ok, hpml, hpmb⟩ := hser_claims_row i hilt 30 0#usize (by decide) p (by simpa using hp)
      obtain ⟨p_o, hrest, hpol, hpob⟩ := ih i1 (by change i.val + 1 + rem = 3; omega) p_m
        (by rw [hpml]; change 600 * i.val + 600 = 600 * (i.val + 1); omega)
      refine ⟨p_o, ?_, hpol, ?_⟩
      · have hbody : f5w24_prover.claim_payload_loop2.body claims { start := i, «end» := 3#usize } p =
            Result.ok (ControlFlow.cont ({ start := i1, «end» := 3#usize }, p_m)) := by
          unfold f5w24_prover.claim_payload_loop2.body
          rw [hnext, prod_bind_ok]; dsimp only; rw [hpm_ok, bind_ok]
        unfold f5w24_prover.claim_payload_loop2; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hpob, hpmb, List.append_assoc]
        apply congrArg (ProverRefine2.bytes p.val ++ ·)
        rw [List.ofFn_succ (n := rem), List.flatten_cons]
        refine congrArg₂ (· ++ ·) ?_ ?_
        · apply congrArg List.flatten; apply congrArg List.ofFn; funext l; simp
        · apply congrArg List.flatten; apply congrArg List.ofFn; funext d
          apply congrArg List.flatten; apply congrArg List.ofFn; funext l
          have heq : i1.val + d.val = i.val + d.succ.val := by change i.val + 1 + d.val = i.val + (d.val + 1); omega
          simp only [heq]
  -- Loop 3: serialize extras[0..30)
  have hser_extras : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 30) (p : alloc.vec.Vec U8) (hp : p.val.length = 1800 + 20 * j.val),
      ∃ p1 : alloc.vec.Vec U8,
        f5w24_prover.claim_payload_loop3 { start := j, «end» := COLS } extras p = Result.ok p1 ∧
        p1.val.length = 2400 ∧
        ProverRefine2.bytes p1.val = ProverRefine2.bytes p.val ++
          (List.ofFn (fun d : Fin rem => encF (extraClaim coeffF af ⟨j.val + d.val, by omega⟩))).flatten := by
    intro rem; induction rem with
    | zero =>
      intro j hj p hp
      have hje : j = COLS := UScalar.val_eq_imp _ _ (by rw [COLS]; change j.val = 30; omega)
      subst hje
      refine ⟨p, ?_, by rw [COLS] at hp; change p.val.length = 1800 + 20 * 30 at hp; omega, by simp⟩
      unfold f5w24_prover.claim_payload_loop3; rw [loop]; dsimp only
      unfold f5w24_prover.claim_payload_loop3.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj p hp
      have hjlt : j.val < 30 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j COLS (by rw [COLS]; exact hjlt) (by rw [COLS]; decide)
      have hgj := array_index_ok' extras j (by rw [array30_len]; exact hjlt)
      obtain ⟨ba, hba_ok, hba_b⟩ := f_to_le_bytes (extras.val[j.val]'(by rw [array30_len]; exact hjlt))
      obtain ⟨p_m, hext, hpm_v⟩ := vec_extend_u8 p (Array.to_slice ba)
        (by rw [Array.val_to_slice, ba.property]; change p.val.length + 20 ≤ 2 ^ 30; omega)
      obtain ⟨p_o, hrest, hpol, hpob⟩ := ih j1 (by change j.val + 1 + rem = 30; omega) p_m
        (by rw [hpm_v, List.length_append, Array.val_to_slice, ba.property]; change p.val.length + 20 = 1800 + 20 * (j.val + 1); omega)
      refine ⟨p_o, ?_, hpol, ?_⟩
      · have hbody : f5w24_prover.claim_payload_loop3.body extras { start := j, «end» := COLS } p =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := COLS }, p_m)) := by
          unfold f5w24_prover.claim_payload_loop3.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgj, bind_ok, hba_ok, bind_ok, bind_lift, hext, bind_ok]
        unfold f5w24_prover.claim_payload_loop3; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hpob, hpm_v, bytes_append, Array.val_to_slice, hba_b, List.ofFn_succ, List.flatten_cons, List.append_assoc]
        rw [quinticBytes_eq_encF _ (hex_c ⟨j.val, hjlt⟩), hex_v ⟨j.val, hjlt⟩]
        apply congrArg (ProverRefine2.bytes p.val ++ ·)
        apply congrArg (encF _ ++ ·)
        apply congrArg List.flatten; apply congrArg List.ofFn; funext d
        have heq : j1.val + d.val = j.val + d.succ.val := by change j.val + 1 + d.val = j.val + (d.val + 1); omega
        simp only [heq]
  let p0 := alloc.vec.Vec.with_capacity U8 (Usize.wrapping_mul (Usize.wrapping_mul 4#usize COLS) F_BYTES)
  obtain ⟨p1, hp1_ok, hp1_len, hp1_b⟩ := hser_claims 3 0#usize (by decide) p0 (by simp [p0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  obtain ⟨p2, hp2_ok, hp2_len, hp2_b⟩ := hser_extras 30 0#usize (by decide) p1 (by simpa using hp1_len)
  refine ⟨p2, ?_, hp2_len, ?_⟩
  · unfold f5w24_prover.claim_payload; dsimp only
    rw [hap_ok, bind_ok, hex_ok, bind_ok, bind_lift, bind_lift]
    dsimp only [p0] at hp1_ok; rw [hp1_ok, bind_ok, hp2_ok]
  · rw [hp2_b, hp1_b]
    have hp0_b : ProverRefine2.bytes p0.val = [] := by
      simp [p0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, ProverRefine2.bytes]
    rw [hp0_b, List.nil_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · apply congrArg List.flatten; apply congrArg List.ofFn; funext p
      apply congrArg List.flatten; apply congrArg List.ofFn; funext l
      simp only [show (0#usize).val + p.val = p.val from Nat.zero_add _]
    · apply congrArg List.flatten; apply congrArg List.ofFn; funext l
      apply congrArg encF; apply congrArg (extraClaim coeffF af)
      exact Fin.ext (Nat.zero_add l.val)

/-- Exact refinement of `commit_helpers.empty_rows` (rows 5..15): absorbs 11 empty records,
appends 55 bytes to `sem_bytes`, and stores the 11 canonical challenges in `wide[0..11)`. -/
def emptyRowsTrace (O : Bytes → Block) (st0 : Block) : (k : ℕ) → Block × Bytes × (Fin k → F)
  | 0 => (st0, [], Fin.elim0)
  | k + 1 =>
    let (st, bs, ch) := emptyRowsTrace O st0 k
    let recB : Bytes := [0] ++ le32 0
    let absorbed := O (octets (value st) ++ [0, (160 + (5 + k)).toUInt8] ++ recB)
    let q : F := RO.reduce sampleBasis (value (O (octets (value absorbed) ++ [1])))
    let st1 := O (octets (value absorbed) ++ [2])
    (st1, bs ++ recB, fun i : Fin (k + 1) => if hi : i.val < k then ch ⟨i.val, hi⟩ else q)

private theorem emptyRowsTrace_zero (O : Bytes → Block) (st0 : Block) :
    emptyRowsTrace O st0 0 = (st0, [], Fin.elim0) := rfl

private theorem emptyRowsTrace_succ (O : Bytes → Block) (st0 : Block) (k : ℕ) :
    emptyRowsTrace O st0 (k + 1) =
      let (st, bs, ch) := emptyRowsTrace O st0 k
      let recB : Bytes := [0] ++ le32 0
      let absorbed := O (octets (value st) ++ [0, (160 + (5 + k)).toUInt8] ++ recB)
      let q : F := RO.reduce sampleBasis (value (O (octets (value absorbed) ++ [1])))
      let st1 := O (octets (value absorbed) ++ [2])
      (st1, bs ++ recB, fun i : Fin (k + 1) => if hi : i.val < k then ch ⟨i.val, hi⟩ else q) := rfl

private theorem emptyRowsTrace_ch_congr (O : Bytes → Block) (st0 : Block) {m n : ℕ} (h : m = n) (i : ℕ) (hi : i < m) :
    (emptyRowsTrace O st0 m).2.2 ⟨i, hi⟩ = (emptyRowsTrace O st0 n).2.2 ⟨i, h ▸ hi⟩ := by
  subst h; rfl

attribute [local irreducible] emptyRowsTrace

theorem empty_rows_exact_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (st0 : Block) (sem_bytes : alloc.vec.Vec U8) (hsem : sem_bytes.val.length ≤ 10000)
    (wide0 : Array Quintic 17#usize)
    (hw11 : ∀ j : Fin 17, 11 ≤ j.val → CanonF (wide0.val[j.val]'(by rw [array17_len]; exact j.isLt))) :
    let (st_out, bs_out, ch_out) := emptyRowsTrace O st0 11
    ∃ (sem1 : alloc.vec.Vec U8) (wide1 : Array Quintic 17#usize),
      f5w24_prover.commit_helpers.empty_rows inst hash st0 sem_bytes wide0 =
        Result.ok (core.result.Result.Ok (), st_out, sem1, wide1) ∧
      sem1.val.length = sem_bytes.val.length + 55 ∧
      ProverRefine2.bytes sem1.val = ProverRefine2.bytes sem_bytes.val ++ bs_out ∧
      (∀ j : Fin 17, CanonF (wide1.val[j.val]'(by rw [array17_len]; exact j.isLt))) ∧
      (∀ j : Fin 17, (hj : j.val < 11) → absF (wide1.val[j.val]'(by rw [array17_len]; exact j.isLt)) = ch_out ⟨j.val, hj⟩) ∧
      ∀ j : Fin 17, 11 ≤ j.val →
        wide1.val[j.val]'(by rw [array17_len]; exact j.isLt) = wide0.val[j.val]'(by rw [array17_len]; exact j.isLt) := by
  dsimp only
  have hloop : ∀ (rem : ℕ) (row : U8) (_ : 5 ≤ row.val) (_ : row.val + rem = 16)
      (st : Block) (bs : alloc.vec.Vec U8) (wide : Array Quintic 17#usize)
      (hst : st = (emptyRowsTrace O st0 (row.val - 5)).1)
      (hbs_len : bs.val.length = sem_bytes.val.length + 5 * (row.val - 5))
      (hbs : ProverRefine2.bytes bs.val = ProverRefine2.bytes sem_bytes.val ++ (emptyRowsTrace O st0 (row.val - 5)).2.1)
      (hw_c : ∀ j : Fin 17, (j.val < row.val - 5 ∨ 11 ≤ j.val) → CanonF (wide.val[j.val]'(by rw [array17_len]; exact j.isLt)))
      (hw_v : ∀ j : Fin 17, (hj : j.val < row.val - 5) →
        absF (wide.val[j.val]'(by rw [array17_len]; exact j.isLt)) = (emptyRowsTrace O st0 (row.val - 5)).2.2 ⟨j.val, hj⟩)
      (hw_hi : ∀ j : Fin 17, 11 ≤ j.val →
        wide.val[j.val]'(by rw [array17_len]; exact j.isLt) = wide0.val[j.val]'(by rw [array17_len]; exact j.isLt)),
      ∃ (sem1 : alloc.vec.Vec U8) (wide1 : Array Quintic 17#usize),
        f5w24_prover.commit_helpers.empty_rows_loop inst hash st bs wide row =
          Result.ok ((emptyRowsTrace O st0 11).1, sem1, wide1, 16#u8) ∧
        sem1.val.length = sem_bytes.val.length + 55 ∧
        ProverRefine2.bytes sem1.val = ProverRefine2.bytes sem_bytes.val ++ (emptyRowsTrace O st0 11).2.1 ∧
        (∀ j : Fin 17, CanonF (wide1.val[j.val]'(by rw [array17_len]; exact j.isLt))) ∧
        (∀ j : Fin 17, (hj : j.val < 11) →
          absF (wide1.val[j.val]'(by rw [array17_len]; exact j.isLt)) = (emptyRowsTrace O st0 11).2.2 ⟨j.val, hj⟩) ∧
        ∀ j : Fin 17, 11 ≤ j.val →
          wide1.val[j.val]'(by rw [array17_len]; exact j.isLt) = wide0.val[j.val]'(by rw [array17_len]; exact j.isLt) := by
    intro rem; induction rem with
    | zero =>
      intro row hlo hhi st bs wide hst hbs_len hbs hw_c hw_v hw_hi
      have hre : row = 16#u8 := UScalar.val_eq_imp _ _ (by change row.val = 16; omega)
      subst hre
      have h11 : (16#u8).val - 5 = 11 := rfl
      rw [h11] at hst hbs_len hbs hw_c hw_v
      refine ⟨bs, wide, ?_, hbs_len, hbs, fun j => hw_c j (by omega), hw_v, hw_hi⟩
      unfold f5w24_prover.commit_helpers.empty_rows_loop; rw [loop]; dsimp only
      unfold f5w24_prover.commit_helpers.empty_rows_loop.body
      rw [ite_eq_right (by decide : ¬ (16#u8 < 16#u8)), bind_ok, hst]
    | succ rem ih =>
      intro row hlo hhi st bs wide hst hbs_len hbs hw_c hw_v hw_hi
      have hlt : row.val < 16 := by omega
      let k := row.val - 5
      have hshape : row_shape_f5 row = Result.ok (some (0#u8, 0#usize)) :=
        row_shape_empty_mid row hlo (by omega)
      let empty_sl := Array.to_slice (Std.Array.empty U8)
      obtain ⟨rec_v, hrec_ok, hrec_b⟩ := encode_record_f5_refines row 0#u8 0#usize empty_sl hshape
        rfl (by decide) (usize_max_ge_big 5 (by decide))
      have hrec_len : rec_v.val.length = 5 := by
        have hbl : (ProverRefine2.bytes rec_v.val).length = rec_v.val.length := by simp [ProverRefine2.bytes]
        rw [← hbl, hrec_b]; simp [le32, ProverRefine2.bytes, empty_sl, Array.val_to_slice, Std.Array.empty]
      have hrec_eq : ProverRefine2.bytes rec_v.val = [0] ++ le32 0 := by
        rw [hrec_b]
        have hb0 : ProverRefine2.byte 0#u8 = 0 := rfl
        simp [hb0, empty_sl, Array.val_to_slice, Std.Array.empty, ProverRefine2.bytes]
      obtain ⟨bs1, hbs1_ext, hbs1_v⟩ := vec_extend_u8 bs (alloc.vec.Vec.deref rec_v) (by
        rw [vec_deref_val', hrec_len]; omega)
      obtain ⟨q, hq_ok, cq, aq⟩ := commit_helpers_absorb_sample_refines inst hash O hO row empty_sl st bs rec_v hrec_ok bs1 hbs1_ext
      let idx_u8 := U8.wrapping_sub row 5#u8
      have hidx8 : idx_u8.val = k := by
        unfold idx_u8; rw [U8.wrapping_sub_val_eq, UScalar.size_def]; change (row.val + (256 - 5)) % 256 = row.val - 5; omega
      let idx_u := UScalar.cast .Usize idx_u8
      have hidxu : idx_u.val = k := by
        unfold idx_u; rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by omega)), hidx8]
      obtain ⟨wide_m, hup_w, hwm_v⟩ := array_update_ok' wide idx_u q (by rw [array17_len, hidxu]; omega)
      let row1 := U8.wrapping_add row 1#u8
      have hrow1_v : row1.val = row.val + 1 := by
        unfold row1; rw [U8.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (by change row.val + 1 < 256; omega)
      have hrow1_k : row1.val - 5 = k + 1 := by omega
      let absorbed := O (octets (value st) ++ [0, (160 + row.val).toUInt8] ++ ProverRefine2.bytes rec_v.val)
      let st1 := O (octets (value absorbed) ++ [2])
      have hstep : emptyRowsTrace O st0 (k + 1) =
          (st1, (emptyRowsTrace O st0 k).2.1 ++ ([0] ++ le32 0),
           fun i : Fin (k + 1) => if hi : i.val < k then (emptyRowsTrace O st0 k).2.2 ⟨i.val, hi⟩ else absF q) := by
        rw [emptyRowsTrace_succ]; dsimp only
        rw [← hst, ← hrec_eq, show 5 + k = row.val by omega, aq]
      have hwm_at : ∀ j : Fin 17, wide_m.val[j.val]'(by rw [array17_len]; exact j.isLt) =
          if j.val = k then q else wide.val[j.val]'(by rw [array17_len]; exact j.isLt) := fun j => by
        by_cases hjk : j.val = k
        · rw [ite_eq_left hjk]; simp [hwm_v, hidxu, hjk]
        · rw [ite_eq_right hjk]; simp only [hwm_v, hidxu]; exact List.getElem_set_ne (Ne.symm hjk) _
      obtain ⟨sem1, wide1, hrest, hs1_l, hs1_b, hw1_c, hw1_v, hw1_hi⟩ :=
        ih row1 (by omega) (by omega) st1 bs1 wide_m (by rw [hrow1_k, hstep])
          (by rw [hbs1_v, List.length_append, vec_deref_val', hrec_len, hbs_len]; omega)
          (by rw [hbs1_v, bytes_append, vec_deref_val', hrec_eq, hbs, hrow1_k, hstep, List.append_assoc])
          (fun j hj => by
            rw [hwm_at j]
            by_cases hjk : j.val = k
            · rw [ite_eq_left hjk]; exact cq
            · rw [ite_eq_right hjk]; exact hw_c j (by omega))
          (fun j hj => by
            rw [hwm_at j, emptyRowsTrace_ch_congr O st0 hrow1_k j.val hj, hstep]; dsimp only
            by_cases hjk : j.val = k
            · rw [ite_eq_left hjk, dite_eq_right (by omega)]
            · rw [ite_eq_right hjk, dite_eq_left (by omega)]; exact hw_v j (by omega))
          (fun j hj => by rw [hwm_at j, ite_eq_right (by omega)]; exact hw_hi j hj)
      refine ⟨sem1, wide1, ?_, hs1_l, hs1_b, hw1_c, hw1_v, hw1_hi⟩
      have hbody : f5w24_prover.commit_helpers.empty_rows_loop.body inst hash st bs wide row =
          Result.ok (ControlFlow.cont (st1, bs1, wide_m, row1)) := by
        unfold f5w24_prover.commit_helpers.empty_rows_loop.body
        rw [ite_eq_left (show row < 16#u8 from hlt), bind_lift]
        dsimp only [empty_sl] at hq_ok
        rw [hq_ok, prod_bind_ok]
        change (do
          let i ← lift (row.wrapping_sub 5#u8)
          let i1 ← lift (UScalar.cast .Usize i)
          let a ← Array.update wide i1 q
          let row1' ← lift (row.wrapping_add 1#u8)
          Result.ok (ControlFlow.cont (st1, bs1, a, row1'))) = _
        rw [rbind_lift, rbind_lift]; dsimp only [idx_u, idx_u8] at hup_w
        rw [hup_w, rbind_ok, rbind_lift]
      unfold f5w24_prover.commit_helpers.empty_rows_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨sem1, wide1, hloop_ok, hlen1, hb1, hw1_c, hw1_v, hw1_hi⟩ :=
    hloop 11 5#u8 (by decide) (by decide) st0 sem_bytes wide0
      (by rw [show (5#u8).val - 5 = 0 by decide, emptyRowsTrace_zero]) (by simp)
      (by rw [show (5#u8).val - 5 = 0 by decide, emptyRowsTrace_zero]; simp)
      (fun j hj => hw11 j (by rcases hj with h1 | h2; simp at h1; exact h2))
      (fun j hj => by simp at hj) (fun _ _ => rfl)
  refine ⟨sem1, wide1, ?_, hlen1, hb1, hw1_c, hw1_v, hw1_hi⟩
  unfold f5w24_prover.commit_helpers.empty_rows
  rw [hloop_ok, prod_bind_ok]; simp


#print axioms prove_sumcheck_f5_refines
#print axioms claim_payload_refines
#print axioms empty_rows_exact_refines

end
end V2.ProverRefine4
