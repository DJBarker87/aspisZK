import R2LS57Bridge
import R2LMaterialCursorBytes
import ClientQM31InverseRefine

/-!
# Sampler Value Equivalence (`R2LS57Sampler`)

Proves exact value-level equality between the emitted `ProverAspis` transcript samplers and
the privacy model's pure samplers (`PVSim.Semantic.sample`, `PVSim.Causal.circleSample4`):
1. `qm31_sample_eq_model`: for every `s : State`, `sampler.qm31_sample (sourceState s) = ok q`
   with `PVQM31.CanonQM31 q` and `qm31EqQ4 q (Semantic.sample s)` (zero extra hypotheses).
2. `circle_sample_eq_model`: for every `s : State` and `row : CircleRow`,
   `sampler.circle_sample (sourceState s) row = ok p` with
   `scpEqCircle4 p (circleSample4 (match row with | .First => false | .Second => true) s)`
   (under the single monomorphic stdlib row `StdResultUnwrapOrElseCircle`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R15.ExactTowerBase
open PVSim PVSim.Prelude PVSim.Causal PVSim.Semantic
open PTOP.R2L PTOP.R2L.X8

/-- Monomorphic Rust stdlib row for `core::result::Result::unwrap_or_else` at the
`sampler::circle_sample` call site (`/rustc/library/core/src/result.rs:1613-1615`). -/
def StdResultUnwrapOrElseCircle : Prop :=
  ∀ (r : core.result.Result aspis_core.circle.SecureCirclePoint aspis_core.circle.CirclePointError)
    (row : aspis_core.r0_transcript.CircleRow),
    core.result.Result.unwrap_or_else
      sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint
      r row =
      match r with
      | .Ok v => ok v
      | .Err e =>
        sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once
          row e

/-! ## 1. `sampler.qm31_sample` = `PVSim.Semantic.sample` -/

/-- Base-`2^32` value of the low `k` limbs of `rank : Array U32 8#usize`. -/
def val8From (rank : Array U32 8#usize) : Nat → Nat
  | 0 => 0
  | k + 1 => val8From rank k + (rank.val[k]!).val * (2 ^ 32) ^ k

private theorem val8From_congr (a b : Array U32 8#usize) :
    ∀ k, (∀ j, j < k → a.val[j]! = b.val[j]!) → val8From a k = val8From b k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    simp only [val8From]
    rw [ih (fun j hj => h j (by omega)), h m (by omega)]

private theorem array_update_get_eq {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (idx : Usize) (v : α) (hidx : idx.val < n.val) :
    ∃ a', Array.update a idx v = ok a' ∧
      a'.val[idx.val]! = v ∧
      ∀ j, j < n.val → j ≠ idx.val → a'.val[j]! = a.val[j]! := by
  have hlen : idx.val < a.val.length := by rw [a.property]; exact hidx
  obtain ⟨a', ha', hval⟩ := I2.spec_to_ok29 (Array.update_spec a idx v hlen)
  refine ⟨a', ha', ?_, ?_⟩
  · have hlen' : idx.val < a'.val.length := by rw [a'.property]; exact hidx
    rw [getElem!_pos a'.val idx.val hlen']
    simp [hval, Array.set]
  · intro j hj hne
    have hjlen : j < a.val.length := by rw [a.property]; exact hj
    have hjlen' : j < a'.val.length := by rw [a'.property]; exact hj
    rw [getElem!_pos a'.val j hjlen', getElem!_pos a.val j hjlen]
    simp [hval, Array.set, List.getElem_set_ne (Ne.symm hne)]

private theorem array_index_get_eq {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (idx : Usize) (hidx : idx.val < n.val) :
    Array.index_usize a idx = ok a.val[idx.val]! := by
  have hlen : idx.val < a.val.length := by rw [a.property]; exact hidx
  simp [Array.index_usize, List.getElem?_eq_getElem hlen, List.getElem!_eq_getElem?_getD]

private theorem nat_lor_mul_two_pow :
    ∀ (k a b : Nat), b < 2 ^ k → (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  intro k
  induction k with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp
  | succ m ih =>
    intro a b hb
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      have h1 : (a * 2 ^ (m + 1)).testBit 0 = false := by
        rw [Nat.testBit_zero, show a * 2 ^ (m + 1) = (a * 2 ^ m) * 2 by ring]
        simp
      have h2 : (a * 2 ^ (m + 1) + b).testBit 0 = b.testBit 0 := by
        rw [Nat.testBit_zero, Nat.testBit_zero, show a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) by ring]
        simp
      rw [h1, Bool.false_or, h2]
    | succ j =>
      have hdiv1 : (a * 2 ^ (m + 1)) / 2 = a * 2 ^ m := by
        rw [show a * 2 ^ (m + 1) = (a * 2 ^ m) * 2 by ring, Nat.mul_div_cancel _ (by omega)]
      have hdiv2 : (a * 2 ^ (m + 1) + b) / 2 = a * 2 ^ m + b / 2 := by
        rw [show a * 2 ^ (m + 1) + b = b + (a * 2 ^ m) * 2 by ring,
            Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv1, hdiv2]
      have hbm : b / 2 < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
        omega
      rw [← ih a (b / 2) hbm, Nat.testBit_or]

private theorem u64_shl32_or_u32_val (rem : U64) (x : U32) (hrem : rem.val < 2147483647) :
    ((U64.wrapping_shl rem 32#u32) ||| (core.convert.num.FromU64U32.from x)).val =
      rem.val * 2 ^ 32 + x.val := by
  have hshl : (U64.wrapping_shl rem 32#u32).val = rem.val * 2 ^ 32 := by
    simp only [U64.wrapping_shl, UScalar.val, UScalarTy.numBits]
    have hrem_bv : rem.bv.toNat = rem.val := rfl
    have hlt : rem.val * 2 ^ 32 < 2 ^ 64 := by omega
    change (rem.bv <<< 32).toNat = rem.val * 2 ^ 32
    rw [BitVec.toNat_shiftLeft, hrem_bv, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hlt
  have hfrom : (core.convert.num.FromU64U32.from x).val = x.val := by
    simp only [core.convert.num.FromU64U32.from_val_eq]
  have hx : x.val < 2 ^ 32 := x.hBounds
  change ((U64.wrapping_shl rem 32#u32).bv ||| (core.convert.num.FromU64U32.from x).bv).toNat = _
  rw [BitVec.toNat_or]
  change (U64.wrapping_shl rem 32#u32).val ||| (core.convert.num.FromU64U32.from x).val = _
  rw [hshl, hfrom]
  exact nat_lor_mul_two_pow 32 rem.val x.val hx

private theorem u64_P_val :
    (core.convert.num.FromU64U32.from aspis_core.field.P).val = 2147483647 := by
  rw [core.convert.num.FromU64U32.from_val_eq]
  unfold aspis_core.field.P
  rfl

private theorem usize_lt_size (n : Nat) (hn : n < 2 ^ 32) : n < 2 ^ UScalarTy.Usize.numBits := by
  have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem qm31_div_pass_loop_spec :
    ∀ (k : Nat) (rank : Array U32 8#usize) (rem : U64) (j : Usize),
      j.val = k → k ≤ 8 → rem.val < 2147483647 →
      ∃ q r, sampler.qm31_div_pass_loop rank rem j = ok (q, r) ∧
        r.val < 2147483647 ∧
        (∀ m, k ≤ m → m < 8 → q.val[m]! = rank.val[m]!) ∧
        val8From rank k + rem.val * (2 ^ 32) ^ k = 2147483647 * val8From q k + r.val := by
  intro k
  induction k with
  | zero =>
    intro rank rem j hj _ hrem
    have hng : ¬ j > 0#usize := by intro h; change j.val > 0 at h; omega
    refine ⟨rank, rem, ?_, hrem, fun _ _ _ => rfl, by simp [val8From]⟩
    unfold sampler.qm31_div_pass_loop
    apply Pin3Fold.loop_done_step
    unfold sampler.qm31_div_pass_loop.body
    simp only [hng, ↓reduceIte]
  | succ m ih =>
    intro rank rem j hj hle hrem
    have hgt : j > 0#usize := by change j.val > 0; omega
    have hj1 : (Usize.wrapping_sub j 1#usize).val = m := by
      rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
      have h1 : (1#usize).val = 1 := rfl
      have hlt : m + 1 < 2 ^ UScalarTy.Usize.numBits := usize_lt_size (m + 1) (by omega)
      rw [hj, h1]
      have hsub : m + 1 + (2 ^ UScalarTy.Usize.numBits - 1) = 2 ^ UScalarTy.Usize.numBits + m := by
        omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hidx := array_index_get_eq rank (Usize.wrapping_sub j 1#usize) (by change _ < 8; omega)
    set dividend := (U64.wrapping_shl rem 32#u32) |||
      (core.convert.num.FromU64U32.from (rank.val[(Usize.wrapping_sub j 1#usize).val]!))
    have hdiv_val : dividend.val = rem.val * 2 ^ 32 + (rank.val[m]!).val := by
      rw [u64_shl32_or_u32_val rem _ hrem, hj1]
    have hPnz : (core.convert.num.FromU64U32.from aspis_core.field.P).val ≠ 0 := by
      rw [u64_P_val]; omega
    obtain ⟨quot64, hquot64, hquot64_val⟩ := UScalar.div_spec dividend hPnz
    obtain ⟨rem1, hrem1, hrem1_val⟩ := I2.spec_to_ok29 (UScalar.rem_spec dividend hPnz)
    rw [u64_P_val] at hquot64_val hrem1_val
    have hq_lt : quot64.val < 2 ^ 32 := by
      have hrk : (rank.val[m]!).val < 2 ^ 32 := (rank.val[m]!).hBounds
      rw [hquot64_val, hdiv_val]
      omega
    have hcast_val : (UScalar.cast .U32 quot64).val = quot64.val := by
      rw [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
      have hbv : quot64.bv.toNat = quot64.val := rfl
      simp only [UScalarTy.numBits, hbv]
      exact Nat.mod_eq_of_lt hq_lt
    obtain ⟨a, ha, ha_at, ha_ne⟩ :=
      array_update_get_eq rank (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 quot64)
        (by change _ < 8; omega)
    have hrem1_lt : rem1.val < 2147483647 := by rw [hrem1_val]; exact Nat.mod_lt _ (by omega)
    obtain ⟨q, r, htail, hr_lt, hq_hi, hq_eq⟩ := ih a rem1 (Usize.wrapping_sub j 1#usize) hj1 (by omega) hrem1_lt
    refine ⟨q, r, ?_, hr_lt, ?_, ?_⟩
    · unfold sampler.qm31_div_pass_loop
      apply Pin3Fold.loop_cont_step _ _ (a, rem1, Usize.wrapping_sub j 1#usize) _ ?_ htail
      unfold sampler.qm31_div_pass_loop.body
      simp only [hgt, ↓reduceIte, lift, bind_tc_eq, bind_ok, hidx]
      change (do
        let i4 ← dividend / core.convert.num.FromU64U32.from aspis_core.field.P
        let i5 := UScalar.cast .U32 i4
        let a1 ← Array.update rank (Usize.wrapping_sub j 1#usize) i5
        let remainder1 ← dividend % core.convert.num.FromU64U32.from aspis_core.field.P
        ok (ControlFlow.cont (a1, remainder1, Usize.wrapping_sub j 1#usize))) = _
      simp only [hquot64, bind_tc_ok, bind_ok, ha, hrem1]
    · intro l hl hlt8
      rw [hq_hi l (by omega) hlt8, ha_ne l (by change l < 8; omega) (by rw [hj1]; omega)]
    · have hval8_a : val8From a m = val8From rank m :=
        val8From_congr a rank m (fun l hl => ha_ne l (by change l < 8; omega) (by rw [hj1]; omega))
      have hqm : (q.val[m]!).val = quot64.val := by
        rw [hq_hi m (by omega) (by omega), ← hj1, ha_at, hcast_val]
      have hed : dividend.val = 2147483647 * quot64.val + rem1.val := by
        rw [hquot64_val, hrem1_val]
        exact (Nat.div_add_mod dividend.val 2147483647).symm
      simp only [val8From]
      rw [hval8_a] at hq_eq
      rw [hqm]
      have hstep : val8From rank m + (rank.val[m]!).val * (2 ^ 32) ^ m +
          rem.val * (2 ^ 32) ^ (m + 1) =
          val8From rank m + dividend.val * (2 ^ 32) ^ m := by
        rw [hdiv_val, pow_succ]
        ring
      rw [hstep, hed]
      calc val8From rank m + (2147483647 * quot64.val + rem1.val) * (2 ^ 32) ^ m
          = (val8From rank m + rem1.val * (2 ^ 32) ^ m) +
              2147483647 * (quot64.val * (2 ^ 32) ^ m) := by ring
        _ = (2147483647 * val8From q m + r.val) +
              2147483647 * (quot64.val * (2 ^ 32) ^ m) := by rw [hq_eq]
        _ = 2147483647 * (val8From q m + quot64.val * (2 ^ 32) ^ m) + r.val := by ring

private theorem qm31_div_pass_spec (rank : Array U32 8#usize) :
    ∃ q d, sampler.qm31_div_pass rank = ok (q, d) ∧
      d.val < 2147483647 ∧
      val8From q 8 = val8From rank 8 / 2147483647 ∧
      d.val = val8From rank 8 % 2147483647 := by
  obtain ⟨q, r, hloop, hr_lt, _, heq⟩ := qm31_div_pass_loop_spec 8 rank 0#u64 8#usize rfl (by omega) (by decide)
  have hcast : (UScalar.cast .U32 r).val = r.val := by
    rw [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
    have hbv : r.bv.toNat = r.val := rfl
    simp only [UScalarTy.numBits, hbv]
    exact Nat.mod_eq_of_lt (by omega)
  have heq' : val8From rank 8 = 2147483647 * val8From q 8 + r.val := by
    simpa using heq
  refine ⟨q, UScalar.cast .U32 r, ?_, by rw [hcast]; exact hr_lt, ?_, ?_⟩
  · unfold sampler.qm31_div_pass
    simp only [hloop, lift, bind_tc_eq, bind_ok]
    rfl
  · rw [heq', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
  · rw [hcast, heq', Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]

private theorem qm31_digits_loop0_spec (s : State) :
    ∀ (n : Nat) (rank : Array U32 8#usize) (i : Usize),
      8 - i.val = n → (hi : i.val ≤ 8) →
      (∀ j (hj : j < i.val), (rank.val[j]!).val =
        (s ⟨4 * j, by have := hi; omega⟩).val + 256 * (s ⟨4 * j + 1, by have := hi; omega⟩).val +
        65536 * (s ⟨4 * j + 2, by have := hi; omega⟩).val + 16777216 * (s ⟨4 * j + 3, by have := hi; omega⟩).val) →
      ∃ out, sampler.qm31_digits_loop0 (sourceState s) rank i = ok out ∧
        ∀ j (hj : j < 8), (out.val[j]!).val =
          (s ⟨4 * j, by omega⟩).val + 256 * (s ⟨4 * j + 1, by omega⟩).val +
          65536 * (s ⟨4 * j + 2, by omega⟩).val + 16777216 * (s ⟨4 * j + 3, by omega⟩).val := by
  intro n
  induction n with
  | zero =>
    intro rank i hn hi hprev
    have hge : ¬ i < 8#usize := by intro h; change i.val < 8 at h; omega
    refine ⟨rank, ?_, fun j hj => hprev j (by omega)⟩
    unfold sampler.qm31_digits_loop0
    apply Pin3Fold.loop_done_step
    unfold sampler.qm31_digits_loop0.body
    simp only [hge, ↓reduceIte]
  | succ m ih =>
    intro rank i hn hi hprev
    have hlt : i < 8#usize := by change i.val < 8; omega
    have hi8 : i.val < 8 := by omega
    have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      have h4 : (4#usize).val = 4 := rfl
      rw [h4]
      exact Nat.mod_eq_of_lt (usize_lt_size _ (by omega))
    have hadd_k : ∀ k : Usize, k.val < 4 →
        (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) k).val = 4 * i.val + k.val := by
      intro k hk
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i]
      exact Nat.mod_eq_of_lt (usize_lt_size _ (by omega))
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h3v : (3#usize).val = 3 := rfl
    have hb0 := array_index_get_eq (sourceState s) (Usize.wrapping_mul 4#usize i) (by change _ < 32; omega)
    have hb1 := array_index_get_eq (sourceState s) (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize)
      (by change _ < 32; rw [hadd_k 1#usize (by decide), h1v]; omega)
    have hb2 := array_index_get_eq (sourceState s) (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize)
      (by change _ < 32; rw [hadd_k 2#usize (by decide), h2v]; omega)
    have hb3 := array_index_get_eq (sourceState s) (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize)
      (by change _ < 32; rw [hadd_k 3#usize (by decide), h3v]; omega)
    set w := core.num.U32.from_le_bytes (Array.make 4#usize [
      (sourceState s).val[(Usize.wrapping_mul 4#usize i).val]!,
      (sourceState s).val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val]!,
      (sourceState s).val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val]!,
      (sourceState s).val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val]!])
    have hw_val : w.val =
        (s ⟨4 * i.val, by omega⟩).val + 256 * (s ⟨4 * i.val + 1, by omega⟩).val +
        65536 * (s ⟨4 * i.val + 2, by omega⟩).val + 16777216 * (s ⟨4 * i.val + 3, by omega⟩).val := by
      dsimp only [w]
      rw [PTOP.R2L.Material.four_bytes_value, h4i,
        hadd_k 1#usize (by decide), hadd_k 2#usize (by decide), hadd_k 3#usize (by decide), h1v, h2v, h3v]
      have hc0 := PTOP.R2L.Material.source_cached_byte s i.val 0 hi8 (by omega)
      have hc1 := PTOP.R2L.Material.source_cached_byte s i.val 1 hi8 (by omega)
      have hc2 := PTOP.R2L.Material.source_cached_byte s i.val 2 hi8 (by omega)
      have hc3 := PTOP.R2L.Material.source_cached_byte s i.val 3 hi8 (by omega)
      simp only [Nat.add_zero] at hc0
      rw [hc0, hc1, hc2, hc3]
      simp [byteAt, Nat.mod_eq_of_lt (by omega : 4 * i.val < 32),
        Nat.mod_eq_of_lt (by omega : 4 * i.val + 1 < 32),
        Nat.mod_eq_of_lt (by omega : 4 * i.val + 2 < 32),
        Nat.mod_eq_of_lt (by omega : 4 * i.val + 3 < 32)]
    obtain ⟨a, ha, ha_at, ha_ne⟩ := array_update_get_eq rank i w (by change _ < 8; omega)
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, h1v]
      exact Nat.mod_eq_of_lt (usize_lt_size _ (by omega))
    obtain ⟨out, hout, hspec⟩ := ih a (Usize.wrapping_add i 1#usize) (by rw [hi1]; omega) (by rw [hi1]; omega) (by
      intro j hj
      have hj' : j < i.val + 1 := by rw [hi1] at hj; exact hj
      by_cases hji : j = i.val
      · subst hji; rw [ha_at]; exact hw_val
      · rw [ha_ne j (by change j < 8; omega) hji]; exact hprev j (by omega))
    refine ⟨out, ?_, hspec⟩
    unfold sampler.qm31_digits_loop0
    apply Pin3Fold.loop_cont_step _ _ (a, Usize.wrapping_add i 1#usize) _ ?_ hout
    unfold sampler.qm31_digits_loop0.body
    dsimp only [w] at ha
    simp only [hlt, ↓reduceIte, lift, bind_tc_ok, bind_ok, hb0, hb1, hb2, hb3, ha]

private theorem val8From_eq_rank (s : State) (rank : Array U32 8#usize)
    (h : ∀ j (hj : j < 8), (rank.val[j]!).val =
      (s ⟨4 * j, by omega⟩).val + 256 * (s ⟨4 * j + 1, by omega⟩).val +
      65536 * (s ⟨4 * j + 2, by omega⟩).val + 16777216 * (s ⟨4 * j + 3, by omega⟩).val) :
    val8From rank 8 = Semantic.rank s := by
  simp only [val8From, Semantic.rank,
    show List.range 32 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] by decide,
    List.foldr_cons, List.foldr_nil]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  ring

private theorem qm31_digits_loop1_spec (N : Nat) :
    ∀ (n : Nat) (rank : Array U32 8#usize) (digits : Array U32 4#usize) (i : Usize),
      4 - i.val = n → i.val ≤ 4 →
      val8From rank 8 = N / 2147483647 ^ i.val →
      (∀ k, k < i.val → (digits.val[k]!).val = (N / 2147483647 ^ k) % 2147483647) →
      ∃ out, sampler.qm31_digits_loop1 rank digits i = ok out ∧
        ∀ k, k < 4 → (out.val[k]!).val = (N / 2147483647 ^ k) % 2147483647 := by
  intro n
  induction n with
  | zero =>
    intro rank digits i hn hi _ hprev
    have hge : ¬ i < 4#usize := by intro h; change i.val < 4 at h; omega
    refine ⟨digits, ?_, fun k hk => hprev k (by omega)⟩
    unfold sampler.qm31_digits_loop1
    apply Pin3Fold.loop_done_step
    unfold sampler.qm31_digits_loop1.body
    simp only [hge, ↓reduceIte]
  | succ m ih =>
    intro rank digits i hn hi hval hprev
    have hlt : i < 4#usize := by change i.val < 4; omega
    obtain ⟨q, d, hpass, _, hq_val, hd_val⟩ := qm31_div_pass_spec rank
    obtain ⟨a, ha, ha_at, ha_ne⟩ := array_update_get_eq digits i d (by change _ < 4; omega)
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      have h1 : (1#usize).val = 1 := rfl
      rw [h1]
      exact Nat.mod_eq_of_lt (usize_lt_size _ (by omega))
    have hq_next : val8From q 8 = N / 2147483647 ^ (Usize.wrapping_add i 1#usize).val := by
      rw [hq_val, hval, hi1, Nat.div_div_eq_div_mul, pow_succ]
    obtain ⟨out, hout, hspec⟩ := ih q a (Usize.wrapping_add i 1#usize) (by rw [hi1]; omega) (by rw [hi1]; omega) hq_next (by
      intro k hk
      have hk' : k < i.val + 1 := by rw [hi1] at hk; exact hk
      by_cases hki : k = i.val
      · subst hki; rw [ha_at, hd_val, hval]
      · rw [ha_ne k (by change k < 4; omega) hki]; exact hprev k (by omega))
    refine ⟨out, ?_, hspec⟩
    unfold sampler.qm31_digits_loop1
    apply Pin3Fold.loop_cont_step _ _ (q, a, Usize.wrapping_add i 1#usize) _ ?_ hout
    unfold sampler.qm31_digits_loop1.body
    simp [hlt, hpass, ha, lift, bind_tc_ok, bind_ok]

/-- Exact value equivalence of `sampler.qm31_sample` and `PVSim.Semantic.sample` for every
32-byte `State` (zero hypotheses!). -/
theorem qm31_sample_eq_model (s : State) :
    ∃ q, sampler.qm31_sample (sourceState s) = ok q ∧
      PVQM31.CanonQM31 q ∧ qm31EqQ4 q (Semantic.sample s) := by
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨rank1, h0, hrank1⟩ := qm31_digits_loop0_spec s 8 (Array.repeat 8#usize 0#u32) 0#usize
    (by rw [h0v]) (by rw [h0v]; omega) (fun j hj => by rw [h0v] at hj; omega)
  have hval0 : val8From rank1 8 = Semantic.rank s / 2147483647 ^ (0#usize).val := by
    simpa [h0v] using val8From_eq_rank s rank1 hrank1
  obtain ⟨digits, h1, hdigs⟩ := qm31_digits_loop1_spec (Semantic.rank s) 4 rank1
    (Array.repeat 4#usize 0#u32) 0#usize (by rw [h0v]) (by rw [h0v]; omega) hval0
    (fun k hk => by rw [h0v] at hk; omega)
  have hdig : sampler.qm31_digits (sourceState s) = ok digits := by
    unfold sampler.qm31_digits
    simp only [h0, h1, bind_tc_eq, bind_ok]
  let q : aspis_core.field.QM31 :=
    { c0 := { a := digits.val[0]!, b := digits.val[1]! },
      c1 := { a := digits.val[2]!, b := digits.val[3]! } }
  have hq : sampler.qm31_sample (sourceState s) = ok q := by
    unfold sampler.qm31_sample
    simp only [hdig, array_index_get_eq digits 0#usize (by decide),
      array_index_get_eq digits 1#usize (by decide),
      array_index_get_eq digits 2#usize (by decide),
      array_index_get_eq digits 3#usize (by decide),
      aspis_core.field.CM31.new, bind_tc_eq, bind_ok]
    rfl
  have heq : qm31EqQ4 q (Semantic.sample s) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hdigs 0 (by omega)
    · exact hdigs 1 (by omega)
    · exact hdigs 2 (by omega)
    · exact hdigs 3 (by omega)
  have hcanon : PVQM31.CanonQM31 q := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change q.c0.a.val < 2147483647; rw [heq.1]; exact (Semantic.sample s 0).isLt
    · change q.c0.b.val < 2147483647; rw [heq.2.1]; exact (Semantic.sample s 1).isLt
    · change q.c1.a.val < 2147483647; rw [heq.2.2.1]; exact (Semantic.sample s 2).isLt
    · change q.c1.b.val < 2147483647; rw [heq.2.2.2]; exact (Semantic.sample s 3).isLt
  exact ⟨q, hq, hcanon, heq⟩

/-- Deterministic corollary: if `sampler.qm31_sample (sourceState s) = ok q`, then
`qm31EqQ4 q (Semantic.sample s)`. -/
theorem qm31_sample_val_eq_model {s : State} {q : aspis_core.field.QM31}
    (h : sampler.qm31_sample (sourceState s) = ok q) :
    qm31EqQ4 q (Semantic.sample s) := by
  obtain ⟨q', hq', _, heq⟩ := qm31_sample_eq_model s
  have := Result.ok_injective (hq'.symm.trans h)
  subst this
  exact heq

/-! ## 2. Exact `Q4` ↔ `QM31Exact` Algebra & `sampler.circle_sample` = `circleSample4` -/

/-- Lift model `Q4 = Fin 4 → F4` to exact algebraic `QM31Exact`. -/
def q4ToExact (q : Q4) : QM31Exact :=
  ⟨⟨((q 0).val : M31Exact), ((q 1).val : M31Exact)⟩,
   ⟨((q 2).val : M31Exact), ((q 3).val : M31Exact)⟩⟩

theorem qm31EqQ4_iff_absQM31 {x : aspis_core.field.QM31} {q : Q4} (hx : PVQM31.CanonQM31 x) :
    qm31EqQ4 x q ↔ PVQM31.absQM31 x = q4ToExact q := by
  constructor
  · intro ⟨h0, h1, h2, h3⟩
    ext <;> simp [PVQM31.absQM31, PVQM31.absCM31, PVQM31.absM31, q4ToExact, h0, h1, h2, h3]
  · intro h
    have h0 := congrArg (fun z : QM31Exact => z.re.re.val) h
    have h1 := congrArg (fun z : QM31Exact => z.re.im.val) h
    have h2 := congrArg (fun z : QM31Exact => z.im.re.val) h
    have h3 := congrArg (fun z : QM31Exact => z.im.im.val) h
    simp only [PVQM31.absQM31, PVQM31.absCM31, PVQM31.absM31, q4ToExact, ZMod.val_natCast,
      Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hx.1.2,
      Nat.mod_eq_of_lt hx.2.1, Nat.mod_eq_of_lt hx.2.2,
      Nat.mod_eq_of_lt (q 0).isLt, Nat.mod_eq_of_lt (q 1).isLt,
      Nat.mod_eq_of_lt (q 2).isLt, Nat.mod_eq_of_lt (q 3).isLt] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩

private theorem q4ToExact_inj {a b : Q4} (h : q4ToExact a = q4ToExact b) : a = b := by
  funext i
  have h0 := congrArg (fun z : QM31Exact => z.re.re.val) h
  have h1 := congrArg (fun z : QM31Exact => z.re.im.val) h
  have h2 := congrArg (fun z : QM31Exact => z.im.re.val) h
  have h3 := congrArg (fun z : QM31Exact => z.im.im.val) h
  simp only [q4ToExact, ZMod.val_natCast,
    Nat.mod_eq_of_lt (a 0).isLt, Nat.mod_eq_of_lt (a 1).isLt,
    Nat.mod_eq_of_lt (a 2).isLt, Nat.mod_eq_of_lt (a 3).isLt,
    Nat.mod_eq_of_lt (b 0).isLt, Nat.mod_eq_of_lt (b 1).isLt,
    Nat.mod_eq_of_lt (b 2).isLt, Nat.mod_eq_of_lt (b 3).isLt] at h0 h1 h2 h3
  fin_cases i
  · exact Fin.ext h0
  · exact Fin.ext h1
  · exact Fin.ext h2
  · exact Fin.ext h3

private theorem q4ToExact_zero : q4ToExact Semantic.zero = 0 := by
  ext <;> simp [q4ToExact, Semantic.zero]

private theorem q4ToExact_one : q4ToExact qone4 = 1 := by
  ext <;> simp [q4ToExact, qone4]

private theorem f4_cast (n : Nat) : ((f4 n).val : M31Exact) = (n : M31Exact) := by
  simp [f4, ZMod.natCast_mod]

private theorem fn4_cast (a : F4) : ((fn4 a).val : M31Exact) = -(a.val : M31Exact) := by
  rw [fn4, f4_cast]
  have hlt : a.val ≤ 2147483647 := le_of_lt a.isLt
  rw [Nat.cast_sub hlt]
  have h0 : ((2147483647 : Nat) : M31Exact) = 0 := by decide
  rw [h0, zero_sub]

private theorem q4ToExact_add (a b : Q4) : q4ToExact (qa4 a b) = q4ToExact a + q4ToExact b := by
  ext <;> simp [q4ToExact, qa4, Semantic.add, ZMod.natCast_mod, Nat.cast_add]

private theorem q4ToExact_neg (a : Q4) : q4ToExact (qn4 a) = -q4ToExact a := by
  ext <;> simp [q4ToExact, qn4, fn4_cast]

private theorem q4ToExact_sub (a b : Q4) : q4ToExact (qs4 a b) = q4ToExact a - q4ToExact b := by
  rw [qs4, q4ToExact_add, q4ToExact_neg, sub_eq_add_neg]

private theorem q4ToExact_mul (a b : Q4) : q4ToExact (qm4 a b) = q4ToExact a * q4ToExact b := by
  ext <;>
    simp [q4ToExact, qm4, ca4, cm4, fa4, fm4, fs4, fn4_cast, f4_cast,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Nat.cast_add, Nat.cast_mul] <;>
    ring

private theorem q4ToExact_pow (a : Q4) : ∀ n, q4ToExact (qpow4 a n) = (q4ToExact a) ^ n
  | 0 => by simp [qpow4, q4ToExact_one]
  | n + 1 => by rw [qpow4, q4ToExact_mul, q4ToExact_pow a n, pow_succ]

private theorem qm31Exact_pow_inv (x : QM31Exact) (hx : x ≠ 0) :
    x ^ (2147483647 ^ 4 - 2) = x⁻¹ := by
  let e : _root_.Equiv QM31Exact (M31Exact × M31Exact × M31Exact × M31Exact) :=
    { toFun := fun z => (z.re.re, z.re.im, z.im.re, z.im.im)
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, ⟨p.2.2.1, p.2.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  letI : Fintype QM31Exact := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card QM31Exact = 2147483647 ^ 4 := by
    rw [Fintype.card_congr e]
    simp only [Fintype.card_prod, ZMod.card]
    ring
  have hpow1 : x ^ (2147483647 ^ 4 - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  have hsplit : 2147483647 ^ 4 - 1 = (2147483647 ^ 4 - 2) + 1 := by decide
  rw [hsplit, pow_succ] at hpow1
  exact mul_right_cancel₀ hx (by rw [hpow1, inv_mul_cancel₀ hx])

private theorem qm31_one_canon : PVQM31.CanonQM31 aspis_core.field.QM31.ONE := by
  unfold aspis_core.field.QM31.ONE PVQM31.CanonQM31 PVQM31.CanonCM31 PVQM31.CanonM31
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem qm31_zero_canon : PVQM31.CanonQM31 aspis_core.field.QM31.ZERO := by
  unfold aspis_core.field.QM31.ZERO PVQM31.CanonQM31 PVQM31.CanonCM31 PVQM31.CanonM31
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem absQM31_one : PVQM31.absQM31 aspis_core.field.QM31.ONE = 1 := by
  unfold aspis_core.field.QM31.ONE
  ext <;> simp [PVQM31.absQM31, PVQM31.absCM31, PVQM31.absM31]

private theorem absQM31_zero : PVQM31.absQM31 aspis_core.field.QM31.ZERO = 0 := by
  unfold aspis_core.field.QM31.ZERO
  ext <;> simp [PVQM31.absQM31, PVQM31.absCM31, PVQM31.absM31]

private theorem secure_ood_circle_point_refines
    (t : aspis_core.field.QM31) (tM : Q4)
    (ht : PVQM31.CanonQM31 t) (heq : qm31EqQ4 t tM) :
    match circleTry4 tM with
    | none => ∃ e, aspis_core.circle.secure_ood_circle_point_from_parameter t = ok (.Err e)
    | some pM =>
      ∃ p, aspis_core.circle.secure_ood_circle_point_from_parameter t = ok (.Ok p) ∧
        scpEqCircle4 p pM := by
  have ht_abs : PVQM31.absQM31 t = q4ToExact tM := (qm31EqQ4_iff_absQM31 ht).mp heq
  obtain ⟨sq, hsq, csq, esq⟩ := PVQM31.qm31_square_refines t ht
  obtain ⟨den, hden, cden, eden⟩ := PVQM31.qm31_add_refines aspis_core.field.QM31.ONE sq qm31_one_canon csq
  have eden_m : PVQM31.absQM31 den = q4ToExact (qa4 qone4 (qm4 tM tM)) := by
    rw [eden, absQM31_one, esq, ht_abs, pow_two, q4ToExact_add, q4ToExact_one, q4ToExact_mul]
  unfold circleTry4
  by_cases hsing : qa4 qone4 (qm4 tM tM) = Semantic.zero
  · simp only [hsing, decide_true, ↓reduceIte]
    have hden0 : PVQM31.absQM31 den = 0 := by rw [eden_m, hsing, q4ToExact_zero]
    have hinv := PVQM31.qm31_try_inv_abs_zero_none den cden hden0
    refine ⟨aspis_core.circle.CirclePointError.SingularParameter, ?_⟩
    unfold aspis_core.circle.secure_ood_circle_point_from_parameter
      aspis_core.circle.secure_circle_point_from_parameter
    simp only [hsq, hden, hinv, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
  · simp only [hsing, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hden_nz : PVQM31.absQM31 den ≠ 0 := by
      intro h0
      rw [eden_m, ← q4ToExact_zero] at h0
      exact hsing (q4ToExact_inj h0)
    obtain ⟨inv, hinv, cinv, einv⟩ := PVQM31.qm31_try_inv_refines den cden hden_nz
    obtain ⟨numx, hnumx, cnumx, enumx⟩ :=
      PVQM31.qm31_sub_refines aspis_core.field.QM31.ONE sq qm31_one_canon csq
    obtain ⟨x, hx, cx, ex⟩ := PVQM31.qm31_mul_refines numx inv cnumx cinv
    obtain ⟨numy, hnumy, cnumy, enumy⟩ := PVQM31.qm31_add_refines t t ht ht
    obtain ⟨y, hy, cy, ey⟩ := PVQM31.qm31_mul_refines numy inv cnumy cinv
    have hscp : aspis_core.circle.secure_circle_point_from_parameter t = ok (.Ok { x := x, y := y }) := by
      unfold aspis_core.circle.secure_circle_point_from_parameter
      simp only [hsq, hden, hinv, hnumx, hx, hnumy, hy, bind_ok]
    have hc1_eq : aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq t.c1 aspis_core.field.CM31.ZERO =
        ok (decide (tM 2 = 0 ∧ tM 3 = 0)) := by
      unfold aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
      unfold aspis_core.field.CM31.ZERO aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
      simp only [bind_ok]
      have h2 : (t.c1.a = 0#u32) ↔ tM 2 = 0 := by
        constructor
        · intro h; apply Fin.ext; rw [← heq.2.2.1, h]; rfl
        · intro h; exact UScalar.eq_of_val_eq (by rw [heq.2.2.1, h]; rfl)
      have h3 : (t.c1.b = 0#u32) ↔ tM 3 = 0 := by
        constructor
        · intro h; apply Fin.ext; rw [← heq.2.2.2, h]; rfl
        · intro h; exact UScalar.eq_of_val_eq (by rw [heq.2.2.2, h]; rfl)
      by_cases h20 : tM 2 = 0
      · have ht2 : t.c1.a = 0#u32 := h2.mpr h20
        by_cases h30 : tM 3 = 0
        · have ht3 : t.c1.b = 0#u32 := h3.mpr h30
          simp [ht2, ht3, h20, h30, bind_tc_ok]
        · have ht3 : t.c1.b ≠ 0#u32 := fun h => h30 (h3.mp h)
          simp [ht2, ht3, h20, h30, bind_tc_ok]
      · have ht2 : t.c1.a ≠ 0#u32 := fun h => h20 (h2.mp h)
        simp [ht2, h20, bind_tc_ok]
    by_cases hsub : tM 2 = 0 ∧ tM 3 = 0
    · simp only [hsub, decide_true, ↓reduceIte]
      refine ⟨aspis_core.circle.CirclePointError.ParameterInCm31Subfield, ?_⟩
      unfold aspis_core.circle.secure_ood_circle_point_from_parameter
      simp only [hscp, hc1_eq, decide_eq_true hsub, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [hsub, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨{ x := x, y := y }, ?_, ?_, ?_⟩
      · unfold aspis_core.circle.secure_ood_circle_point_from_parameter
        simp only [hscp, hc1_eq, decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
      · rw [qm31EqQ4_iff_absQM31 cx]
        have einv_m : PVQM31.absQM31 inv = q4ToExact (qpow4 (qa4 qone4 (qm4 tM tM)) (2147483647 ^ 4 - 2)) := by
          rw [einv, eden_m, q4ToExact_pow, qm31Exact_pow_inv _ (by rw [← eden_m]; exact hden_nz)]
        simp only [circleMap4, ex, enumx, absQM31_one, esq, ht_abs, pow_two, einv_m,
          q4ToExact_mul, q4ToExact_sub, q4ToExact_one]
      · rw [qm31EqQ4_iff_absQM31 cy]
        have einv_m : PVQM31.absQM31 inv = q4ToExact (qpow4 (qa4 qone4 (qm4 tM tM)) (2147483647 ^ 4 - 2)) := by
          rw [einv, eden_m, q4ToExact_pow, qm31Exact_pow_inv _ (by rw [← eden_m]; exact hden_nz)]
        simp only [circleMap4, ey, enumy, ht_abs, einv_m, q4ToExact_mul, q4ToExact_add]

private theorem fallback_param_match (second : Bool) :
    let idx : Usize := if second then 1#usize else 0#usize
    ∃ param, Array.index_usize aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS idx = ok param ∧
      PVQM31.CanonQM31 param ∧ qm31EqQ4 param (fallbackParameter4 second) := by
  dsimp only
  cases second with
  | false =>
    refine ⟨{ c0 := aspis_core.field.CM31.ZERO, c1 := aspis_core.field.CM31.ONE }, ?_, ?_, ?_⟩
    · have h := array_index_get_eq aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS 0#usize (by decide)
      unfold aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS at h ⊢
      simpa using h
    · unfold aspis_core.field.CM31.ZERO aspis_core.field.CM31.ONE
        PVQM31.CanonQM31 PVQM31.CanonCM31 PVQM31.CanonM31
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    · unfold qm31EqQ4 fallbackParameter4 aspis_core.field.CM31.ZERO aspis_core.field.CM31.ONE
      exact ⟨by decide, by decide, by decide, by decide⟩
  | true =>
    refine ⟨{ c0 := aspis_core.field.CM31.ONE, c1 := aspis_core.field.CM31.ONE }, ?_, ?_, ?_⟩
    · have h := array_index_get_eq aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS 1#usize (by decide)
      unfold aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS at h ⊢
      simpa using h
    · unfold aspis_core.field.CM31.ONE
        PVQM31.CanonQM31 PVQM31.CanonCM31 PVQM31.CanonM31
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    · unfold qm31EqQ4 fallbackParameter4 aspis_core.field.CM31.ONE
      exact ⟨by decide, by decide, by decide, by decide⟩

private theorem usize_mod_two_small (second : Bool) :
    (if second then 1#usize else 0#usize) % 2#usize = ok (if second then 1#usize else 0#usize) := by
  have h2nz : (2#usize).val ≠ 0 := by decide
  obtain ⟨r, hr, hr_val⟩ := I2.spec_to_ok29 (UScalar.rem_spec (if second then 1#usize else 0#usize) h2nz)
  have heq : r = if second then 1#usize else 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [hr_val]
    cases second <;> decide
  rw [heq] at hr
  exact hr

private theorem circle_fallback_point_refines (second : Bool) :
    ∃ p, aspis_core.transcript.circle_fallback_point (if second then 1#usize else 0#usize) = ok p ∧
      scpEqCircle4 p ((circleTry4 (fallbackParameter4 second)).getD (qone4, Semantic.zero)) := by
  obtain ⟨param, hidx, cparam, eparam⟩ := fallback_param_match second
  have hmod := usize_mod_two_small second
  have href := secure_ood_circle_point_refines param (fallbackParameter4 second) cparam eparam
  cases htry : circleTry4 (fallbackParameter4 second) with
  | none =>
    rw [htry] at href
    obtain ⟨e, he⟩ := href
    refine ⟨{ x := aspis_core.field.QM31.ONE, y := aspis_core.field.QM31.ZERO }, ?_, ?_, ?_⟩
    · unfold aspis_core.transcript.circle_fallback_point
      simp only [hmod, hidx, he, bind_ok]
    · simp only [Option.getD_none]
      rw [qm31EqQ4_iff_absQM31 qm31_one_canon, absQM31_one, q4ToExact_one]
    · simp only [Option.getD_none]
      rw [qm31EqQ4_iff_absQM31 qm31_zero_canon, absQM31_zero, q4ToExact_zero]
  | some pM =>
    rw [htry] at href
    obtain ⟨p, hp, hscp⟩ := href
    refine ⟨p, ?_, hscp⟩
    unfold aspis_core.transcript.circle_fallback_point
    simp only [hmod, hidx, hp, bind_ok]

/-- Exact value equivalence of `sampler.circle_sample` and `PVSim.Causal.circleSample4`
for every 32-byte `State` and `CircleRow` (under the monomorphic stdlib row
`StdResultUnwrapOrElseCircle`). -/
theorem circle_sample_eq_model (hunwrap : StdResultUnwrapOrElseCircle) (s : State)
    (row : aspis_core.r0_transcript.CircleRow) :
    ∃ p, sampler.circle_sample (sourceState s) row = ok p ∧
      scpEqCircle4 p (circleSample4 (match row with | .First => false | .Second => true) s) := by
  unfold StdResultUnwrapOrElseCircle at hunwrap
  obtain ⟨t, ht, ct, et⟩ := qm31_sample_eq_model s
  have href := secure_ood_circle_point_refines t (Semantic.sample s) ct et
  unfold circleSample4
  cases htry : circleTry4 (Semantic.sample s) with
  | some pM =>
    rw [htry] at href
    obtain ⟨p, hp, hscp⟩ := href
    refine ⟨p, ?_, hscp⟩
    unfold sampler.circle_sample
    simp only [ht, hp, bind_ok]
    exact hunwrap (.Ok p) row
  | none =>
    rw [htry] at href
    obtain ⟨e, he⟩ := href
    cases row with
    | First =>
      obtain ⟨p, hp, hscp⟩ := circle_fallback_point_refines false
      refine ⟨p, ?_, hscp⟩
      unfold sampler.circle_sample
      simp only [ht, he, bind_ok, hunwrap (.Err e) .First,
        sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once]
      exact hp
    | Second =>
      obtain ⟨p, hp, hscp⟩ := circle_fallback_point_refines true
      refine ⟨p, ?_, hscp⟩
      unfold sampler.circle_sample
      simp only [ht, he, bind_ok, hunwrap (.Err e) .Second,
        sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once]
      exact hp

/-- Deterministic corollary for `CircleRow.First` (`z0`). -/
theorem circle_sample_first_val_eq_model (hunwrap : StdResultUnwrapOrElseCircle)
    {s : State} {p : aspis_core.circle.SecureCirclePoint}
    (h : sampler.circle_sample (sourceState s) .First = ok p) :
    scpEqCircle4 p (circleSample4 false s) := by
  obtain ⟨p', hp', hscp⟩ := circle_sample_eq_model hunwrap s .First
  have := Result.ok_injective (hp'.symm.trans h)
  subst this
  exact hscp

/-- Deterministic corollary for `CircleRow.Second` (`z1`). -/
theorem circle_sample_second_val_eq_model (hunwrap : StdResultUnwrapOrElseCircle)
    {s : State} {p : aspis_core.circle.SecureCirclePoint}
    (h : sampler.circle_sample (sourceState s) .Second = ok p) :
    scpEqCircle4 p (circleSample4 true s) := by
  obtain ⟨p', hp', hscp⟩ := circle_sample_eq_model hunwrap s .Second
  have := Result.ok_injective (hp'.symm.trans h)
  subst this
  exact hscp

#print axioms qm31_sample_eq_model
#print axioms qm31_sample_val_eq_model
#print axioms circle_sample_eq_model
#print axioms circle_sample_first_val_eq_model
#print axioms circle_sample_second_val_eq_model

end PTOP.R2L.S57
end
