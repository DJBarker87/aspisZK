import ArithDraws
import AttemptRefine5
import Prover4Base
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Concrete V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open aspis_core.field.quintic f5w24_prover aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
attribute [local irreducible] colRowDraw

local notation "e₀" => Cost2.v2EquivF_comp

private theorem len1024 {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

private theorem swap_zero : Payment.swapDigits (0 : Fin 1024) = 0 := by decide
private theorem swap_1023 : Payment.swapDigits (1023 : Fin 1024) = 1023 := by decide

private theorem inactive_iff_mask (j : Fin 1024) :
    Concrete.inactive j.val = !isActiveMask24 (Payment.swapDigits j).val := by
  exact (show ∀ j : Fin 1024,
    Concrete.inactive j.val = !isActiveMask24 (Payment.swapDigits j).val by decide +kernel) j

private theorem mask_inactive_0 : isActiveMask24 0 = false := by
  unfold isActiveMask24 ACTIVE_ROW_MASKS_24; decide

private theorem mask_inactive_1023 : isActiveMask24 1023 = false := by
  unfold isActiveMask24 ACTIVE_ROW_MASKS_24; decide

/-- `derive_balanced_d_loop` stops on its very first iteration (`j = 0`),
selecting row `0` (`correctionRow 2 = 0`), matching `Balance.correctionRow`. -/
theorem derive_balanced_d_loop_eq_zero (hrc : RangeContainsUsizeSpec) :
    f5w24_prover.derive_balanced_d_loop { start := 0#usize, «end» := 1024#usize }
      ACTIVE_ROW_MASKS_24 = Result.ok (some 0#usize) := by
  have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := 0#usize, «end» := 1024#usize } =
      Result.ok (some 0#usize, { start := 1#usize, «end» := 1024#usize }) := by
    unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
      core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
    dsimp only
    have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt 0#usize 1024#usize = Result.ok true := by
      simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
    rw [hlt, bind_ok]; simp only [↓reduceIte]
    have hcl : liftFun1 core.clone.impls.CloneUsize.clone 0#usize = Result.ok 0#usize := by
      simp [liftFun1, core.clone.impls.CloneUsize.clone]
    rw [hcl, bind_ok]
    have hfc : core.iter.range.UScalarStep.forward_checked 0#usize 1#usize = Result.ok (some 1#usize) := by
      unfold core.iter.range.UScalarStep.forward_checked
      have hle1 : 1 ≤ UScalar.max .Usize := by
        have hd : UScalar.max UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 := by
          simp [UScalar.max, UScalarTy.numBits]
        rw [hd]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
      simp [hle1]
    rw [hfc, bind_ok]
  have hsel0 : f5w24_rank.selected 0#usize = Result.ok false := by
    unfold f5w24_rank.selected
    rw [hrc, bind_ok]
    have h2 : ¬ ((0#usize) ≥ 960#usize) := by change ¬ (960 ≤ 0); omega
    simp [h2]
  have hrow0 : transport.Variant.row transport.Variant.S2 0#usize = Result.ok 0#usize := by
    have hr := variant_row_s2_refines 0
    simpa [swap_zero] using hr
  have hidx0 : Array.index_usize ACTIVE_ROW_MASKS_24 0#usize = Result.ok 6144#u16 := by
    unfold ACTIVE_ROW_MASKS_24; rfl
  unfold f5w24_prover.derive_balanced_d_loop; rw [loop]
  unfold f5w24_prover.derive_balanced_d_loop.body
  rw [hnext, prod_bind_ok]; dsimp only
  rw [hsel0, bind_ok]
  simp only [Bool.false_eq_true, ite_false, hrow0, bind_ok]
  have hshr0 : Usize.wrapping_shr 0#usize 4#u32 = 0#usize := by
    apply UScalar.val_eq_imp
    change ((0#usize).bv >>> (4 % UScalarTy.Usize.numBits)).toNat = 0
    rw [BitVec.toNat_ushiftRight]; simp
  have hand0 : (0#usize &&& 15#usize) = 0#usize := by
    apply UScalar.val_eq_imp; change ((0#usize).bv &&& (15#usize).bv).toNat = 0; simp
  have hcast0 : UScalar.cast .U32 0#usize = 0#u32 := by
    apply UScalar.val_eq_imp
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]
    rfl
  simp only [bind_lift, hshr0, hidx0, bind_ok, hand0, hcast0]
  have hbit0 : ((6144#u16) &&& (U16.wrapping_shl 1#u16 0#u32)) = 0#u16 := by decide
  rw [hbit0]
  simp [bind_ok]

/-- Coordinate-exact refinement of `derive_balanced_d`: row `0` is shifted by
`-inactive_sum`, and every row `r ≠ 0` preserves its sampled value verbatim. -/
theorem derive_balanced_d_exact {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (nonce : Block) (ctx_bytes : Slice U8)
    (hall : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey maskDDomain nonce ctx_bytes)) j).isSome) :
    let col_seed := O (fColSeedKey maskDDomain nonce ctx_bytes)
    let rawF : Fin 1024 → F := fun r => (colRowDraw O col_seed r).get (hall r)
    let inactSum : F := ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24 r.val), rawF r
    ∃ d : Array Quintic 1024#usize,
      f5w24_prover.derive_balanced_d inst hash nonce ctx_bytes ACTIVE_ROW_MASKS_24 =
        Result.ok (.Ok d) ∧
      (∀ r : Fin 1024, CanonF (d.val[r.val]'(by rw [len1024]; exact r.isLt))) ∧
      (∀ r : Fin 1024,
        absF (d.val[r.val]'(by rw [len1024]; exact r.isLt)) =
          if r.val = 0 then rawF r - inactSum else rawF r) := by
  intro col_seed rawF inactSum
  obtain ⟨rc, hrc_eq, hc_ok, _⟩ :=
    derive_f5_column_semantic_iff_failedSeed inst hash O hO hlt maskDDomain nonce ctx_bytes
  obtain ⟨val, hval_eq, hval_spec⟩ := hc_ok hall
  subst hval_eq
  have hvc : ∀ r : ℕ, (hr : r < 1024) → CanonF (val.val[r]'(by rw [len1024]; exact hr)) := by
    intro r hr
    obtain ⟨q, hq_get, hc, _⟩ := hval_spec ⟨r, hr⟩
    rw [List.getElem?_eq_getElem (by rw [len1024]; exact hr), Option.some.injEq] at hq_get
    rwa [hq_get]
  have hvv : ∀ r : Fin 1024, absF (val.val[r.val]'(by rw [len1024]; exact r.isLt)) = rawF r := by
    intro r
    obtain ⟨q, hq_get, _, hv⟩ := hval_spec r
    rw [List.getElem?_eq_getElem (by rw [len1024]; exact r.isLt), Option.some.injEq] at hq_get
    subst hq_get
    have hopt := Option.some_get (hall r)
    exact Option.some.inj (hv.trans hopt.symm)
  obtain ⟨sumq, hsum_eq, hsum_c, hsum_v⟩ := inactive_sum_f_refines val hvc
  have hsum_eqF : absF sumq = inactSum := by
    rw [hsum_v]
    dsimp only [inactSum]
    rw [Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro r _
    simp only [r.isLt, ↓reduceDIte, hvv r]
  have hidx0 : Array.index_usize val 0#usize = Result.ok (val.val[0]'(by rw [len1024]; decide)) := by
    simp [Array.index_usize, List.getElem?_eq_getElem (by rw [len1024]; decide : (0#usize).val < val.val.length)]
  obtain ⟨q1, hq1_eq, hq1_c, hq1_v⟩ := f_sub _ sumq (hvc 0 (by decide)) hsum_c
  let d : Array Quintic 1024#usize := Aeneas.Std.Array.set val 0#usize q1
  have hupd : Array.update val 0#usize q1 = Result.ok d := by
    simp [Array.update, d, Aeneas.Std.Array.set, List.getElem?_eq_getElem (by rw [len1024]; decide : (0#usize).val < val.val.length)]
  refine ⟨d, ?_, ?_, ?_⟩
  · unfold f5w24_prover.derive_balanced_d
    simp only [bind_lift]
    rw [show (Array.make 24#usize
      [85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8, 50#u8, 58#u8, 70#u8, 53#u8,
        87#u8, 50#u8, 52#u8, 58#u8, 77#u8, 65#u8, 83#u8, 75#u8, 45#u8, 68#u8]).to_slice = maskDDomain from rfl]
    rw [hrc_eq, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [derive_balanced_d_loop_eq_zero hrc, bind_ok]
    simp only [core.option.Option.expect, Result.ofOption, bind_ok, hsum_eq, hidx0, hq1_eq, hupd]
  · intro r
    by_cases hr0 : r.val = 0
    · have hget : d.val[r.val]'(by rw [len1024]; exact r.isLt) = q1 := by
        simp [d, Aeneas.Std.Array.set, hr0, List.getElem_set_self]
      rw [hget]; exact hq1_c
    · have hget : d.val[r.val]'(by rw [len1024]; exact r.isLt) = val.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        simp [d, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hr0)]
      rw [hget]; exact hvc r.val r.isLt
  · intro r
    by_cases hr0 : r.val = 0
    · have hget : d.val[r.val]'(by rw [len1024]; exact r.isLt) = q1 := by
        simp [d, Aeneas.Std.Array.set, hr0, List.getElem_set_self]
      rw [hget, ite_eq_left hr0, hq1_v, hsum_eqF]
      have hr_eq : r = 0 := Fin.ext hr0
      subst hr_eq
      exact congrArg (· - inactSum) (hvv 0)
    · have hget : d.val[r.val]'(by rw [len1024]; exact r.isLt) = val.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        simp [d, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hr0)]
      rw [hget, ite_eq_right hr0, hvv r]

/-- Helper loop invariant for `derive_balanced_h_padding_loop` preserving exact
inactive-row entries verbatim and zeroing every active row. -/
private theorem derive_balanced_h_padding_loop_exact
    (s : Usize) (hs : s.val ≤ 1024)
    (val pad : Array Quintic 1024#usize)
    (hval_c : ∀ r : Fin 1024, CanonF (val.val[r.val]'(by rw [len1024]; exact r.isLt)))
    (hagree : ∀ r : Fin 1024,
      pad.val[r.val]'(by rw [len1024]; exact r.isLt) =
        if r.val < s.val ∧ isActiveMask24 r.val = true then Quintic.ZERO
        else val.val[r.val]'(by rw [len1024]; exact r.isLt))
    (last_inact : Usize) (hlast_lt : last_inact.val < 1024) :
    ∃ (pad' : Array Quintic 1024#usize) (last' : Usize),
      f5w24_prover.derive_balanced_h_padding_loop { start := s, «end» := 1024#usize }
        ACTIVE_ROW_MASKS_24 pad last_inact = Result.ok (pad', last') ∧
      (∀ r : Fin 1024,
        pad'.val[r.val]'(by rw [len1024]; exact r.isLt) =
          if isActiveMask24 r.val = true then Quintic.ZERO
          else val.val[r.val]'(by rw [len1024]; exact r.isLt)) ∧
      (s.val ≤ 1023 → last'.val = 1023) := by
  generalize hrem : 1024 - s.val = rem
  induction rem generalizing s pad last_inact with
  | zero =>
    have hs1024 : s.val = 1024 := by omega
    refine ⟨pad, last_inact, ?_, ?_, fun h => by omega⟩
    · unfold f5w24_prover.derive_balanced_h_padding_loop; rw [loop]
      unfold f5w24_prover.derive_balanced_h_padding_loop.body
      have hge : ¬ s.val < (1024#usize).val := by change ¬ s.val < 1024; omega
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
          { start := s, «end» := 1024#usize } = Result.ok (none, { start := s, «end» := 1024#usize }) := by
        unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
          core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
        dsimp only
        have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s 1024#usize = Result.ok false := by
          simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; omega
        rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only
      rw [hnext, prod_bind_ok]; dsimp only; rw [bind_ok]
    · intro r
      have := hagree r
      simp only [hs1024, r.isLt, true_and] at this
      exact this
  | succ rem ih =>
    have hlt : s.val < 1024 := by omega
    let s1 : Usize := UScalar.ofNatCore (s.val + 1) (by
      have : 2048 < 2 ^ UScalarTy.Usize.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega)
    have hs1_val : s1.val = s.val + 1 := rfl
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := s, «end» := 1024#usize } =
        Result.ok (some s, { start := s1, «end» := 1024#usize }) := by
      unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
        core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
      dsimp only
      have hlt' : liftFun2 core.cmp.impls.PartialOrdUsize.lt s 1024#usize = Result.ok true := by
        simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact hlt
      have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
        simp [liftFun1, core.clone.impls.CloneUsize.clone]
      rw [hlt', bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
      have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
        unfold core.iter.range.UScalarStep.forward_checked
        have hle : s.val + 1 ≤ UScalar.max .Usize := by
          have hd : UScalar.max UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 := by
            simp [UScalar.max, UScalarTy.numBits]
          rw [hd]; rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega
        simp [hle, s1]
      rw [hfc, bind_ok]
    have hbit : ∃ m : U16, Array.index_usize ACTIVE_ROW_MASKS_24 (Usize.wrapping_shr s 4#u32) = Result.ok m ∧
        ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) != 0#u16) =
          isActiveMask24 s.val := by
      have hshr : (Usize.wrapping_shr s 4#u32).val = s.val / 16 := by
        have hnb : 4 < UScalarTy.Usize.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
        change (s.bv >>> (4 % UScalarTy.Usize.numBits)).toNat = s.val / 16
        rw [Nat.mod_eq_of_lt hnb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hdiv : s.val / 16 < 64 := by omega
      have hlen64 : ACTIVE_ROW_MASKS_24.val.length = 64 := ACTIVE_ROW_MASKS_24.property
      let m := ACTIVE_ROW_MASKS_24.val[s.val / 16]'(by omega)
      refine ⟨m, by simp [Array.index_usize, hshr, List.getElem?_eq_getElem (by omega : s.val / 16 < ACTIVE_ROW_MASKS_24.val.length), m], ?_⟩
      have hand : (s &&& 15#usize).val = s.val % 16 := by
        rw [UScalar.val_and, show (15#usize).val = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have hcast : (UScalar.cast .U32 (s &&& 15#usize)).val = s.val % 16 := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
          change (s &&& 15#usize).val < 2 ^ 32
          rw [hand]; have := Nat.mod_lt s.val (by decide : 0 < 16); omega)]
        exact hand
      have hshl : (U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))).val = 2 ^ (s.val % 16) := by
        have hm16 : s.val % 16 < 16 := Nat.mod_lt _ (by decide)
        change ((1#u16).bv <<< ((UScalar.cast .U32 (s &&& 15#usize)).val % 16)).toNat = 2 ^ (s.val % 16)
        rw [hcast, Nat.mod_eq_of_lt hm16, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        change (1 * 2 ^ (s.val % 16)) % 2 ^ 16 = 2 ^ (s.val % 16)
        rw [one_mul]
        exact Nat.mod_eq_of_lt (by
          have : 2 ^ (s.val % 16) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      have htest : ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))).val ≠ 0) ↔
          (((m.val >>> (s.val % 16)) % 2) = 1) := by
        rw [UScalar.val_and, hshl, Nat.and_two_pow]
        have htb : m.val.testBit (s.val % 16) = (((m.val >>> (s.val % 16)) % 2) == 1) := by
          rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
          cases h2 : (m.val >>> (s.val % 16)) % 2 with
          | zero => rfl
          | succ k =>
            have : (m.val >>> (s.val % 16)) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hk : k = 0 := by omega
            subst hk; rfl
        rw [htb]
        cases hmod : (m.val >>> (s.val % 16)) % 2 with
        | zero => simp
        | succ k =>
          have : (m.val >>> (s.val % 16)) % 2 < 2 := Nat.mod_lt _ (by decide)
          have hk : k = 0 := by omega
          subst hk; simp [Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos (s.val % 16))]
      unfold isActiveMask24
      rw [dite_eq_left hdiv]
      dsimp only
      have hne_iff : ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) ≠ 0#u16) ↔
          ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))).val ≠ 0) := by
        constructor
        · intro h hv; exact h (UScalar.val_eq_imp _ _ hv)
        · intro h hv; exact h (congrArg UScalar.val hv)
      apply Bool.eq_iff_iff.mpr
      rw [bne_iff_ne, hne_iff, htest, beq_iff_eq]
    obtain ⟨m, hm_ok, hm_bit⟩ := hbit
    cases hact : isActiveMask24 s.val with
    | true =>
      rw [hact] at hm_bit
      let pad1 : Array Quintic 1024#usize := Aeneas.Std.Array.set pad s Quintic.ZERO
      have hupd : Array.update pad s Quintic.ZERO = Result.ok pad1 := by
        simp [Array.update, pad1, Aeneas.Std.Array.set, List.getElem?_eq_getElem (by rw [len1024]; exact hlt : s.val < pad.val.length)]
      have hagree1 : ∀ r : Fin 1024,
          pad1.val[r.val]'(by rw [len1024]; exact r.isLt) =
            if r.val < s1.val ∧ isActiveMask24 r.val = true then Quintic.ZERO
            else val.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        intro r
        by_cases hrs : r.val = s.val
        · have hget : pad1.val[r.val]'(by rw [len1024]; exact r.isLt) = Quintic.ZERO := by
            simp [pad1, Aeneas.Std.Array.set, hrs, List.getElem_set_self]
          rw [hget, if_pos ⟨by omega, hrs ▸ hact⟩]
        · have hget : pad1.val[r.val]'(by rw [len1024]; exact r.isLt) = pad.val[r.val]'(by rw [len1024]; exact r.isLt) := by
            simp [pad1, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hrs)]
          rw [hget, hagree r]
          have hiff : (r.val < s.val) ↔ (r.val < s1.val) := by omega
          simp [hiff]
      obtain ⟨pad', last', hloop, hspec', hlast'⟩ := ih s1 (by omega) pad1 hagree1 last_inact hlast_lt (by omega)
      refine ⟨pad', last', ?_, hspec', ?_⟩
      · unfold f5w24_prover.derive_balanced_h_padding_loop; rw [loop]
        unfold f5w24_prover.derive_balanced_h_padding_loop.body
        dsimp only
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift, hm_bit,
          ite_eq_left rfl, hupd, bind_ok, bind_ok]
        exact hloop
      · intro hsle
        have hne1023 : s.val ≠ 1023 := by intro heq; rw [heq, mask_inactive_1023] at hact; cases hact
        exact hlast' (by omega)
    | false =>
      rw [hact] at hm_bit
      have hagree1 : ∀ r : Fin 1024,
          pad.val[r.val]'(by rw [len1024]; exact r.isLt) =
            if r.val < s1.val ∧ isActiveMask24 r.val = true then Quintic.ZERO
            else val.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        intro r
        rw [hagree r]
        by_cases hrs : r.val = s.val
        · simp [hrs, hact]
        · have hiff : (r.val < s.val) ↔ (r.val < s1.val) := by omega
          simp [hiff]
      obtain ⟨pad', last', hloop, hspec', hlast'⟩ := ih s1 (by omega) pad hagree1 s hlt (by omega)
      refine ⟨pad', last', ?_, hspec', ?_⟩
      · unfold f5w24_prover.derive_balanced_h_padding_loop; rw [loop]
        unfold f5w24_prover.derive_balanced_h_padding_loop.body
        dsimp only
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift, hm_bit,
          ite_eq_right (by decide : ¬ false = true), bind_ok]
        exact hloop
      · intro hsle
        by_cases hs1023 : s.val = 1023
        · have hs1_1024 : s1.val = 1024 := by omega
          have hrem0 : rem = 0 := by omega
          subst hrem0
          have hdone : f5w24_prover.derive_balanced_h_padding_loop { start := s1, «end» := 1024#usize }
              ACTIVE_ROW_MASKS_24 pad s = Result.ok (pad, s) := by
            unfold f5w24_prover.derive_balanced_h_padding_loop; rw [loop]
            unfold f5w24_prover.derive_balanced_h_padding_loop.body
            have hge : ¬ s1.val < (1024#usize).val := by change ¬ s1.val < 1024; omega
            have hnext1 : core.iter.range.IteratorRange.next core.iter.range.StepUsize
                { start := s1, «end» := 1024#usize } = Result.ok (none, { start := s1, «end» := 1024#usize }) := by
              unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
                core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
              dsimp only
              have hlt1 : liftFun2 core.cmp.impls.PartialOrdUsize.lt s1 1024#usize = Result.ok false := by
                simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; omega
              rw [hlt1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only
            rw [hnext1, prod_bind_ok]; dsimp only; rw [bind_ok]
          have hpair := Result.ok_injective (hdone.symm.trans hloop)
          have := (Prod.mk.inj hpair).2
          rw [← this, hs1023]
        · exact hlast' (by omega)

/-- Coordinate-exact refinement of `derive_balanced_h_padding`: active rows are
zeroed, inactive rows `r ≠ 1023` preserve their sampled value verbatim, and row
`1023` (`correctionRow 0 = correctionRow 1 = 1023`) is shifted by `-inactive_sum`. -/
theorem derive_balanced_h_padding_exact {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hlt : ArrayLtU64Spec)
    (domain_sep : Slice U8) (nonce : Block) (ctx_bytes : Slice U8)
    (hall : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey domain_sep nonce ctx_bytes)) j).isSome) :
    let col_seed := O (fColSeedKey domain_sep nonce ctx_bytes)
    let rawF : Fin 1024 → F := fun r => (colRowDraw O col_seed r).get (hall r)
    let inactSum : F := ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24 r.val), rawF r
    ∃ pad : Array Quintic 1024#usize,
      f5w24_prover.derive_balanced_h_padding inst hash domain_sep nonce ctx_bytes ACTIVE_ROW_MASKS_24 =
        Result.ok (.Ok pad) ∧
      (∀ r : Fin 1024, CanonF (pad.val[r.val]'(by rw [len1024]; exact r.isLt))) ∧
      (∀ r : Fin 1024,
        absF (pad.val[r.val]'(by rw [len1024]; exact r.isLt)) =
          if isActiveMask24 r.val = true then 0
          else if r.val = 1023 then rawF r - inactSum else rawF r) := by
  intro col_seed rawF inactSum
  obtain ⟨rc, hrc_eq, hc_ok, _⟩ :=
    derive_f5_column_semantic_iff_failedSeed inst hash O hO hlt domain_sep nonce ctx_bytes
  obtain ⟨val, hval_eq, hval_spec⟩ := hc_ok hall
  subst hval_eq
  have hvc : ∀ r : Fin 1024, CanonF (val.val[r.val]'(by rw [len1024]; exact r.isLt)) := by
    intro r
    obtain ⟨q, hq_get, hc, _⟩ := hval_spec r
    rw [List.getElem?_eq_getElem (by rw [len1024]; exact r.isLt), Option.some.injEq] at hq_get
    rwa [hq_get]
  have hvv : ∀ r : Fin 1024, absF (val.val[r.val]'(by rw [len1024]; exact r.isLt)) = rawF r := by
    intro r
    obtain ⟨q, hq_get, _, hv⟩ := hval_spec r
    rw [List.getElem?_eq_getElem (by rw [len1024]; exact r.isLt), Option.some.injEq] at hq_get
    subst hq_get
    exact Option.some.inj (hv.trans (Option.some_get (hall r)).symm)
  obtain ⟨pad0, last', hloop, hpad0_eq, hlast_val⟩ :=
    derive_balanced_h_padding_loop_exact 0#usize (by decide) val val hvc
      (fun r => by simp) 0#usize (by decide)
  have hlast1023 : last' = 1023#usize := UScalar.val_eq_imp _ _ (hlast_val (by decide))
  subst hlast1023
  have hpad0_c : ∀ r : ℕ, (hr : r < 1024) → CanonF (pad0.val[r]'(by rw [len1024]; exact hr)) := by
    intro r hr
    rw [hpad0_eq ⟨r, hr⟩]
    split
    · exact quintic_zero_canon
    · exact hvc ⟨r, hr⟩
  obtain ⟨sumq, hsum_eq, hsum_c, hsum_v⟩ := inactive_sum_f_refines pad0 hpad0_c
  have hsum_eqF : absF sumq = inactSum := by
    rw [hsum_v]
    dsimp only [inactSum]
    rw [Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hact : isActiveMask24 r.val = true
    · simp [hact]
    · have hf : isActiveMask24 r.val = false := Bool.eq_false_iff.mpr hact
      simp only [hf, Bool.not_false, ite_true, r.isLt, ↓reduceDIte, hpad0_eq r, Bool.false_eq_true, ite_false]
      exact hvv r
  have hidx1023 : Array.index_usize pad0 1023#usize =
      Result.ok (pad0.val[1023]'(by rw [len1024]; decide)) := by
    simp [Array.index_usize, List.getElem?_eq_getElem (by rw [len1024]; decide : (1023#usize).val < pad0.val.length)]
  obtain ⟨q1, hq1_eq, hq1_c, hq1_v⟩ := f_sub _ sumq (hpad0_c 1023 (by decide)) hsum_c
  let pad : Array Quintic 1024#usize := Aeneas.Std.Array.set pad0 1023#usize q1
  have hupd : Array.update pad0 1023#usize q1 = Result.ok pad := by
    simp [Array.update, pad, Aeneas.Std.Array.set, List.getElem?_eq_getElem (by rw [len1024]; decide : (1023#usize).val < pad0.val.length)]
  refine ⟨pad, ?_, ?_, ?_⟩
  · unfold f5w24_prover.derive_balanced_h_padding
    rw [hrc_eq, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hloop, prod_bind_ok, hsum_eq, bind_ok, hidx1023, bind_ok, hq1_eq, bind_ok, hupd, bind_ok]
  · intro r
    by_cases hr : r.val = 1023
    · have hget : pad.val[r.val]'(by rw [len1024]; exact r.isLt) = q1 := by
        simp [pad, Aeneas.Std.Array.set, hr, List.getElem_set_self]
      rw [hget]; exact hq1_c
    · have hget : pad.val[r.val]'(by rw [len1024]; exact r.isLt) = pad0.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        simp [pad, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hr)]
      rw [hget]; exact hpad0_c r.val r.isLt
  · intro r
    by_cases hact : isActiveMask24 r.val = true
    · have hne : r.val ≠ 1023 := by intro heq; rw [heq, mask_inactive_1023] at hact; cases hact
      have hget : pad.val[r.val]'(by rw [len1024]; exact r.isLt) = pad0.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        simp [pad, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hne)]
      rw [hget, hpad0_eq r, if_pos hact, if_pos hact, quintic_zero_abs]
    · rw [if_neg hact]
      by_cases hr : r.val = 1023
      · have hget : pad.val[r.val]'(by rw [len1024]; exact r.isLt) = q1 := by
          simp [pad, Aeneas.Std.Array.set, hr, List.getElem_set_self]
        rw [hget, if_pos hr, hq1_v, hsum_eqF]
        have hr_eq : r = 1023 := Fin.ext hr
        subst hr_eq
        have h1023 : pad0.val[1023]'(by rw [len1024]; decide) = val.val[1023]'(by rw [len1024]; decide) := by
          have := hpad0_eq 1023
          rw [ite_eq_right (by change ¬ isActiveMask24 1023 = true; rw [mask_inactive_1023]; decide)] at this
          exact this
        rw [h1023]
        exact congrArg (· - inactSum) (hvv 1023)
      · have hget : pad.val[r.val]'(by rw [len1024]; exact r.isLt) = pad0.val[r.val]'(by rw [len1024]; exact r.isLt) := by
          simp [pad, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hr)]
        rw [hget, if_neg hr, hpad0_eq r, if_neg hact, hvv r]

#print axioms derive_balanced_d_loop_eq_zero
#print axioms derive_balanced_d_exact
#print axioms derive_balanced_h_padding_exact
end V2.Coupling.Fifteen.Arith
