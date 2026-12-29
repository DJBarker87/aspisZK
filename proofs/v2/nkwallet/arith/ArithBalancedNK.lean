import nkwallet.arith.ProverLeafNK
import nkmodel.RankNK
import ArithDraws
import AttemptRefine5
import Prover4Base

/-!
# V2-PIN-8 Balanced Masking Columns (`ArithBalancedNK`)

Ports `ArithBalanced.lean` to the pinned V2-PIN-8 prover translation (`AspisV2ProverPin8`,
raw SHA-256 `4c82b27d`) under the 139-link split-key active-row bitmask
`AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24` (215 active rows,
809 inactive rows; logical rows `0` and `59` newly active):

1. `inactiveBoolNK_iff_mask_nk`: `V2Model.NK.Rank.inactiveBoolNK j.val = !isActiveMask24NK (swapDigits j).val`.
2. `inactive_sum_f_refines_nk`: exact refinement of `AspisV2ProverPin8.f5w24_prover.inactive_sum_f`
   summing over all 809 inactive rows of PIN-8 `ACTIVE_ROW_MASKS_24`.
3. `derive_balanced_d_loop_eq_960`: proves `derive_balanced_d_loop` skips `j = 0..14`
   (whose logical rows `64 * j` are all active in PIN-8) and stops at `j = 15`,
   returning `some 960#usize` (`RankNK.balanceRowNK`).
4. `derive_balanced_d_exact_nk`: coordinate-exact refinement of `derive_balanced_d`
   on PIN-8 `ACTIVE_ROW_MASKS_24` (row `960` shifted by `-inactSumNK`; all other rows verbatim).
5. `derive_balanced_h_padding_exact_nk`: coordinate-exact refinement of `derive_balanced_h_padding`
   on PIN-8 `ACTIVE_ROW_MASKS_24` (215 active rows zeroed; row `1023` shifted by `-inactSumNK`).
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Concrete V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field.quintic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

attribute [local irreducible] colRowDraw

local notation "e₀" => Cost2.v2EquivF_comp

/-- The pinned V2-PIN-8 64-word active-row bitmask (`215` active rows, `809` inactive rows). -/
abbrev activeMasksPin8 : Array U16 64#usize :=
  AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24

/-- Logical-row activity indicator read directly from `activeMasksPin8`. -/
def isActiveMask24NK (r : ℕ) : Bool :=
  if h : r / 16 < 64 then
    let m := activeMasksPin8.val[r / 16]'(by rw [activeMasksPin8.property]; exact h)
    (((m.val >>> (r % 16)) % 2) == 1)
  else false

private theorem len1024 {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

/-- `V2Model.NK.Rank.inactiveBoolNK` agrees with `!isActiveMask24NK ∘ swapDigits` on all `1,024` rows. -/
theorem inactiveBoolNK_iff_mask_nk (j : Fin 1024) :
    V2Model.NK.Rank.inactiveBoolNK j.val = !isActiveMask24NK (Payment.swapDigits j).val := by
  exact (show ∀ j : Fin 1024,
    V2Model.NK.Rank.inactiveBoolNK j.val = !isActiveMask24NK (Payment.swapDigits j).val by
      decide +kernel) j

theorem mask_active_nk_0 : isActiveMask24NK 0 = true := by
  unfold isActiveMask24NK activeMasksPin8
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
  decide

theorem mask_active_nk_59 : isActiveMask24NK 59 = true := by
  unfold isActiveMask24NK activeMasksPin8
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
  decide

theorem mask_inactive_nk_960 : isActiveMask24NK 960 = false := by
  unfold isActiveMask24NK activeMasksPin8
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
  decide

theorem mask_inactive_nk_1023 : isActiveMask24NK 1023 = false := by
  unfold isActiveMask24NK activeMasksPin8
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
  decide

private theorem swap_lt15_active :
    ∀ j : Fin 15, isActiveMask24NK (Payment.swapDigits ⟨j.val, by omega⟩).val = true := by
  decide +kernel

private theorem swap_15_eq_960 : Payment.swapDigits (15 : Fin 1024) = 960 := by decide

private theorem mask_bit_eval_nk (s : Usize) (hlt : s.val < 1024) :
    ∃ m : U16, Array.index_usize activeMasksPin8 (Usize.wrapping_shr s 4#u32) = Result.ok m ∧
      ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) != 0#u16) =
        isActiveMask24NK s.val := by
  have hshr : (Usize.wrapping_shr s 4#u32).val = s.val / 16 := by
    have hnb : 4 < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    change (s.bv >>> (4 % UScalarTy.Usize.numBits)).toNat = s.val / 16
    rw [Nat.mod_eq_of_lt hnb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hdiv : s.val / 16 < 64 := by omega
  have hlen64 : activeMasksPin8.val.length = 64 := activeMasksPin8.property
  let m := activeMasksPin8.val[s.val / 16]'(by omega)
  refine ⟨m, by
    simp [Array.index_usize, hshr,
      List.getElem?_eq_getElem (by omega : s.val / 16 < activeMasksPin8.val.length), m], ?_⟩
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
      subst hk; simp
  unfold isActiveMask24NK
  rw [dite_eq_left hdiv]
  dsimp only
  have hne_iff : ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) ≠ 0#u16) ↔
      ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))).val ≠ 0) := by
    constructor
    · intro h hv; exact h (UScalar.val_eq_imp _ _ hv)
    · intro h hv; exact h (congrArg UScalar.val hv)
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, hne_iff, htest, beq_iff_eq]

private theorem iter_next_lt (s : Usize) (hlt : s.val < 1024) :
    ∃ s1 : Usize, s1.val = s.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := s, «end» := 1024#usize } =
        Result.ok (some s, { start := s1, «end» := 1024#usize }) := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (by
    have : 2048 < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    omega)
  refine ⟨s1, rfl, ?_⟩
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

private theorem iter_next_done (s : Usize) (hge : ¬ s.val < 1024) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := 1024#usize } =
      Result.ok (none, { start := s, «end» := 1024#usize }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
    core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s 1024#usize = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; omega
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

/-! ## 1. `inactive_sum_f` over PIN-8 `ACTIVE_ROW_MASKS_24` (809 inactive rows) -/

private theorem inactive_sum_f_loop_refines_nk
    (val : Array Quintic 1024#usize)
    (hvc : ∀ r : ℕ, (hr : r < 1024) → CanonF (val.val[r]'(by rw [len1024]; exact hr)))
    (s : Usize) (hs : s.val ≤ 1024)
    (acc : Quintic) (hacc : CanonF acc) :
    ∃ sumq : Quintic,
      AspisV2Prover.f5w24_prover.inactive_sum_f_loop { start := s, «end» := 1024#usize }
        val activeMasksPin8 acc = Result.ok sumq ∧
      CanonF sumq ∧
      absF sumq = absF acc +
        ∑ r ∈ (Finset.Ico s.val 1024).filter (fun r => !isActiveMask24NK r),
          if hr : r < 1024 then absF (val.val[r]'(by rw [len1024]; exact hr)) else 0 := by
  generalize hrem : 1024 - s.val = rem
  induction rem generalizing s acc with
  | zero =>
    have hs1024 : s.val = 1024 := by omega
    refine ⟨acc, ?_, hacc, ?_⟩
    · unfold AspisV2Prover.f5w24_prover.inactive_sum_f_loop; rw [loop]
      unfold AspisV2Prover.f5w24_prover.inactive_sum_f_loop.body
      dsimp only
      rw [iter_next_done s (by omega), prod_bind_ok]; dsimp only; rw [bind_ok]
    · simp [hs1024]
  | succ rem ih =>
    have hlt : s.val < 1024 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := iter_next_lt s hlt
    obtain ⟨m, hm_ok, hm_bit⟩ := mask_bit_eval_nk s hlt
    have hIco : Finset.Ico s.val 1024 = insert s.val (Finset.Ico s1.val 1024) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, hs1_val]; omega
    have hnotmem : s.val ∉ Finset.Ico s1.val 1024 := by simp [hs1_val]
    cases hact : isActiveMask24NK s.val with
    | true =>
      rw [hact] at hm_bit
      have hne0 : (m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) ≠ 0#u16 :=
        bne_iff_ne.mp hm_bit
      obtain ⟨sumq, hloop, hc, hv⟩ := ih s1 (by omega) acc hacc (by omega)
      refine ⟨sumq, ?_, hc, ?_⟩
      · unfold AspisV2Prover.f5w24_prover.inactive_sum_f_loop; rw [loop]
        unfold AspisV2Prover.f5w24_prover.inactive_sum_f_loop.body
        dsimp only
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift,
          ite_eq_right hne0, bind_ok]
        exact hloop
      · rw [hv, hIco, Finset.filter_insert]
        simp [hact]
    | false =>
      rw [hact] at hm_bit
      have heq0 : (m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) = 0#u16 := by
        by_contra hne
        have := bne_iff_ne.mpr hne
        rw [this] at hm_bit; cases hm_bit
      have hidx : Array.index_usize val s = Result.ok (val.val[s.val]'(by rw [len1024]; exact hlt)) := by
        simp [Array.index_usize, List.getElem?_eq_getElem (by rw [len1024 val]; exact hlt)]
      obtain ⟨acc1, hadd_eq, hacc1_c, hacc1_v⟩ := f_add acc _ hacc (hvc s.val hlt)
      obtain ⟨sumq, hloop, hc, hv⟩ := ih s1 (by omega) acc1 hacc1_c (by omega)
      refine ⟨sumq, ?_, hc, ?_⟩
      · unfold AspisV2Prover.f5w24_prover.inactive_sum_f_loop; rw [loop]
        unfold AspisV2Prover.f5w24_prover.inactive_sum_f_loop.body
        dsimp only
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift,
          ite_eq_left heq0, hidx, bind_ok, hadd_eq, bind_ok, bind_ok]
        exact hloop
      · rw [hv, hacc1_v, hIco, Finset.filter_insert]
        have hnotmem' : s.val ∉ (Finset.Ico s1.val 1024).filter (fun r => !isActiveMask24NK r) := by
          intro hm; exact hnotmem (Finset.mem_filter.mp hm).1
        simp only [hact, Bool.not_false, ↓reduceIte, Finset.sum_insert hnotmem', hlt, ↓reduceDIte]
        ring

/-- Exact refinement of `AspisV2ProverPin8.f5w24_prover.inactive_sum_f` over the 809 inactive
rows of `ACTIVE_ROW_MASKS_24` (PIN-8). -/
theorem inactive_sum_f_refines_nk
    (val : Array Quintic 1024#usize)
    (hvc : ∀ r : ℕ, (hr : r < 1024) → CanonF (val.val[r]'(by rw [len1024]; exact hr))) :
    ∃ sumq : Quintic,
      AspisV2ProverPin8.f5w24_prover.inactive_sum_f val activeMasksPin8 = Result.ok sumq ∧
      CanonF sumq ∧
      absF sumq = ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24NK r.val),
        absF (val.val[r.val]'(by rw [len1024]; exact r.isLt)) := by
  rw [eq_f5w24_prover_inactive_sum_f]
  obtain ⟨sumq, hloop, hc, hv⟩ :=
    inactive_sum_f_loop_refines_nk val hvc 0#usize (by decide) Quintic.ZERO quintic_zero_canon
  refine ⟨sumq, ?_, hc, ?_⟩
  · unfold AspisV2Prover.f5w24_prover.inactive_sum_f; exact hloop
  · rw [hv, quintic_zero_abs, zero_add]
    have h0u : (0#usize).val = 0 := rfl
    have hIco : Finset.Ico 0 1024 = Finset.range 1024 := Nat.Ico_zero_eq_range 1024
    rw [h0u, hIco, Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro r _
    simp only [r.isLt, ↓reduceDIte]

/-! ## 2. `derive_balanced_d_loop` selects logical row `960` (`j = 15`) on PIN-8 -/

private theorem selected_false_of_lt_64 (hrc : RangeContainsUsizeSpec) (j : Usize) (hj : j.val < 64) :
    AspisV2Prover.f5w24_rank.selected j = Result.ok false := by
  unfold AspisV2Prover.f5w24_rank.selected
  rw [hrc, bind_ok]
  have h1 : ¬ (64 ≤ j.val ∧ j.val < 320) := by omega
  have h2 : ¬ (j ≥ (960#usize)) := by
    change ¬ (960 ≤ j.val); omega
  simp [h1, h2]

private theorem derive_balanced_d_loop_from (hrc : RangeContainsUsizeSpec)
    (j : Usize) (hj : j.val ≤ 15) :
    AspisV2Prover.f5w24_prover.derive_balanced_d_loop { start := j, «end» := 1024#usize }
      activeMasksPin8 = Result.ok (some 960#usize) := by
  generalize hrem : 15 - j.val = rem
  induction rem generalizing j with
  | zero =>
    have hj15 : j.val = 15 := by omega
    have hj_eq : j = 15#usize := UScalar.val_eq_imp _ _ hj15
    subst hj_eq
    obtain ⟨s1, _, hnext⟩ := iter_next_lt 15#usize (by decide)
    have hsel := selected_false_of_lt_64 hrc 15#usize (by decide)
    have hrow : AspisV2Prover.transport.Variant.row AspisV2Prover.transport.Variant.S2 15#usize =
        Result.ok 960#usize := by
      have hr := variant_row_s2_refines 15
      simpa [swap_15_eq_960] using hr
    obtain ⟨m, hm_ok, hm_bit⟩ := mask_bit_eval_nk 960#usize (by decide)
    have h960u : (960#usize).val = 960 := rfl
    rw [h960u, mask_inactive_nk_960] at hm_bit
    have heq0 : (m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (960#usize &&& 15#usize))) = 0#u16 := by
      by_contra hne
      have := bne_iff_ne.mpr hne
      rw [this] at hm_bit; cases hm_bit
    unfold AspisV2Prover.f5w24_prover.derive_balanced_d_loop; rw [loop]
    unfold AspisV2Prover.f5w24_prover.derive_balanced_d_loop.body
    rw [hnext, prod_bind_ok]; dsimp only
    rw [hsel, bind_ok]
    simp only [Bool.false_eq_true, ite_false, hrow, bind_ok]
    rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift,
      ite_eq_left heq0, bind_ok]
  | succ rem ih =>
    have hjlt : j.val < 15 := by omega
    obtain ⟨j1, hj1_val, hnext⟩ := iter_next_lt j (by omega)
    have hsel := selected_false_of_lt_64 hrc j (by omega)
    let rFin : Fin 1024 := Payment.swapDigits ⟨j.val, by omega⟩
    let rU : Usize := UScalar.ofNatCore rFin.val (by
      have : 1024 < 2 ^ UScalarTy.Usize.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      exact lt_trans rFin.isLt this)
    have hrow : AspisV2Prover.transport.Variant.row AspisV2Prover.transport.Variant.S2 j =
        Result.ok rU := by
      have hr := variant_row_s2_refines ⟨j.val, by omega⟩
      have hj_mk : UScalar.ofNatCore j.val (by
        have : 1024 < 2 ^ UScalarTy.Usize.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
        omega) = j := UScalar.val_eq_imp _ _ rfl
      simpa [hj_mk, rU, rFin] using hr
    obtain ⟨m, hm_ok, hm_bit⟩ := mask_bit_eval_nk rU rFin.isLt
    have hact : isActiveMask24NK rU.val = true := swap_lt15_active ⟨j.val, hjlt⟩
    rw [hact] at hm_bit
    have hne0 : (m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (rU &&& 15#usize))) ≠ 0#u16 :=
      bne_iff_ne.mp hm_bit
    unfold AspisV2Prover.f5w24_prover.derive_balanced_d_loop; rw [loop]
    unfold AspisV2Prover.f5w24_prover.derive_balanced_d_loop.body
    rw [hnext, prod_bind_ok]; dsimp only
    rw [hsel, bind_ok]
    simp only [Bool.false_eq_true, ite_false, hrow, bind_ok]
    rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift,
      ite_eq_right hne0, bind_ok]
    exact ih j1 (by omega) (by omega)

/-- On V2-PIN-8 `ACTIVE_ROW_MASKS_24`, `derive_balanced_d_loop` skips `j = 0..14`
(all active) and stops at `j = 15`, returning logical row `960` (`RankNK.balanceRowNK`). -/
theorem derive_balanced_d_loop_eq_960 (hrc : RangeContainsUsizeSpec) :
    AspisV2ProverPin8.f5w24_prover.derive_balanced_d_loop
      { start := 0#usize, «end» := 1024#usize } activeMasksPin8 =
      Result.ok (some 960#usize) := by
  rw [eq_f5w24_prover_derive_balanced_d_loop]
  exact derive_balanced_d_loop_from hrc 0#usize (by decide)

/-! ## 3. Coordinate-exact `derive_balanced_d` and `derive_balanced_h_padding` on PIN-8 -/

/-- Coordinate-exact refinement of `AspisV2ProverPin8.f5w24_prover.derive_balanced_d` on PIN-8
`ACTIVE_ROW_MASKS_24`: logical row `960` is shifted by `-inactSumNK` (sum over the 809 inactive
rows), and every row `r ≠ 960` preserves its sampled value verbatim. -/
theorem derive_balanced_d_exact_nk {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (nonce : Block) (ctx_bytes : Slice U8)
    (hall : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey maskDDomain nonce ctx_bytes)) j).isSome) :
    let col_seed := O (fColSeedKey maskDDomain nonce ctx_bytes)
    let rawF : Fin 1024 → F := fun r => (colRowDraw O col_seed r).get (hall r)
    let inactSumNK : F := ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24NK r.val), rawF r
    ∃ d : Array Quintic 1024#usize,
      AspisV2ProverPin8.f5w24_prover.derive_balanced_d inst hash nonce ctx_bytes activeMasksPin8 =
        Result.ok (.Ok d) ∧
      (∀ r : Fin 1024, CanonF (d.val[r.val]'(by rw [len1024]; exact r.isLt))) ∧
      (∀ r : Fin 1024,
        absF (d.val[r.val]'(by rw [len1024]; exact r.isLt)) =
          if r.val = 960 then rawF r - inactSumNK else rawF r) := by
  intro col_seed rawF inactSumNK
  rw [eq_f5w24_prover_derive_balanced_d]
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
    exact Option.some.inj (hv.trans (Option.some_get (hall r)).symm)
  obtain ⟨sumq, hsum_eq, hsum_c, hsum_v⟩ := inactive_sum_f_refines_nk val hvc
  rw [eq_f5w24_prover_inactive_sum_f] at hsum_eq
  have hsum_eqF : absF sumq = inactSumNK := by
    rw [hsum_v]
    dsimp only [inactSumNK]
    apply Finset.sum_congr rfl
    intro r _
    exact hvv r
  have hidx960 : Array.index_usize val 960#usize = Result.ok (val.val[960]'(by rw [len1024]; decide)) := by
    simp [Array.index_usize, List.getElem?_eq_getElem (by rw [len1024]; decide : (960#usize).val < val.val.length)]
  obtain ⟨q1, hq1_eq, hq1_c, hq1_v⟩ := f_sub _ sumq (hvc 960 (by decide)) hsum_c
  let d : Array Quintic 1024#usize := Aeneas.Std.Array.set val 960#usize q1
  have hupd : Array.update val 960#usize q1 = Result.ok d := by
    simp [Array.update, d, Aeneas.Std.Array.set,
      List.getElem?_eq_getElem (by rw [len1024]; decide : (960#usize).val < val.val.length)]
  have hloop960 := derive_balanced_d_loop_from hrc 0#usize (by decide)
  refine ⟨d, ?_, ?_, ?_⟩
  · unfold AspisV2Prover.f5w24_prover.derive_balanced_d
    simp only [bind_lift]
    rw [show (Array.make 24#usize
      [85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8, 50#u8, 58#u8, 70#u8, 53#u8,
        87#u8, 50#u8, 52#u8, 58#u8, 77#u8, 65#u8, 83#u8, 75#u8, 45#u8, 68#u8]).to_slice = maskDDomain from rfl]
    rw [hrc_eq, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hloop960, bind_ok]
    simp only [core.option.Option.expect, Result.ofOption, bind_ok, hsum_eq, hidx960, hq1_eq, hupd]
  · intro r
    by_cases hr960 : r.val = 960
    · have hget : d.val[r.val]'(by rw [len1024]; exact r.isLt) = q1 := by
        simp [d, Aeneas.Std.Array.set, hr960, List.getElem_set_self]
      rw [hget]; exact hq1_c
    · have hget : d.val[r.val]'(by rw [len1024]; exact r.isLt) = val.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        simp [d, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hr960)]
      rw [hget]; exact hvc r.val r.isLt
  · intro r
    by_cases hr960 : r.val = 960
    · have hget : d.val[r.val]'(by rw [len1024]; exact r.isLt) = q1 := by
        simp [d, Aeneas.Std.Array.set, hr960, List.getElem_set_self]
      rw [hget, ite_eq_left hr960, hq1_v, hsum_eqF]
      have hr_eq : r = 960 := Fin.ext hr960
      subst hr_eq
      exact congrArg (· - inactSumNK) (hvv 960)
    · have hget : d.val[r.val]'(by rw [len1024]; exact r.isLt) = val.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        simp [d, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hr960)]
      rw [hget, ite_eq_right hr960, hvv r]

private theorem derive_balanced_h_padding_loop_exact_nk
    (s : Usize) (hs : s.val ≤ 1024)
    (val pad : Array Quintic 1024#usize)
    (hagree : ∀ r : Fin 1024,
      pad.val[r.val]'(by rw [len1024]; exact r.isLt) =
        if r.val < s.val ∧ isActiveMask24NK r.val = true then Quintic.ZERO
        else val.val[r.val]'(by rw [len1024]; exact r.isLt))
    (last_inact : Usize) (hlast_lt : last_inact.val < 1024) :
    ∃ (pad' : Array Quintic 1024#usize) (last' : Usize),
      AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop { start := s, «end» := 1024#usize }
        activeMasksPin8 pad last_inact = Result.ok (pad', last') ∧
      (∀ r : Fin 1024,
        pad'.val[r.val]'(by rw [len1024]; exact r.isLt) =
          if isActiveMask24NK r.val = true then Quintic.ZERO
          else val.val[r.val]'(by rw [len1024]; exact r.isLt)) ∧
      (s.val ≤ 1023 → last'.val = 1023) := by
  generalize hrem : 1024 - s.val = rem
  induction rem generalizing s pad last_inact with
  | zero =>
    have hs1024 : s.val = 1024 := by omega
    refine ⟨pad, last_inact, ?_, ?_, fun h => by omega⟩
    · unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop; rw [loop]
      unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop.body
      dsimp only
      rw [iter_next_done s (by omega), prod_bind_ok]; dsimp only; rw [bind_ok]
    · intro r
      have := hagree r
      simp only [hs1024, r.isLt, true_and] at this
      exact this
  | succ rem ih =>
    have hlt : s.val < 1024 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := iter_next_lt s hlt
    obtain ⟨m, hm_ok, hm_bit⟩ := mask_bit_eval_nk s hlt
    cases hact : isActiveMask24NK s.val with
    | true =>
      rw [hact] at hm_bit
      let pad1 : Array Quintic 1024#usize := Aeneas.Std.Array.set pad s Quintic.ZERO
      have hupd : Array.update pad s Quintic.ZERO = Result.ok pad1 := by
        simp [Array.update, pad1, Aeneas.Std.Array.set,
          List.getElem?_eq_getElem (by rw [len1024]; exact hlt : s.val < pad.val.length)]
      have hagree1 : ∀ r : Fin 1024,
          pad1.val[r.val]'(by rw [len1024]; exact r.isLt) =
            if r.val < s1.val ∧ isActiveMask24NK r.val = true then Quintic.ZERO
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
      · unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop; rw [loop]
        unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop.body
        dsimp only
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift, hm_bit,
          ite_eq_left rfl, hupd, bind_ok, bind_ok]
        exact hloop
      · intro hsle
        have hne1023 : s.val ≠ 1023 := by
          intro heq; rw [heq, mask_inactive_nk_1023] at hact; cases hact
        exact hlast' (by omega)
    | false =>
      rw [hact] at hm_bit
      have hagree1 : ∀ r : Fin 1024,
          pad.val[r.val]'(by rw [len1024]; exact r.isLt) =
            if r.val < s1.val ∧ isActiveMask24NK r.val = true then Quintic.ZERO
            else val.val[r.val]'(by rw [len1024]; exact r.isLt) := by
        intro r
        rw [hagree r]
        by_cases hrs : r.val = s.val
        · simp [hrs, hact]
        · have hiff : (r.val < s.val) ↔ (r.val < s1.val) := by omega
          simp [hiff]
      obtain ⟨pad', last', hloop, hspec', hlast'⟩ := ih s1 (by omega) pad hagree1 s hlt (by omega)
      refine ⟨pad', last', ?_, hspec', ?_⟩
      · unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop; rw [loop]
        unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop.body
        dsimp only
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift, hm_bit,
          ite_eq_right (by decide : ¬ false = true), bind_ok]
        exact hloop
      · intro hsle
        by_cases hs1023 : s.val = 1023
        · have hs1_1024 : s1.val = 1024 := by omega
          have hdone : AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop
              { start := s1, «end» := 1024#usize } activeMasksPin8 pad s = Result.ok (pad, s) := by
            unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop; rw [loop]
            unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop.body
            dsimp only
            rw [iter_next_done s1 (by omega), prod_bind_ok]; dsimp only; rw [bind_ok]
          have hpair := Result.ok_injective (hdone.symm.trans hloop)
          have := (Prod.mk.inj hpair).2
          rw [← this, hs1023]
        · exact hlast' (by omega)

/-- Coordinate-exact refinement of `AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding`
on PIN-8 `ACTIVE_ROW_MASKS_24`: all 215 active rows are zeroed, inactive rows `r ≠ 1023`
preserve their sampled value verbatim, and row `1023` is shifted by `-inactSumNK`. -/
theorem derive_balanced_h_padding_exact_nk {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hlt : ArrayLtU64Spec)
    (domain_sep : Slice U8) (nonce : Block) (ctx_bytes : Slice U8)
    (hall : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey domain_sep nonce ctx_bytes)) j).isSome) :
    let col_seed := O (fColSeedKey domain_sep nonce ctx_bytes)
    let rawF : Fin 1024 → F := fun r => (colRowDraw O col_seed r).get (hall r)
    let inactSumNK : F := ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24NK r.val), rawF r
    ∃ pad : Array Quintic 1024#usize,
      AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding inst hash domain_sep nonce ctx_bytes
        activeMasksPin8 = Result.ok (.Ok pad) ∧
      (∀ r : Fin 1024, CanonF (pad.val[r.val]'(by rw [len1024]; exact r.isLt))) ∧
      (∀ r : Fin 1024,
        absF (pad.val[r.val]'(by rw [len1024]; exact r.isLt)) =
          if isActiveMask24NK r.val = true then 0
          else if r.val = 1023 then rawF r - inactSumNK else rawF r) := by
  intro col_seed rawF inactSumNK
  rw [eq_f5w24_prover_derive_balanced_h_padding]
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
    derive_balanced_h_padding_loop_exact_nk 0#usize (by decide) val val
      (fun r => by simp) 0#usize (by decide)
  have hlast1023 : last' = 1023#usize := UScalar.val_eq_imp _ _ (hlast_val (by decide))
  subst hlast1023
  have hpad0_c : ∀ r : ℕ, (hr : r < 1024) → CanonF (pad0.val[r]'(by rw [len1024]; exact hr)) := by
    intro r hr
    rw [hpad0_eq ⟨r, hr⟩]
    split
    · exact quintic_zero_canon
    · exact hvc ⟨r, hr⟩
  obtain ⟨sumq, hsum_eq, hsum_c, hsum_v⟩ := inactive_sum_f_refines_nk pad0 hpad0_c
  rw [eq_f5w24_prover_inactive_sum_f] at hsum_eq
  have hsum_eqF : absF sumq = inactSumNK := by
    rw [hsum_v]
    dsimp only [inactSumNK]
    apply Finset.sum_congr rfl
    intro r hr
    have hna : isActiveMask24NK r.val = false := by
      have := (Finset.mem_filter.mp hr).2
      simpa using this
    rw [hpad0_eq r]
    simp only [hna, Bool.false_eq_true, ↓reduceIte]
    exact hvv r
  have hidx1023 : Array.index_usize pad0 1023#usize =
      Result.ok (pad0.val[1023]'(by rw [len1024]; decide)) := by
    simp [Array.index_usize, List.getElem?_eq_getElem (by rw [len1024]; decide : (1023#usize).val < pad0.val.length)]
  obtain ⟨q1, hq1_eq, hq1_c, hq1_v⟩ := f_sub _ sumq (hpad0_c 1023 (by decide)) hsum_c
  let pad : Array Quintic 1024#usize := Aeneas.Std.Array.set pad0 1023#usize q1
  have hupd : Array.update pad0 1023#usize q1 = Result.ok pad := by
    simp [Array.update, pad, Aeneas.Std.Array.set,
      List.getElem?_eq_getElem (by rw [len1024]; decide : (1023#usize).val < pad0.val.length)]
  refine ⟨pad, ?_, ?_, ?_⟩
  · unfold AspisV2Prover.f5w24_prover.derive_balanced_h_padding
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
    by_cases hact : isActiveMask24NK r.val = true
    · have hne : r.val ≠ 1023 := by intro heq; rw [heq, mask_inactive_nk_1023] at hact; cases hact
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
          rw [ite_eq_right (by change ¬ isActiveMask24NK 1023 = true; rw [mask_inactive_nk_1023]; decide)] at this
          exact this
        rw [h1023]
        exact congrArg (· - inactSumNK) (hvv 1023)
      · have hget : pad.val[r.val]'(by rw [len1024]; exact r.isLt) = pad0.val[r.val]'(by rw [len1024]; exact r.isLt) := by
          simp [pad, Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hr)]
        rw [hget, if_neg hr, hpad0_eq r, if_neg hact, hvv r]

#print axioms inactiveBoolNK_iff_mask_nk
#print axioms inactive_sum_f_refines_nk
#print axioms derive_balanced_d_loop_eq_960
#print axioms derive_balanced_d_exact_nk
#print axioms derive_balanced_h_padding_exact_nk

end V2.NKWallet.Arith
