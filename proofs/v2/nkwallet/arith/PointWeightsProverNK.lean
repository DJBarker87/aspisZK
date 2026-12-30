import nkwallet.arith.ProverBlocksNK
import nkwallet.arith.ArithModelBalanceNK
import OpeningAndFoldRefine

/-!
# V2-PIN-8 Point Weights & Inactive-Sum Prover Refinement (`PointWeightsProverNK`)

Refines all four `f5w24_weights` / `f5w24_prover` functions in `AspisV2ProverPin8`
(`4c82b27d`) affected by `S2_INACTIVE_GROUPS` and `S2_INACTIVE_MASKS` (`809` inactive rows,
`V2Model.NK.Rank.inactiveBoolNK`):

1. `point_weights_raw_nk_refines`: refines `PointWeightsF5W24.raw` to `rawWeightFNK`
   (matching `V2Model.NK.Rank.W_NK` on every `k < 8` and `j < 1024`).
2. `point_weights_materialize_nk_refines`: refines `PointWeightsF5W24.materialize` to
   `combinedWeightFNK` (matching `V2Model.NK.Rank.dualWeight_NK`).
3. `point_weights_dual_raw_g_nk_refines`: refines `PointWeightsF5W24.dual_raw_g` to
   `dualRawWeightGNK` (matching `V2Model.NK.Rank.dual_NK`).
4. `inactive_sum_g_nk_refines`: refines `f5w24_prover.inactive_sum_g` to the `809`-row
   `inactiveBoolNK` sum over `G`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.NKWallet.Arith.ProverLeaf V2.NKWallet.Arith.ProverBlocks
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.f5w24_weights AspisV2Prover.f5w24_prover
open V2Model.NK.Rank
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## 1. Mathematical NK weight specifications -/

/-- Exact raw weight over `F` for V2-PIN-8 (`kind = 0` uses `inactiveBoolNK`, `809` rows;
`kind ∈ 1..7` agrees identically with PIN-7 `rawWeightF`). -/
def rawWeightFNK (alpha : Fin 10 → F) (zs : Fin 3 → F × F) (kind j : ℕ) : F :=
  if kind = 0 then (if inactiveBoolNK j then 1 else 0)
  else rawWeightF alpha zs kind j

/-- Combined `kappa`-weighted relation vector over `F` for V2-PIN-8 (`∑_{k<8} rawWeightFNK * kappa^k`). -/
def combinedWeightFNK (alpha : Fin 10 → F) (zs : Fin 3 → F × F) (kappa : F) (j : ℕ) : F :=
  ∑ k : Fin 8, rawWeightFNK alpha zs k.val j * kappa ^ k.val

/-- Dual-folded weight over `G` for V2-PIN-8 (`kind < 8`, `j < 64`). -/
def dualRawWeightGNK (alpha : Fin 10 → F) (zs : Fin 3 → F × F) (kind j : ℕ) (a0 a1 : G) : G :=
  ((1 / 16 : G)) * ∑ s : Fin 16,
    a0 ^ permVal (s.val % 4) * a1 ^ permVal (s.val / 4) *
      algebraMap F G (rawWeightFNK alpha zs kind (16 * j + s.val))

private theorem usize_lt_pow_w (n : ℕ) (h : n ≤ 2 ^ 30) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2 ^ 30 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with hnb | hnb <;> simp [UScalarTy.numBits, hnb]
  omega

private theorem arr_idx_w {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem sl_idx_w {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val[i.val]'hi) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

private theorem range_next_lt_w (s b : Usize) (hlt : s.val < b.val) (hb : b.val ≤ 1024) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := b } =
      Result.ok (some s, { start := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega)), «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
    core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt' : liftFun2 core.cmp.impls.PartialOrdUsize.lt s b = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact hlt
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt', bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize =
      Result.ok (some (UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega)))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hle : s.val + 1 ≤ UScalar.max .Usize := by
      have hd : UScalar.max UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 := by
        simp [UScalar.max, UScalarTy.numBits]
      rw [hd]; rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega
    simp [hle]
  rw [hfc, bind_ok]

private theorem range_next_eq_w (b : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := b, «end» := b } =
      Result.ok (none, { start := b, «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
    core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt b b = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem vec_push_w {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 30) :
    ∃ v' : alloc.vec.Vec α, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.length < Usize.max := by
    have h1 := usize_max_ge_big (2 ^ 30) le_rfl
    change v.val.length < Usize.max; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  unfold alloc.vec.Vec.push; simp [hlt]

private theorem spec_elim_w {α : Type} {m : Result α} {P : α → Prop} (h : Aeneas.Std.WP.spec m P) :
    ∃ x, m = Result.ok x ∧ P x := by
  refine Result.cases (motive := fun m => Aeneas.Std.WP.spec m P → ∃ x, m = Result.ok x ∧ P x)
    m ?_ ?_ ?_ h
  · intro x hx; exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp hx⟩
  · intro e k hk
    cases e with
    | fail err =>
      have heq : Result.vis (.fail err) k = Result.fail err := by
        unfold Result.fail; congr 1; funext x; exact x.elim
      rw [heq, Aeneas.Std.WP.spec_fail] at hk; exact False.elim hk
  · intro hd; rw [Aeneas.Std.WP.spec_div] at hd; exact False.elim hd

private theorem usize_div_eq_w (a b q : Usize) (hb : b.val ≠ 0) (hq : a.val / b.val = q.val) :
    a / b = Result.ok q := by
  change UScalar.div a b = Result.ok q
  unfold UScalar.div
  have hbne : (b.bv != 0) = true := by
    simp only [bne_iff_ne]; intro h
    have hv : b.bv.toNat = b.val := rfl
    rw [h] at hv; exact hb hv.symm
  rw [ite_eq_left hbne]; congr 1; apply UScalar.val_eq_imp
  change (a.bv / b.bv).toNat = q.val
  rw [BitVec.toNat_udiv]; exact hq

private theorem usize_rem_eq_w (a b r : Usize) (hb : b.val ≠ 0) (hr : a.val % b.val = r.val) :
    a % b = Result.ok r := by
  change UScalar.rem a b = Result.ok r
  unfold UScalar.rem
  have hbne : (b.val != 0) = true := by simp [hb]
  rw [ite_eq_left hbne]; congr 1; apply UScalar.val_eq_imp
  change (a.bv % b.bv).toNat = r.val
  rw [BitVec.toNat_umod]; exact hr

/-! ## 2. `PointWeightsF5W24.raw` on `AspisV2ProverPin8` -/

private theorem raw_ne_zero_eq_pin7 (w : PointWeightsF5W24) (kind j : Usize) (hk : kind.val ≠ 0) :
    AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw w kind j =
      AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw w kind j := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw
    AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw
  cases h : kind.val with
  | zero => exact absurd h hk
  | succ k =>
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [
      eq_transport_Variant_row,
      eq_aspis_core_field_quintic_Quintic_ZERO,
      eq_aspis_core_field_quintic_Quintic_ONE,
      eq_aspis_core_field_quintic_Quintic_pow,
      eq_f5w24_weights_PointWeightsF5W24_raw_loop0,
      eq_f5w24_weights_PointWeightsF5W24_raw_loop1,
      eq_f5w24_weights_PointWeightsF5W24_raw_loop2,
      eq_f5w24_weights_PointWeightsF5W24_raw_loop3]

private theorem raw_zero_nk (w : PointWeightsF5W24) (j : Usize) (hj : j.val < 1024) :
    AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw w 0#usize j =
      Result.ok (if inactiveBoolNK j.val then Quintic.ONE else Quintic.ZERO) := by
  have hshr : (Usize.wrapping_shr j 4#u32).val = j.val / 16 := by
    have hnb : 4 < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    change (j.bv >>> (4 % UScalarTy.Usize.numBits)).toNat = j.val / 16
    rw [Nat.mod_eq_of_lt hnb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have ht_lt : j.val / 16 < 64 := by omega
  let t : Fin 64 := ⟨j.val / 16, ht_lt⟩
  have hg_idx := arr_idx_w AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS
    (Usize.wrapping_shr j 4#u32) (by rw [AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS.property, hshr]; exact ht_lt)
  let g_u8 := AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS.val[(Usize.wrapping_shr j 4#u32).val]'(by
    rw [AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS.property, hshr]; exact ht_lt)
  have hg_eq : g_u8.val = s2GroupNatNK t.val := by
    unfold s2GroupNatNK g_u8 t
    have hlen : j.val / 16 < AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS.val.length := by
      rw [AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS.property]; exact ht_lt
    simp only [hshr, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hg_lt : s2GroupNatNK t.val < 12 := s2_inactive_groups_nk_lt t
  have hg_cast : (UScalar.cast .Usize g_u8).val = s2GroupNatNK t.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      have := usize_lt_pow_w 12 (by decide); rw [hg_eq]; omega), hg_eq]
  have hm_idx := arr_idx_w AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS
    (UScalar.cast .Usize g_u8) (by rw [AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.property, hg_cast]; exact hg_lt)
  let m_u16 := AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.val[(UScalar.cast .Usize g_u8).val]'(by
    rw [AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.property, hg_cast]; exact hg_lt)
  have hm_eq : m_u16.val = s2MaskNatNK (s2GroupNatNK t.val) := by
    unfold s2MaskNatNK m_u16
    have hlen : s2GroupNatNK t.val < AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.val.length := by
      rw [AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.property]; exact hg_lt
    simp only [hg_cast, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hand15 : (j &&& 15#usize).val = j.val % 16 := by
    rw [UScalar.val_and, show (15#usize).val = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hcast32 : (UScalar.cast .U32 (j &&& 15#usize)).val = j.val % 16 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      change (j &&& 15#usize).val < 2 ^ 32; rw [hand15]; have := Nat.mod_lt j.val (by decide : 0 < 16); omega), hand15]
  have hm_shr : (U16.wrapping_shr m_u16 (UScalar.cast .U32 (j &&& 15#usize))).val = m_u16.val >>> (j.val % 16) := by
    have hm16 : j.val % 16 < 16 := Nat.mod_lt _ (by decide)
    change (m_u16.bv >>> ((UScalar.cast .U32 (j &&& 15#usize)).val % 16)).toNat = m_u16.val >>> (j.val % 16)
    rw [hcast32, Nat.mod_eq_of_lt hm16, BitVec.toNat_ushiftRight]; rfl
  have hbit_val : ((U16.wrapping_shr m_u16 (UScalar.cast .U32 (j &&& 15#usize))) &&& 1#u16).val =
      if (s2MaskNatNK (s2GroupNatNK t.val)).testBit (j.val % 16) then 1 else 0 := by
    rw [UScalar.val_and, hm_shr, hm_eq, show (1#u16).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit,
      Nat.and_comm 1, Nat.and_one_is_mod]
    cases h2 : (s2MaskNatNK (s2GroupNatNK t.val) >>> (j.val % 16)) % 2 with
    | zero => simp
    | succ k =>
      have : (s2MaskNatNK (s2GroupNatNK t.val) >>> (j.val % 16)) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hk : k = 0 := by omega
      subst hk; simp
  let u : Fin 4 := ⟨(j.val % 16) % 4, Nat.mod_lt _ (by decide)⟩
  let v : Fin 4 := ⟨(j.val % 16) / 4, by have := Nat.mod_lt j.val (by decide : 0 < 16); omega⟩
  have huv : 4 * v.val + u.val = j.val % 16 := by dsimp [u, v]; omega
  have hj_decomp : 16 * t.val + 4 * v.val + u.val = j.val := by dsimp [t, u, v]; omega
  have hmask_eq : (s2MaskNatNK (s2GroupNatNK t.val)).testBit (j.val % 16) = inactiveBoolNK j.val := by
    rw [← huv, s2_inactive_masks_nk_exact ⟨s2GroupNatNK t.val, hg_lt⟩ u v,
      ← s2_inactive_groups_nk_exact t u v, hj_decomp, ← inactiveBoolNK_matches_base ⟨j.val, hj⟩]
  have hne_iff : ((U16.wrapping_shr m_u16 (UScalar.cast .U32 (j &&& 15#usize))) &&& 1#u16 ≠ 0#u16) ↔
      inactiveBoolNK j.val = true := by
    rw [← hmask_eq]
    constructor
    · intro hne
      cases ht2 : (s2MaskNatNK (s2GroupNatNK t.val)).testBit (j.val % 16)
      · exfalso; apply hne; apply UScalar.val_eq_imp; rw [hbit_val, ht2]; rfl
      · rfl
    · intro ht2 heq
      have hv := congrArg UScalar.val heq
      rw [hbit_val, ht2] at hv; simp at hv
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw
  simp only [UScalar.ofNatCore_val_eq, bind_lift, hg_idx, bind_ok,
    eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO]
  dsimp only [g_u8] at hm_idx
  rw [hm_idx, bind_ok]
  change (if ((U16.wrapping_shr m_u16 (UScalar.cast .U32 (j &&& 15#usize))) &&& 1#u16 != 0#u16) = true
    then Result.ok Quintic.ONE else Result.ok Quintic.ZERO) = _
  cases hin : inactiveBoolNK j.val with
  | true =>
    have hne := hne_iff.mpr hin
    simp only [bne_iff_ne, ite_eq_left hne, ↓reduceIte]
  | false =>
    have heq : ¬ ((U16.wrapping_shr m_u16 (UScalar.cast .U32 (j &&& 15#usize))) &&& 1#u16 ≠ 0#u16) := by
      intro h; have := hne_iff.mp h; rw [hin] at this; cases this
    simp only [bne_iff_ne, ite_eq_right heq, Bool.false_eq_true, ↓reduceIte]

private theorem quintic_one_canon_w : CanonF Quintic.ONE := by
  unfold CanonF CanonM31 Quintic.ONE limb V2.Sound.p; decide

private theorem quintic_one_abs_w : absF Quintic.ONE = 1 := by
  unfold absF eval5 Quintic.ONE limb absM31; simp

/-- **Headline `PointWeightsF5W24.raw` refinement for `AspisV2ProverPin8`**:
matches `rawWeightFNK` on every `kind < 8` and `j < 1024`. -/
theorem point_weights_raw_nk_refines (alpha : Fin 10 → F) (zs : Fin 3 → F × F)
    (w : PointWeightsF5W24) (hw : PointWeightsInv alpha zs w)
    (kind j : Usize) (hk : kind.val < 8) (hj : j.val < 1024) :
    ∃ res : Quintic,
      AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw w kind j = Result.ok res ∧
      CanonF res ∧ absF res = rawWeightFNK alpha zs kind.val j.val := by
  by_cases hk0 : kind.val = 0
  · have hke : kind = 0#usize := UScalar.val_eq_imp _ _ hk0
    subst hke
    refine ⟨if inactiveBoolNK j.val then Quintic.ONE else Quintic.ZERO, raw_zero_nk w j hj, ?_, ?_⟩
    · cases inactiveBoolNK j.val
      · exact quintic_zero_canon
      · exact quintic_one_canon_w
    · unfold rawWeightFNK; simp only [UScalar.ofNatCore_val_eq, ↓reduceIte]
      cases inactiveBoolNK j.val
      · exact quintic_zero_abs
      · exact quintic_one_abs_w
  · rw [raw_ne_zero_eq_pin7 w kind j hk0]
    obtain ⟨res, hres, cres, ares⟩ := point_weights_raw_refines alpha zs w hw kind j hk hj
    refine ⟨res, hres, cres, ?_⟩
    unfold rawWeightFNK; rw [ite_eq_right hk0]; exact ares

/-- `rawWeightFNK` agrees with `V2Model.NK.Rank.W_NK` on every `k < 8` and `j < 1024`. -/
theorem rawWeightFNK_eq_W_NK (p : V2.ZK5.Concrete.Points) (zs : Fin 3 → F × F)
    (hzs : ∀ q : Fin 3, let t := p.t q; zs q = ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)))
    (k j : ℕ) (hk : k < 8) (hj : j < 1024) :
    rawWeightFNK p.x zs k j = W_NK p k j := by
  by_cases hk0 : k = 0
  · subst hk0; unfold rawWeightFNK W_NK; rfl
  · unfold rawWeightFNK
    rw [ite_eq_right hk0, W_NK_eq_W_of_ne_zero p k j hk0]
    -- Convert `V2.ZK5.Concrete.Points` to `V2.ZK3.Concrete.Points` (identical fields!)
    let p3 : V2.ZK3.Concrete.Points :=
      { x := p.x, t := p.t, kappa := p.kappa, alpha := p.alpha, beta := p.beta, g := p.g, node := p.node }
    have hw3 := rawWeightF_eq_concrete_W p3 zs hzs k j hk hj
    have hsame : V2.ZK3.Concrete.W p3 k j = V2.ZK5.Concrete.W p k j := by
      unfold V2.ZK3.Concrete.W V2.ZK5.Concrete.W
      simp only [hk0, ↓reduceIte, hk]
      rfl
    exact hw3.trans hsame

/-! ## 3. `PointWeightsF5W24.materialize`, `dual_raw_g`, and `inactive_sum_g` on `AspisV2ProverPin8` -/

/-- **Headline `PointWeightsF5W24.materialize` refinement for `AspisV2ProverPin8`**:
returns a 1,024-element canonical `Vec Quintic` matching `combinedWeightFNK`. -/
theorem point_weights_materialize_nk_refines (alpha : Fin 10 → F) (zs : Fin 3 → F × F)
    (w : PointWeightsF5W24) (hw : PointWeightsInv alpha zs w)
    (kappa : Quintic) (hkap : CanonF kappa) :
    ∃ out : alloc.vec.Vec Quintic,
      AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize w kappa = Result.ok out ∧
      out.val.length = 1024 ∧
      (∀ j (hj : j < out.val.length), CanonF (out.val[j]'hj)) ∧
      ∀ j (hj : j < out.val.length),
        absF (out.val[j]'hj) = combinedWeightFNK alpha zs (absF kappa) j := by
  have hloop : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024) (acc : alloc.vec.Vec Quintic)
      (hal : acc.val.length = j.val)
      (hac : ∀ idx (hidx : idx < acc.val.length), CanonF (acc.val[idx]'hidx))
      (hav : ∀ idx (hidx : idx < acc.val.length), absF (acc.val[idx]'hidx) = combinedWeightFNK alpha zs (absF kappa) idx),
      ∃ out : alloc.vec.Vec Quintic,
        AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize_loop { start := j, «end» := 1024#usize } w kappa acc = Result.ok out ∧
        out.val.length = 1024 ∧
        (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
        ∀ idx (hidx : idx < out.val.length), absF (out.val[idx]'hidx) = combinedWeightFNK alpha zs (absF kappa) idx := by
    intro rem; induction rem with
    | zero =>
      intro j hj acc hal hac hav
      have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje; refine ⟨acc, ?_, hal, hac, hav⟩
      unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize_loop; rw [loop]; dsimp only
      unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize_loop.body
      rw [range_next_eq_w, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj acc hal hac hav
      have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := range_next_lt_w j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      have hspec := core.array.from_fn.spec (T := Quintic) (F := PointWeightsF5W24.materialize.closure)
        8#usize AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
        (w, j) (fun _ st => st = (w, j))
        (fun k v => CanonF v ∧ absF v = rawWeightFNK alpha zs k j.val)
        rfl
        (fun k st hk hst => by
          subst hst
          obtain ⟨q, hq, cq, aq⟩ := point_weights_raw_nk_refines alpha zs w hw k j hk hjlt
          have hcall : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut (w, j) k =
              Result.ok (q, (w, j)) := by
            unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
            change (AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw w k j >>= fun q' => Result.ok (q', (w, j))) = _
            rw [hq]; exact bind_ok q _
          change Aeneas.Std.WP.spec (AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut (w, j) k) _
          rw [hcall]; exact (Aeneas.Std.WP.spec_ok _).mpr ⟨⟨cq, aq⟩, rfl⟩)
      obtain ⟨parts, hparts_ok, hparts_inv⟩ := spec_elim_w hspec
      obtain ⟨q, hq_ok, cq, aq⟩ := kappa_sum_f_refines kappa hkap parts (fun k => (hparts_inv k.val (by rw [parts.property]; exact k.isLt)).1)
      have aq_comb : absF q = combinedWeightFNK alpha zs (absF kappa) j.val := by
        rw [aq]; unfold combinedWeightFNK; apply Finset.sum_congr rfl; intro k _
        rw [(hparts_inv k.val (by rw [parts.property]; exact k.isLt)).2]
      obtain ⟨acc1, hpush, hacc1_v⟩ := vec_push_w acc q (by omega)
      have hacc1_len : acc1.val.length = j1.val := by rw [hacc1_v, List.length_append, List.length_singleton, hal]; rfl
      obtain ⟨out, hrest, hol, hoc, hov⟩ := ih j1 (by change j.val + 1 + rem = 1024; omega) acc1 hacc1_len
        (fun idx hidx => by
          by_cases hlt' : idx < acc.val.length
          · have : acc1.val[idx]'hidx = acc.val[idx]'hlt' := by simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hac idx hlt'
          · have heq : idx = acc.val.length := by rw [hacc1_len] at hidx; change idx < j.val + 1 at hidx; omega
            have : acc1.val[idx]'hidx = q := by simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this]; exact cq)
        (fun idx hidx => by
          by_cases hlt' : idx < acc.val.length
          · have : acc1.val[idx]'hidx = acc.val[idx]'hlt' := by simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hav idx hlt'
          · have heq : idx = acc.val.length := by rw [hacc1_len] at hidx; change idx < j.val + 1 at hidx; omega
            have : acc1.val[idx]'hidx = q := by simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this, aq_comb, heq, hal])
      refine ⟨out, ?_, hol, hoc, hov⟩
      have hbody : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize_loop.body w kappa { start := j, «end» := 1024#usize } acc =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, acc1)) := by
        unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hparts_ok, bind_ok, eq_f5w24_weights_kappa_sum_f, hq_ok, bind_ok, hpush, bind_ok]
      unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨out, hout, hol, hoc, hov⟩ := hloop 1024 0#usize (by decide)
    (alloc.vec.Vec.with_capacity Quintic 1024#usize) (by simp [alloc.vec.Vec.with_capacity])
    (fun _ h => by simp [alloc.vec.Vec.with_capacity] at h) (fun _ h => by simp [alloc.vec.Vec.with_capacity] at h)
  refine ⟨out, ?_, hol, hoc, hov⟩
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.materialize; dsimp only; exact hout

/-- **Headline `PointWeightsF5W24.dual_raw_g` refinement for `AspisV2ProverPin8`**:
matches `dualRawWeightGNK`. -/
theorem point_weights_dual_raw_g_nk_refines (alpha : Fin 10 → F) (zs : Fin 3 → F × F)
    (w : PointWeightsF5W24) (hw : PointWeightsInv alpha zs w)
    (kind j : Usize) (hk : kind.val < 8) (hj : j.val < 64)
    (fold : Array Decic 2#usize)
    (hf0 : CanonG (fold.val[0]'(by rw [fold.property]; decide)))
    (hf1 : CanonG (fold.val[1]'(by rw [fold.property]; decide))) :
    let a0 := absG (fold.val[0]'(by rw [fold.property]; decide))
    let a1 := absG (fold.val[1]'(by rw [fold.property]; decide))
    ∃ res : Decic,
      AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.dual_raw_g w kind j fold = Result.ok res ∧
      CanonG res ∧ absG res = dualRawWeightGNK alpha zs kind.val j.val a0 a1 := by
  dsimp only
  let a0 := absG (fold.val[0]'(by rw [fold.property]; decide))
  let a1 := absG (fold.val[1]'(by rw [fold.property]; decide))
  have hg0 := arr_idx_w fold 0#usize (by rw [fold.property]; decide)
  have hg1 := arr_idx_w fold 1#usize (by rw [fold.property]; decide)
  obtain ⟨pa, hpa_ok, cpa, apa⟩ := powers_g_4_refines _ hf0
  obtain ⟨pb, hpb_ok, cpb, apb⟩ := powers_g_4_refines _ hf1
  have hperm_val : ∀ (k : ℕ) (hk4 : k < 4),
      (AspisV2Prover.weights.PERM.val[k]'(by rw [AspisV2Prover.weights.PERM.property]; exact hk4)).val = permVal k := by
    have hall : ∀ k : Fin 4,
        (AspisV2Prover.weights.PERM.val[k.val]'(by rw [AspisV2Prover.weights.PERM.property]; exact k.isLt)).val = permVal k.val := by
      unfold AspisV2Prover.weights.PERM permVal; decide
    intro k hk4; exact hall ⟨k, hk4⟩
  have hloop : ∀ (rem : ℕ) (s : Usize) (_ : s.val + rem = 16) (acc : Decic) (hacc : CanonG acc),
      ∃ out : Decic,
        AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.dual_raw_g_loop w kind j pa pb acc s = Result.ok out ∧
        CanonG out ∧
        absG out = absG acc + ∑ d ∈ Finset.range rem,
          if hlt : s.val + d < 16 then
            a0 ^ permVal ((s.val + d) % 4) * a1 ^ permVal ((s.val + d) / 4) *
              algebraMap F G (rawWeightFNK alpha zs kind.val (16 * j.val + (s.val + d)))
          else 0 := by
    intro rem; induction rem with
    | zero =>
      intro s hs acc hacc
      have hge : ¬ (s < 16#usize) := by change ¬ s.val < 16; omega
      refine ⟨acc, ?_, hacc, by simp⟩
      unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.dual_raw_g_loop; rw [loop]
      simp only [AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.dual_raw_g_loop.body, hge, ↓reduceIte, bind_ok]
    | succ rem ih =>
      intro s hs acc hacc
      have hslt : s.val < 16 := by omega
      let r4 : Usize := UScalar.ofNatCore (s.val % 4) (usize_lt_pow_w _ (by omega))
      let q4 : Usize := UScalar.ofNatCore (s.val / 4) (usize_lt_pow_w _ (by omega))
      have hr4 : s % 4#usize = Result.ok r4 := usize_rem_eq_w s 4#usize r4 (by decide) rfl
      have hq4 : s / 4#usize = Result.ok q4 := usize_div_eq_w s 4#usize q4 (by decide) rfl
      have hgp0 := arr_idx_w AspisV2Prover.weights.PERM r4 (by rw [AspisV2Prover.weights.PERM.property]; change s.val % 4 < 4; omega)
      have hgp1 := arr_idx_w AspisV2Prover.weights.PERM q4 (by rw [AspisV2Prover.weights.PERM.property]; change s.val / 4 < 4; omega)
      let p0 := AspisV2Prover.weights.PERM.val[r4.val]'(by rw [AspisV2Prover.weights.PERM.property]; change s.val % 4 < 4; omega)
      let p1 := AspisV2Prover.weights.PERM.val[q4.val]'(by rw [AspisV2Prover.weights.PERM.property]; change s.val / 4 < 4; omega)
      have hp0_v : p0.val = permVal (s.val % 4) := hperm_val (s.val % 4) (by omega)
      have hp1_v : p1.val = permVal (s.val / 4) := hperm_val (s.val / 4) (by omega)
      have hp0_lt : p0.val < 4 := by rw [hp0_v]; unfold permVal; omega
      have hp1_lt : p1.val < 4 := by rw [hp1_v]; unfold permVal; omega
      have hga := arr_idx_w pa p0 (by rw [pa.property]; exact hp0_lt)
      have hgb := arr_idx_w pb p1 (by rw [pb.property]; exact hp1_lt)
      obtain ⟨ab, hab_ok, cab, aab⟩ := g_mul _ _ (cpa ⟨p0.val, hp0_lt⟩) (cpb ⟨p1.val, hp1_lt⟩)
      let i5 := Usize.wrapping_add (Usize.wrapping_mul 16#usize j) s
      have hi5 : i5.val = 16 * j.val + s.val := by
        unfold i5
        have hm : (Usize.wrapping_mul 16#usize j).val = 16 * j.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change 16 * j.val ≤ 2 ^ 30; omega))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      obtain ⟨rq, hrq_ok, crq, arq⟩ := point_weights_raw_nk_refines alpha zs w hw kind i5 hk (by omega)
      obtain ⟨d2, hd2_ok, cd2, ad2⟩ := g_mul_f ab rq cab crq
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := g_add acc d2 hacc cd2
      let s1 := Usize.wrapping_add s 1#usize
      have hs1 : s1.val = s.val + 1 := by
        unfold s1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change s.val + 1 ≤ 2 ^ 30; omega))
      obtain ⟨out, hrest, cout, aout⟩ := ih s1 (by omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.dual_raw_g_loop.body w kind j pa pb acc s =
            Result.ok (ControlFlow.cont (acc1, s1)) := by
          unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.dual_raw_g_loop.body
          rw [ite_eq_left (show s < 16#usize from hslt), hr4, bind_ok,
            eq_weights_PERM, hgp0, bind_ok]
          dsimp only [p0] at hga hab_ok; rw [hga, bind_ok, hq4, bind_ok, hgp1, bind_ok]
          dsimp only [p1] at hgb hab_ok
          rw [hgb, bind_ok, eq_aspis_core_field_decic_Decic_mul, hab_ok, bind_ok, bind_lift, bind_lift]
          dsimp only [i5] at hrq_ok
          rw [hrq_ok, bind_ok, eq_aspis_core_field_decic_Decic_mul_f, hd2_ok, bind_ok,
            eq_aspis_core_field_decic_Decic_add, hacc1, bind_ok, bind_lift]
        unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.dual_raw_g_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, ad2, aab, apa ⟨p0.val, hp0_lt⟩, apb ⟨p1.val, hp1_lt⟩, arq, hi5]
        simp only [hp0_v, hp1_v]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [dite_eq_left (by omega : s.val + 0 < 16), Nat.add_zero]
        have hrest_eq : ∑ d ∈ Finset.range rem,
              (if hlt : s1.val + d < 16 then
                a0 ^ permVal ((s1.val + d) % 4) * a1 ^ permVal ((s1.val + d) / 4) *
                  algebraMap F G (rawWeightFNK alpha zs kind.val (16 * j.val + (s1.val + d))) else 0) =
            ∑ d ∈ Finset.range rem,
              (if hlt : s.val + (d + 1) < 16 then
                a0 ^ permVal ((s.val + (d + 1)) % 4) * a1 ^ permVal ((s.val + (d + 1)) / 4) *
                  algebraMap F G (rawWeightFNK alpha zs kind.val (16 * j.val + (s.val + (d + 1)))) else 0) := by
          apply Finset.sum_congr rfl; intro d _; simp only [hs1, show s.val + 1 + d = s.val + (d + 1) by omega]
        rw [hrest_eq]; ring
  have hqtr_c : CanonM31 AspisV2Prover.weights.QUARTER := by
    unfold CanonM31 AspisV2Prover.weights.QUARTER V2.Sound.p; decide
  have hqtr_g : algebraMap M G (absM31 AspisV2Prover.weights.QUARTER) = (4⁻¹ : G) := by
    have h4 : (4 : G) * algebraMap M G (absM31 AspisV2Prover.weights.QUARTER) = 1 := by
      have hm : (4 : M) * absM31 AspisV2Prover.weights.QUARTER = 1 := by
        unfold absM31 AspisV2Prover.weights.QUARTER; decide
      calc (4 : G) * algebraMap M G (absM31 AspisV2Prover.weights.QUARTER)
          = algebraMap M G ((4 : M) * absM31 AspisV2Prover.weights.QUARTER) := by rw [map_mul, map_ofNat]
        _ = 1 := by rw [hm, map_one]
    exact eq_inv_of_mul_eq_one_right h4
  obtain ⟨sum, hsum_ok, csum, asum⟩ := hloop 16 0#usize (by decide) Decic.ZERO g_zero_canon
  obtain ⟨m, hm_ok, cm, am⟩ := m31_mul_refines AspisV2Prover.weights.QUARTER AspisV2Prover.weights.QUARTER hqtr_c hqtr_c
  obtain ⟨res, hres_ok, cres, ares⟩ := g_mul_m31 sum m csum cm
  have hres_pin9 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_m31 sum m = Result.ok res := by
    have hcanonF : ∀ (q : AspisV2Prover.aspis_core.field.quintic.Quintic), CanonF q → ∀ k < 5, (q.val[k]?.getD 0#u32).val < 2147483647 := by
      intro q cq k hk
      rcases k with _ | _ | _ | _ | _ | k
      · exact cq.1
      · exact cq.2.1
      · exact cq.2.2.1
      · exact cq.2.2.2.1
      · exact cq.2.2.2.2
      · omega
    have hm_lt : m.val < 2147483647 := cm
    have h0 : ∀ k < 5, (sum.lo.val[k]?.getD 0#u32).val * m.val < 2147483647 * 2147483648 := by
      intro k hk
      calc (sum.lo.val[k]?.getD 0#u32).val * m.val
          ≤ 2147483647 * 2147483647 := Nat.mul_le_mul (Nat.le_of_lt (hcanonF sum.lo csum.1 k hk)) (Nat.le_of_lt hm_lt)
        _ < 2147483647 * 2147483648 := by decide
    have h1 : ∀ k < 5, (sum.hi.val[k]?.getD 0#u32).val * m.val < 2147483647 * 2147483648 := by
      intro k hk
      calc (sum.hi.val[k]?.getD 0#u32).val * m.val
          ≤ 2147483647 * 2147483647 := Nat.mul_le_mul (Nat.le_of_lt (hcanonF sum.hi csum.2 k hk)) (Nat.le_of_lt hm_lt)
        _ < 2147483647 * 2147483648 := by decide
    rw [V2.NKWallet.Arith.Pin9ProverArith.Decic_mul_m31_eq_of_lt sum m h0 h1]
    exact hres_ok
  refine ⟨res, ?_, cres, ?_⟩
  · unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.dual_raw_g
    rw [eq_f5w24_weights_powers_g, eq_aspis_core_field_decic_Decic_ZERO,
      eq_weights_QUARTER, eq_aspis_core_field_M31_mul]
    have hpa' : AspisV2Prover.f5w24_weights.powers_g 4#usize (fold.val[(0#usize).val]'(by rw [fold.property]; decide)) = Result.ok pa := hpa_ok
    have hpb' : AspisV2Prover.f5w24_weights.powers_g 4#usize (fold.val[(1#usize).val]'(by rw [fold.property]; decide)) = Result.ok pb := hpb_ok
    rw [hg0, bind_ok, hpa', bind_ok, hg1, bind_ok, hpb', bind_ok, hsum_ok, bind_ok, hm_ok, bind_ok, hres_pin9]
  · rw [ares, am, map_mul, map_mul, ← IsScalarTower.algebraMap_apply M F G, hqtr_g, asum, g_zero_abs, zero_add,
      dualRawWeightGNK, ← Fin.sum_univ_eq_sum_range]
    have h16 : (4⁻¹ : G) * (4⁻¹ : G) = (1 / 16 : G) := by rw [← mul_inv]; norm_num
    rw [h16, mul_comm]
    refine congrArg (fun t => (1 / 16 : G) * t) (Finset.sum_congr rfl fun s _ => ?_)
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add, s.isLt, ↓reduceDIte]; rfl

/-- **Headline `inactive_sum_g` refinement for `AspisV2ProverPin8`**:
sums `q[j]` over all `809` indices `j < 1024` with `inactiveBoolNK j = true`. -/
theorem inactive_sum_g_nk_refines (alpha : Fin 10 → F) (zs : Fin 3 → F × F)
    (w : PointWeightsF5W24) (hw : PointWeightsInv alpha zs w)
    (q : Slice Decic) (hq_len : q.val.length = 1024)
    (hq : ∀ j : Fin 1024, CanonG (q.val[j.val]'(by rw [hq_len]; exact j.isLt))) :
    ∃ res : Decic,
      AspisV2ProverPin8.f5w24_prover.inactive_sum_g w q = Result.ok res ∧
      CanonG res ∧
      absG res = ∑ j : Fin 1024, if inactiveBoolNK j.val then absG (q.val[j.val]'(by rw [hq_len]; exact j.isLt)) else 0 := by
  have hloop : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024) (acc : Decic) (hacc : CanonG acc),
      ∃ out : Decic,
        AspisV2ProverPin8.f5w24_prover.inactive_sum_g_loop { start := j, «end» := 1024#usize } w q acc = Result.ok out ∧
        CanonG out ∧
        absG out = absG acc + ∑ d ∈ Finset.range rem,
          if hlt : j.val + d < 1024 then
            if inactiveBoolNK (j.val + d) then absG (q.val[j.val + d]'(by rw [hq_len]; exact hlt)) else 0
          else 0 := by
    intro rem; induction rem with
    | zero =>
      intro j hj acc hacc
      have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje; refine ⟨acc, ?_, hacc, by simp⟩
      unfold AspisV2ProverPin8.f5w24_prover.inactive_sum_g_loop; rw [loop]; dsimp only
      unfold AspisV2ProverPin8.f5w24_prover.inactive_sum_g_loop.body
      rw [range_next_eq_w, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj acc hacc
      have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := range_next_lt_w j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      obtain ⟨w0, hw0_ok, cw0, aw0⟩ := point_weights_raw_nk_refines alpha zs w hw 0#usize j (by decide) hjlt
      have hne_ok : core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic w0 Quintic.ZERO =
          Result.ok (inactiveBoolNK j.val) := by
        unfold core.cmp.PartialEq.ne.trait_default
        change (Quintic.Insts.CoreCmpPartialEqQuintic.eq w0 Quintic.ZERO >>= fun b => Result.ok (!b)) = _
        rw [quintic_eq_refines w0 Quintic.ZERO cw0 quintic_zero_canon]; simp only [aw0, quintic_zero_abs]
        unfold rawWeightFNK; simp only [UScalar.ofNatCore_val_eq, ↓reduceIte]
        cases inactiveBoolNK j.val
        · simp
        · simp [one_ne_zero]
      have hstep : ∃ acc1 : Decic,
          (if inactiveBoolNK j.val then do let d ← Slice.index_usize q j; Decic.add acc d else Result.ok acc) = Result.ok acc1 ∧
          CanonG acc1 ∧
          absG acc1 = absG acc + if inactiveBoolNK j.val then absG (q.val[j.val]'(by rw [hq_len]; exact hjlt)) else 0 := by
        cases hbit : inactiveBoolNK j.val with
        | false => exact ⟨acc, rfl, hacc, by simp⟩
        | true =>
          have hgq := sl_idx_w q j (by rw [hq_len]; exact hjlt)
          obtain ⟨acc1, hadd, cacc1, aacc1⟩ := g_add acc (q.val[j.val]'(by rw [hq_len]; exact hjlt)) hacc (hq ⟨j.val, hjlt⟩)
          exact ⟨acc1, by simp only [↓reduceIte]; rw [hgq, bind_ok, hadd], cacc1, by simp [aacc1]⟩
      obtain ⟨acc1, hstep_ok, cacc1, aacc1⟩ := hstep
      obtain ⟨out, hrest, cout, aout⟩ := ih j1 (by change j.val + 1 + rem = 1024; omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : AspisV2ProverPin8.f5w24_prover.inactive_sum_g_loop.body w q { start := j, «end» := 1024#usize } acc =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, acc1)) := by
          unfold AspisV2ProverPin8.f5w24_prover.inactive_sum_g_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hw0_ok, bind_ok, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic,
            eq_aspis_core_field_quintic_Quintic_ZERO, hne_ok, bind_ok,
            eq_aspis_core_field_decic_Decic_add]
          cases hbit : inactiveBoolNK j.val with
          | false =>
            simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hstep_ok ⊢
            have := Result.ok_injective hstep_ok; subst this; rfl
          | true =>
            simp only [hbit, ↓reduceIte] at hstep_ok ⊢
            rw [← Std.bind_assoc, hstep_ok, bind_ok]
        unfold AspisV2ProverPin8.f5w24_prover.inactive_sum_g_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [dite_eq_left (by omega : j.val + 0 < 1024)]
        have hzero_term : (if inactiveBoolNK (j.val + 0) = true then absG (q.val[j.val + 0]'(by rw [hq_len]; omega)) else 0) =
            (if inactiveBoolNK j.val = true then absG (q.val[j.val]'(by rw [hq_len]; exact hjlt)) else 0) := by
          simp only [Nat.add_zero]
        have hrest_eq : ∑ d ∈ Finset.range rem,
              (if hlt : j1.val + d < 1024 then
                if inactiveBoolNK (j1.val + d) then absG (q.val[j1.val + d]'(by rw [hq_len]; exact hlt)) else 0 else 0) =
            ∑ d ∈ Finset.range rem,
              (if hlt : j.val + (d + 1) < 1024 then
                if inactiveBoolNK (j.val + (d + 1)) then absG (q.val[j.val + (d + 1)]'(by rw [hq_len]; exact hlt)) else 0 else 0) := by
          apply Finset.sum_congr rfl; intro d _
          have heq : j1.val + d = j.val + (d + 1) := by change j.val + 1 + d = j.val + (d + 1); omega
          simp only [heq]
        rw [hzero_term, hrest_eq]; ring
  obtain ⟨res, hres, cres, ares⟩ := hloop 1024 0#usize (by decide) Decic.ZERO g_zero_canon
  refine ⟨res, ?_, cres, ?_⟩
  · unfold AspisV2ProverPin8.f5w24_prover.inactive_sum_g
    rw [eq_aspis_core_field_decic_Decic_ZERO]
    exact hres
  · rw [ares, g_zero_abs, zero_add, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add, j.isLt, ↓reduceDIte]

#print axioms point_weights_raw_nk_refines
#print axioms rawWeightFNK_eq_W_NK
#print axioms point_weights_materialize_nk_refines
#print axioms point_weights_dual_raw_g_nk_refines
#print axioms inactive_sum_g_nk_refines

end V2.NKWallet.Arith
