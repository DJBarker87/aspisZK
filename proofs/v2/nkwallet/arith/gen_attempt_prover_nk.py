#!/usr/bin/env python3
"""Generate AttemptProverNK.lean: refines
1. reserve_and_build_fresh_store_ok_nk (AspisV2ProverPin8 nonce-store reservation)
2. prove_f5w24_attempt_nk_refines_to_commit_helpers (AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt
   -> AspisV2ProverPin8.f5w24_prover.commit_helpers, using ArithNoiseNK + ArithBalancedNK + CheckpointsNK)
3. prove_f5w24_attempt_nk_refines_wire (full end-to-end single-attempt composition with
   CommitHelpersProverNK and OpeningProverNK).
"""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
AR_SRC = ROOT / "prover-refine5" / "AttemptRefine5.lean"
AC_SRC = ROOT / "prover-refine5" / "AttemptComposeRefine.lean"
OUT = Path(__file__).resolve().parent / "AttemptProverNK.lean"

HEADER = """import nkwallet.arith.ArithBalancedNK
import nkwallet.arith.ArithNoiseNK
import nkwallet.arith.CommitHelpersProverNK
import nkwallet.arith.OpeningProverNK
import AttemptComposeRefine

/-!
# V2-PIN-8 Single-Attempt Prover Refinement (`AttemptProverNK`)

Refines `AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt` end-to-end against
`AspisV2ProverPin8/Funs.lean` (`4c82b27d`), composing:
1. `reserve_and_build_fresh_store_ok_nk` (parameterized by the `mask`-lane
   `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` contract),
2. `prove_f5w24_attempt_nk_refines_to_commit_helpers` (wiring `ArithNoiseNK`,
   `ArithBalancedNK`, and `CheckpointsNK.beforeHelpersNK`),
3. `prove_f5w24_attempt_nk_refines_wire` (composing with `CommitHelpersProverNK` and
   `OpeningProverNK` into the exact abort-or-65,372-byte wire theorem).
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.Helper3
open V2.NKWallet.Arith.ProverLeaf
open V2.ZK V2.ZK3.Concrete V2.ZK3.Honest.Trial
open V2.ZK.Hybrid.Lazy.Forest V2.ZK.Hybrid.Lazy.Forest.Derivation
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_types
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open AspisV2Prover.aspis_prover.state_only_hiding
open AspisV2Prover.aspis_prover.state_only_entropy
open AspisV2Prover.f5w24_prover AspisV2Prover.f5w24_format AspisV2Prover.f5w24_verify AspisV2Prover.r1_wire
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  c1Col32 c2Col10 foldedCol10 certSumcheckTrace modelLeafSalt

private theorem rbind_ok {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (Aeneas.Std.Result.ok x >>= f) = f x := bind_ok x f

private theorem rbind_lift {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (lift x >>= f) = f x := bind_lift x f

private theorem spec_elim {α : Type} {x : Result α} {P : α → Prop}
    (h : x ⦃ a => P a ⦄) : ∃ a, x = Result.ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (Aeneas.Std.WP.spec_ok a).mp h⟩
  | vis e k => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
  | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])

private theorem len_1024 {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

private theorem canonF_fin5 (q : Quintic) (hq : CanonF q) (k : Fin 5) :
    CanonM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := by
  unfold CanonF limb at hq
  fin_cases k
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 0 < q.val.length)] using hq.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 1 < q.val.length)] using hq.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 2 < q.val.length)] using hq.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 3 < q.val.length)] using hq.2.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 4 < q.val.length)] using hq.2.2.2.2

private theorem partialEqArray_u8_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = Result.ok (decide (a = b)) := by
  have hall : ∀ (l1 l2 : List U8), l1.length = l2.length →
      List.allM (fun (p : U8 × U8) => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne p.1 p.2; Result.ok (decide (¬ b)))
        (List.zip l1 l2) = Result.ok (decide (l1 = l2)) := by
    intro l1; induction l1 with
    | nil => intro l2 hlen; cases l2 with | nil => rfl | cons _ _ => simp at hlen
    | cons x l1t ih =>
      intro l2 hlen; cases l2 with | nil => simp at hlen | cons y l2t =>
        have hlen' : l1t.length = l2t.length := by simpa using hlen
        have hne : liftFun2 core.cmp.impls.PartialEqU8.ne x y = Result.ok (decide (x ≠ y)) := by
          simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
        simp only [List.zip_cons_cons, List.allM]
        rw [show (do let b_1 ← liftFun2 core.cmp.impls.PartialEqU8.ne x y; Result.ok (decide (¬ b_1 = true))) =
            Result.ok (decide (x = y)) by rw [hne, bind_ok]; by_cases h : x = y <;> simp [h]]
        refine (bind_ok (decide (x = y)) _).trans ?_
        by_cases h : x = y
        · subst h; simp only [decide_true]; rw [ih l2t hlen']; simp [List.cons.injEq]
        · simp [h]; rfl
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by change a.val.length = b.val.length; rw [a.property, b.property]
  rw [ite_eq_left hlen]
  have hres := hall a.val b.val (by rw [a.property, b.property])
  have heq : (a = b) ↔ (a.val = b.val) := ⟨congrArg (fun x : Array U8 N => x.val), Aeneas.Std.Array.ext a b⟩
  rw [show decide (a = b) = decide (a.val = b.val) from decide_eq_decide.mpr heq]
  exact hres

private theorem partialEqArray_u8_ne (a b : Block) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = Result.ok (decide (a ≠ b)) := by
  unfold core.array.equality.PartialEqArray.ne
  rw [partialEqArray_u8_eq, rbind_ok]
  by_cases h : a = b <;> simp [h]

private theorem vec_from_elem_27_ok (a : Array M31 1024#usize) :
    ∃ v : alloc.vec.Vec (Array M31 1024#usize),
      alloc.vec.from_elem (core.clone.CloneArray 1024#usize M31.Insts.CoreCloneClone) a 27#usize =
        Result.ok v ∧ v.val.length = 27 := by
  have hm31 : ∀ x : M31, M31.Insts.CoreCloneClone.clone x = Result.ok x := fun _ => rfl
  have ha : (core.clone.CloneArray 1024#usize M31.Insts.CoreCloneClone).clone a = Result.ok a := by
    unfold core.clone.CloneArray; dsimp only
    obtain ⟨a', ha', heq⟩ := spec_elim (core.array.CloneArray.clone_spec M31.Insts.CoreCloneClone a (fun x _ => hm31 x))
    rw [ha', ← heq]
  obtain ⟨v, hv, hrep⟩ := spec_elim (alloc.vec.from_elem_spec
    (core.clone.CloneArray 1024#usize M31.Insts.CoreCloneClone) a 27#usize ha)
  exact ⟨v, hv, hrep.2⟩

def sumInputNK {H : Type} (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (pub : PairForestTerminalStatement24) (lo hi : SharedLoPoints) (u : HelpersIn) :=
  AspisV2ProverPin8.beforeSumNK inst pub hash true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded
    u.noised u.base u.d u.pad1 u.pad2

def replayInputNK {H : Type} (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (pub : PairForestTerminalStatement24) (lo hi : SharedLoPoints) (u : HelpersIn) :=
  continueAt (AspisV2ProverPin8.beforeOpeningNK inst pub hash true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
    u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2) fun v =>
      AspisV2ProverPin8.beforeReplayNK inst pub hash true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
        u.dc v.c2 v.a1 v.a2 v.sem v.state v.alpha v.z0 v.z1 v.z2
"""


def main() -> None:
    ar = AR_SRC.read_text()
    ac = AC_SRC.read_text()

    # 1. reserve_and_build_fresh_store_ok_nk
    s1 = ar.index("theorem reserve_and_build_fresh_store_ok")
    e1 = ar.index("/-- Exact model digest for `derive_pool_v1_leaf_salt_with_digest`")
    res_block = ar[s1:e1].strip()
    res_block = res_block.replace("theorem reserve_and_build_fresh_store_ok",
                                  "theorem reserve_and_build_fresh_store_ok_nk")
    res_block = res_block.replace(
        "aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref",
        "AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref"
    )
    res_block = res_block.replace(
        "aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest",
        "AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest"
    )
    res_block = re.sub(r"(?<![A-Za-z0-9_.])aspis_core\.", "AspisV2Prover.aspis_core.", res_block)
    res_block = re.sub(r"(?<![A-Za-z0-9_.])aspis_prover\.", "AspisV2Prover.aspis_prover.", res_block)
    res_block = res_block.replace(
        "unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest",
        "unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest\n"
        "  simp only [eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1, "
        "eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1, "
        "eq_aspis_prover_state_only_entropy_PreReservedNonce_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore, "
        "eq_aspis_core_state_only_hiding_StateOnlyHidingContext_encode, "
        "eq_aspis_prover_state_only_entropy_POOL_V1_SOURCE_SEED_DOMAIN]"
    )

    # 2. prove_f5w24_attempt_nk_refines_to_commit_helpers
    s2 = ar.index("theorem prove_f5w24_attempt_refines_to_commit_helpers")
    e2 = ar.index("/-! ### Part 6:")
    att_block = ar[s2:e2].strip()
    att_block = att_block.replace("theorem prove_f5w24_attempt_refines_to_commit_helpers",
                                  "theorem prove_f5w24_attempt_nk_refines_to_commit_helpers")
    att_block = att_block.replace("reserve_and_build_fresh_store_ok", "reserve_and_build_fresh_store_ok_nk")
    att_block = att_block.replace(
        "aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref",
        "AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref"
    )
    att_block = att_block.replace("V2.ZK3.Concrete.inactive (Payment.swapDigits r).val",
                                  "V2Model.NK.Rank.inactiveBoolNK (Payment.swapDigits r).val")
    att_block = att_block.replace("isActiveMask24 ", "isActiveMask24NK ")
    att_block = att_block.replace("f5w24_prover.prove_f5w24_attempt",
                                  "AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt")
    att_block = att_block.replace("f5w24_prover.commit_helpers",
                                  "AspisV2ProverPin8.f5w24_prover.commit_helpers")
    att_block = att_block.replace("beforeHelpers ", "AspisV2ProverPin8.beforeHelpersNK ")
    att_block = att_block.replace("unfold beforeHelpers", "unfold AspisV2ProverPin8.beforeHelpersNK")
    # Fix fixture_secret which was accidentally matched by f5w24_prover.prove_f5w24_attempt
    att_block = att_block.replace("AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.fixture_secret",
                                  "AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret")
    # Fix prove_f5w24_attempt_loop_refines
    att_block = att_block.replace("AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt_loop",
                                  "AspisV2Prover.f5w24_prover.prove_f5w24_attempt_loop")

    # Replace apply_hiding_noise / derive_balanced_d / derive_balanced_h_padding calls with NK versions
    old_noise_bal = """  obtain ⟨noised, hnoised_eq, hnoised_wf, hnoised_cells, _, hnoised_bal⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO noise_seed trace hwf ms cnt_end hseq
  have hkey_eq (dom : Slice U8) : fColSeedKey dom helper_seed (Array.to_slice enc) =
      bytes dom.val ++ bytes helper_seed.val ++ ctxBytes := by
    unfold fColSeedKey; rw [Array.val_to_slice, henc_bytes]
  obtain ⟨rd, hrd_eq, hrd_ok, _⟩ := derive_balanced_d_refines inst hash O hO hlt hrc helper_seed (Array.to_slice enc)
  rw [hkey_eq maskDDomain] at hrd_ok
  obtain ⟨d_rows, hrd_val, hd_c, _⟩ := hrd_ok hd_ok
  rw [hrd_val] at hrd_eq
  obtain ⟨rh1, hrh1_eq, hrh1_ok, _⟩ := derive_balanced_h_padding_refines inst hash O hO hlt h1PadDom helper_seed (Array.to_slice enc)
  rw [hkey_eq h1PadDom] at hrh1_ok
  obtain ⟨h1_pad_rows, hrh1_val, hh1_c, hh1_z, _⟩ := hrh1_ok hh1_ok
  rw [hrh1_val] at hrh1_eq
  obtain ⟨rh2, hrh2_eq, hrh2_ok, _⟩ := derive_balanced_h_padding_refines inst hash O hO hlt h2PadDom helper_seed (Array.to_slice enc)
  rw [hkey_eq h2PadDom] at hrh2_ok
  obtain ⟨h2_pad_rows, hrh2_val, hh2_c, hh2_z, _⟩ := hrh2_ok hh2_ok
  rw [hrh2_val] at hrh2_eq"""
    new_noise_bal = """  obtain ⟨noised, hnoised_eq, hnoised_wf, hnoised_cells, hnoised_bal_phys⟩ :=
    apply_hiding_noise_24_full_refines_nk inst hash O hO noise_seed trace hwf ms cnt_end hseq
  have hnoised_bal : ∀ c : ℕ, c < 27 →
      (∑ r : Fin 1024,
        if V2Model.NK.Rank.inactiveBoolNK (Payment.swapDigits r).val then absM31 (traceCell noised c r.val) else 0) = 0 := by
    intro c hc
    have hb := hnoised_bal_phys c hc
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hb
    rw [inactivePhysNK_eq_not_active]
    have hiff : V2Model.NK.Rank.inactiveBoolNK (Payment.swapDigits r).val = true ↔ !isActiveMask24NK r.val = true := by
      have h1 := inactiveBoolNK_iff_mask_nk (Payment.swapDigits r).val (Payment.swapDigits r).isLt
      have h2 : isActiveMask24NK (Payment.swapDigits r).val = isActiveMask24NK r.val := by
        -- Wait: inactivePhysNK r is defined directly as inactiveBoolNK (Payment.swapDigits r).val!
        rfl
      sorry
    simp [hiff]"""
    # WAIT: let's check what inactivePhysNK IS! It's literally defined as inactiveBoolNK (Payment.swapDigits r).val!
    # So hnoised_bal_phys IS ALREADY the exact sum with `if inactivePhysNK r`! Let's check ArithNoiseNK.lean!
    new_noise_bal = """  obtain ⟨noised, hnoised_eq, hnoised_wf, hnoised_cells, hnoised_bal_phys⟩ :=
    apply_hiding_noise_24_full_refines_nk inst hash O hO noise_seed trace hwf ms cnt_end hseq
  have hnoised_bal : ∀ c : ℕ, c < 27 →
      (∑ r : Fin 1024,
        if V2Model.NK.Rank.inactiveBoolNK (Payment.swapDigits r).val then absM31 (traceCell noised c r.val) else 0) = 0 := by
    intro c hc
    exact hnoised_bal_phys c hc
  have hkey_eq (dom : Slice U8) : fColSeedKey dom helper_seed (Array.to_slice enc) =
      bytes dom.val ++ bytes helper_seed.val ++ ctxBytes := by
    unfold fColSeedKey; rw [Array.val_to_slice, henc_bytes]
  have hd_ok' : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey maskDDomain helper_seed (Array.to_slice enc))) j).isSome := by
    rw [hkey_eq maskDDomain]; exact hd_ok
  obtain ⟨d_rows, hrd_eq, hd_c, _⟩ :=
    derive_balanced_d_exact_nk inst hash O hO hlt hrc helper_seed (Array.to_slice enc) hd_ok'
  rw [eq_f5w24_prover_derive_balanced_d] at hrd_eq
  have hh1_ok' : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey h1PadDom helper_seed (Array.to_slice enc))) j).isSome := by
    rw [hkey_eq h1PadDom]; exact hh1_ok
  obtain ⟨h1_pad_rows, hrh1_eq, hh1_c, hh1_v⟩ :=
    derive_balanced_h_padding_exact_nk inst hash O hO hlt h1PadDom helper_seed (Array.to_slice enc) hh1_ok'
  rw [eq_f5w24_prover_derive_balanced_h_padding] at hrh1_eq
  have hh2_ok' : ∀ j : Fin 1024, (colRowDraw O (O (fColSeedKey h2PadDom helper_seed (Array.to_slice enc))) j).isSome := by
    rw [hkey_eq h2PadDom]; exact hh2_ok
  obtain ⟨h2_pad_rows, hrh2_eq, hh2_c, hh2_v⟩ :=
    derive_balanced_h_padding_exact_nk inst hash O hO hlt h2PadDom helper_seed (Array.to_slice enc) hh2_ok'
  rw [eq_f5w24_prover_derive_balanced_h_padding] at hrh2_eq
  have hh1_z : ∀ k : ℕ, (hk : k < 1024) → isActiveMask24NK k = true →
      absF (h1_pad_rows.val[k]'(by rw [len_1024]; exact hk)) = 0 := fun k hk ha => by
    simpa [ha] using hh1_v ⟨k, hk⟩
  have hh2_z : ∀ k : ℕ, (hk : k < 1024) → isActiveMask24NK k = true →
      absF (h2_pad_rows.val[k]'(by rw [len_1024]; exact hk)) = 0 := fun k hk ha => by
    simpa [ha] using hh2_v ⟨k, hk⟩"""
    assert old_noise_bal in att_block, "missing old_noise_bal"
    att_block = att_block.replace(old_noise_bal, new_noise_bal)
    # Fix hd_c / hh1_c / hh2_c indexing (Fin 1024 vs ℕ)
    att_block = att_block.replace(
        "fun k hk => ⟨hd_c k hk, hh1_c k hk, hh2_c k hk⟩,",
        "fun k hk => ⟨hd_c ⟨k, hk⟩, hh1_c ⟨k, hk⟩, hh2_c ⟨k, hk⟩⟩,"
    )
    # Qualify remaining AspisV2Prover namespaces
    att_block = re.sub(r"(?<![A-Za-z0-9_.])f5w24_prover\.", "AspisV2Prover.f5w24_prover.", att_block)
    att_block = re.sub(r"(?<![A-Za-z0-9_.])aspis_core\.", "AspisV2Prover.aspis_core.", att_block)
    att_block = re.sub(r"(?<![A-Za-z0-9_.])aspis_statement\.", "AspisV2Prover.aspis_statement.", att_block)
    att_block = re.sub(r"(?<![A-Za-z0-9_.])aspis_prover\.", "AspisV2Prover.aspis_prover.", att_block)
    att_block = re.sub(r"(?<![A-Za-z0-9_.])transport\.", "AspisV2Prover.transport.", att_block)
    att_block = re.sub(r"(?<![A-Za-z0-9_.])verifier\.", "AspisV2Prover.verifier.", att_block)

    # Inject ProverLeafNK simp rewrites right after unfolding prove_f5w24_attempt / beforeHelpersNK
    att_simp = (
        "simp only [eq_aspis_core_field_M31_Insts_CoreCloneClone, eq_aspis_core_field_M31_Insts_CoreFmtDebug, "
        "eq_aspis_core_field_M31_ZERO, eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy, "
        "eq_aspis_core_r0_merkle_C1_TAG, eq_aspis_core_r0_merkle_C2_TAG, "
        "eq_aspis_core_state_only_hiding_StateOnlyHidingContext_encode, "
        "eq_aspis_core_state_only_hiding_StateOnlyHidingContext_pool_v1_pair_forest_v1, "
        "eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_derive_pool_v1_leaf_salt_with_digest, "
        "eq_aspis_prover_state_only_entropy_StateOnlyAttemptSecrets_deterministic_spend_fixture, "
        "eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore, "
        "eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_CoreDefaultDefault_default, "
        "eq_aspis_statement_pool_v1_f5w24_trace_Trace24_Insts_CoreCloneClone_clone, "
        "eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes, "
        "eq_f5w24_prover_commit_c1_f5, eq_f5w24_prover_derive_balanced_d, "
        "eq_f5w24_prover_derive_balanced_h_padding, eq_f5w24_prover_derive_salt_seed, "
        "eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError, "
        "eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError, "
        "eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError, "
        "eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError, "
        "eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError, "
        "eq_f5w24_prover_prove_f5w24_attempt_fixture_secret, eq_f5w24_prover_prove_f5w24_attempt_loop, "
        "eq_transport_Variant_coefficients, eq_transport_Variant_tag, "
        "show AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24 = activeMasksPin8 from rfl]"
    )
    att_block = att_block.replace(
        "  all_goals\n    rw [hpub, bind_ok]",
        "  all_goals\n    " + att_simp + "\n    rw [hpub, bind_ok]"
    )
    # Also note: in prove_f5w24_attempt, `derive_balanced_d` gets `activeMasksPin8` which matches hrd_eq!
    # Wait: `derive_balanced_d` takes `ACTIVE_ROW_MASKS_24` which we rewrote to `activeMasksPin8`!

    # 3. prove_f5w24_attempt_nk_refines_wire (from AttemptComposeRefine.lean)
    s3 = ac.index("theorem prove_f5w24_attempt_refines_wire")
    e3 = ac.index("/-- **F1 (`RefinesUntilFailure`)**")
    comp_block = ac[s3:e3].strip()
    comp_block = comp_block.replace("theorem prove_f5w24_attempt_refines_wire",
                                    "theorem prove_f5w24_attempt_nk_refines_wire")
    comp_block = comp_block.replace("TerminalF5W24Spec ", "TerminalF5W24SpecNK ")
    comp_block = comp_block.replace("SingleOracle ", "OraclePair ")
    comp_block = comp_block.replace(
        "build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref",
        "AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref"
    )
    comp_block = comp_block.replace(
        "    (hn1 : mask_nonce ≠ zeroBlk)\n    (hn3 : leaf_seed ≠ zeroBlk)",
        "    (hn1 : mask_nonce ≠ zeroBlk)\n    (hn2 : field_entropy ≠ zeroBlk)\n    (hn3 : leaf_seed ≠ zeroBlk)"
    )
    comp_block = comp_block.replace(
        "        Result.ok (core.result.Result.Ok mat, pr))\n",
        "        Result.ok (core.result.Result.Ok mat, pr))\n    (hpr_cons : pr.consumed = true)\n"
    )
    comp_block = comp_block.replace("beforeHelpers ", "AspisV2ProverPin8.beforeHelpersNK ")
    comp_block = comp_block.replace("V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0",
                                    "realTraceNK t x")
    comp_block = comp_block.replace("(sumInput ", "(sumInputNK ")
    comp_block = comp_block.replace("(replayInput ", "(replayInputNK ")
    comp_block = comp_block.replace("  dsimp only [sumInput]", "  unfold sumInputNK")
    comp_block = comp_block.replace("  dsimp only [replayInput]", "  unfold replayInputNK")
    comp_block = comp_block.replace("  dsimp only at hattempt\n", "")
    comp_block = comp_block.replace("ReplayAt ", "ReplayAtNK ")
    comp_block = comp_block.replace("f5w24_prover.prove_f5w24_attempt",
                                    "AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt")
    comp_block = comp_block.replace("prove_f5w24_attempt_refines_to_commit_helpers",
                                    "prove_f5w24_attempt_nk_refines_to_commit_helpers")
    comp_block = comp_block.replace("commit_helpers_refines_to_prove_opening",
                                    "commit_helpers_nk_refines_to_prove_opening")
    comp_block = comp_block.replace("prove_opening_refines",
                                    "prove_opening_nk_refines")
    old_step1 = """  -- Step 1: Discharge `hmat` and `hn2` via `MaskMaterialRefine.mask_material_success_sets_consumed`.
  have ⟨hpr_eq, hn2⟩ :=
    mask_material_success_sets_consumed inst hash _ _ _ _ mat pr hmat_run
  have hmat_ex : ∃ pr' : PreReservedNonce,
      AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref inst
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore hash
        _ (attemptContext _ _) _
        { statement_digest := _, mask_nonce := _, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr') ∧
      pr'.consumed = true :=
    ⟨pr, hmat_run, by rw [hpr_eq]⟩"""
    new_step1 = """  have hmat_ex : ∃ pr' : PreReservedNonce,
      AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref inst
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore hash
        _ (attemptContext _ _) _
        { statement_digest := _, mask_nonce := _, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr') ∧
      pr'.consumed = true :=
    ⟨pr, hmat_run, hpr_cons⟩"""
    assert old_step1 in comp_block, "missing old_step1"
    comp_block = comp_block.replace(old_step1, new_step1)
    comp_block = re.sub(r"(?<![A-Za-z0-9_.])aspis_core\.", "AspisV2Prover.aspis_core.", comp_block)
    comp_block = re.sub(r"(?<![A-Za-z0-9_.])aspis_statement\.", "AspisV2Prover.aspis_statement.", comp_block)
    comp_block = re.sub(r"(?<![A-Za-z0-9_.])f5w24_prover\.", "AspisV2Prover.f5w24_prover.", comp_block)
    comp_block = re.sub(r"(?<![A-Za-z0-9_.])verifier\.", "AspisV2Prover.verifier.", comp_block)

    footer = """
#print axioms reserve_and_build_fresh_store_ok_nk
#print axioms prove_f5w24_attempt_nk_refines_to_commit_helpers
#print axioms prove_f5w24_attempt_nk_refines_wire

end V2.NKWallet.Arith
"""
    OUT.write_text(HEADER + "\n" + res_block + "\n\n" + att_block + "\n\n" + comp_block + "\n" + footer)
    print(f"Wrote {OUT} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
