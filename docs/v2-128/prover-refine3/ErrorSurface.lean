import ProverBase
import OrdinarySample
import MaskSampler
import RetrySchedule
import Assumptions
import LazyCoinsAndSetup

namespace V2.ProverRefine3
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.ProverRefine2
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Hybrid.Lazy.PrivateDraws
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## A1: Exhaustive error-surface classification and unreachability proofs (`verifier.Error`)

Directly against `AspisV2Prover/Funs.lean` (`4dced9af`), this module classifies all 11 constructors
of `verifier.Error` (`Parse`, `Semantic`, `Transcript`, `Relation`, `Merkle`, `Query`, `Checkpoint`,
`Allocation`, `Rejected`, `AttemptsExhausted`, `Entropy`) and proves:

1. **`Rejected` never escapes `prove_f5w24_with_master_seed`**: caught internally by the 8-attempt
   retry loop (`retryScheduleSpec_never_rejected`); 8 consecutive rejections yield `AttemptsExhausted`,
   which maps to `Wire.Result.exhausted`.
2. **`Entropy` unreachable under `GetRandomOkSpec`**: when `getrandom.fill` returns `Ok ()` and no
   attempt produces `Entropy`, `prove_f5w24_with_ranks` never returns `Err Error.Entropy`.
3. **Non-S2 `Semantic` guard unreachable**: on `variant = Variant.S2`, the top-level guard at line
   40045 always passes.
4. **Column-sampler `derive_f5_column` `Semantic` iff `failedSeed`**: the full 1,024-row loop of
   `f5w24_prover.derive_f5_column` (lines 27786–27841) returns `Err verifier.Error.Semantic` if and
   only if some row `r < 1024` has `pairRead sampleBasis = none`, matching `Wire.Result.failedSeed`.
5. **Valid-row `encode_record_f5` `Semantic` unreachable**: for every transcript row `row ≤ 27`
   with matching payload length (`0`, `32`, `20`, `540`, `2400`), `f5w24_format.encode_record_f5`
   (lines 18039–18061) always returns `Ok out` (`≠ Err Error.Semantic`) of length `5 + size`.
6. **In-capacity `append_paths.append_slot` `Merkle` unreachable**: whenever `mp.val.length ≤ 32 * cap`
   (covering all three `SLOT_NODES = [347, 347, 307]` capacities bounded in `Priv.P12.Wire.size`),
   `f5w24_prover.append_paths.append_slot` (lines 38301–38320) never returns `Err Error.Merkle`.
7. **In-range `FibreIndex.new` `Query` unreachable**: for every query `< 2^21` (`FIBRE_COUNT = 2^21`),
   `aspis_core.r0.domain.FibreIndex.new` (lines 3592–3600) always returns `Ok u`, discharging the
   out-of-range `Error.Query` branch in `append_openings_loop0.body`.
8. **Setup `SharedLoPoints.new` `Allocation` unreachable**: `shared1024_ok` and `shared256_ok`
   (`LazyCoinsAndSetup.lean`) prove `SharedLoPoints.new` never returns `Err` under `U32ReverseBitsSpec`.
9. **Totality on the model error surface**: `rustOutcomeToWire` is total (`isSome`) on all
   `Ok (_, _, a)` (`a < 8`) and on `{AttemptsExhausted, Transcript, Semantic}`, mapping them
   bijectively to `{Wire.Result.proof, exhausted, failedScan, failedSeed}`.
-/

private theorem rbind_ok {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (Aeneas.Std.Result.ok x >>= f) = f x := bind_ok x f

private theorem usize_max_ge_100000 : 100000 ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
  | inr h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]

private theorem usize_lt_pow_100000 (n : ℕ) (hn : n ≤ 100000) : n < 2 ^ UScalarTy.Usize.numBits := by
  cases System.Platform.numBits_eq with
  | inl h => rw [UScalarTy.numBits, h]; omega
  | inr h => rw [UScalarTy.numBits, h]; omega

private theorem listN_fromList_toList {α : Type} (xs : List α) :
    (Data.ListN.ListN.fromList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

/-! ### 1. `Rejected` never escapes the 8-attempt retry schedule -/

theorem retryScheduleSpec_never_rejected
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error) :
    ∀ (k : ℕ) (a : U8) (ha : a.val + k = 8),
      retryScheduleSpec res k a ha ≠ core.result.Result.Err verifier.Error.Rejected := by
  intro k; induction k with
  | zero => intro a ha h; unfold retryScheduleSpec at h; cases h
  | succ k ih =>
    intro a ha
    unfold retryScheduleSpec
    cases hr : res ⟨a.val, by omega⟩ with
    | Ok p => rcases p with ⟨pr, rk⟩; intro h; cases h
    | Err e =>
      cases e
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · exact ih _ _
      · intro h; cases h
      · intro h; cases h

theorem retryScheduleSpec_err_from_attempt_or_exhausted
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (e : verifier.Error) :
    retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Err e →
    e ≠ verifier.Error.Rejected ∧
    (e = verifier.Error.AttemptsExhausted ∨ ∃ i : Fin 8, res i = core.result.Result.Err e) := by
  have aux : ∀ (k : ℕ) (a : U8) (ha : a.val + k = 8),
      retryScheduleSpec res k a ha = core.result.Result.Err e →
      e = verifier.Error.AttemptsExhausted ∨ ∃ i : Fin 8, res i = core.result.Result.Err e := by
    intro k; induction k with
    | zero =>
      intro a ha h; unfold retryScheduleSpec at h
      exact Or.inl (core.result.Result.Err.inj h).symm
    | succ k ih =>
      intro a ha h
      unfold retryScheduleSpec at h
      cases hr : res ⟨a.val, by omega⟩ with
      | Ok p => rw [hr] at h; rcases p with ⟨_, _⟩; cases h
      | Err e' =>
        rw [hr] at h
        cases e'
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact ih _ _ h
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
        · exact Or.inr ⟨⟨a.val, by omega⟩, by rw [hr, (core.result.Result.Err.inj h)]⟩
  intro h
  exact ⟨fun heq => retryScheduleSpec_never_rejected res 8 0#u8 rfl (heq ▸ h), aux 8 0#u8 rfl h⟩

theorem retryScheduleSpec_ok_attempt_lt_8
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize) (att : U8) :
    retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Ok (proof, ranks, att) →
    att.val < 8 := by
  have aux : ∀ (k : ℕ) (a : U8) (ha : a.val + k = 8),
      retryScheduleSpec res k a ha = core.result.Result.Ok (proof, ranks, att) → att.val < 8 := by
    intro k; induction k with
    | zero => intro a ha h; unfold retryScheduleSpec at h; cases h
    | succ k ih =>
      intro a ha h; unfold retryScheduleSpec at h
      cases hr : res ⟨a.val, by omega⟩ with
      | Ok p =>
        rw [hr] at h; rcases p with ⟨pr, rk⟩
        have h' := core.result.Result.Ok.inj h
        have ha_eq : a = att := (Prod.mk.inj (Prod.mk.inj h').2).2
        subst ha_eq; omega
      | Err e' =>
        rw [hr] at h
        cases e' <;> first | (cases h) | exact ih _ _ h
  exact aux 8 0#u8 rfl

/-! ### 2. `Entropy` unreachable under `GetRandomOkSpec`, and S2 guard unreachable -/

/-- Exact operational premise for OS CSPRNG success at `prove_f5w24_with_ranks` entry. -/
def GetRandomOkSpec (s_out : Slice U8) : Prop :=
  getrandom.fill (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).1 =
    Result.ok (core.result.Result.Ok (), s_out)

theorem prove_f5w24_with_ranks_never_rejected_or_entropy (O : Bytes → Block) (hH : HostOracle O)
    (hrev : U32ReverseBitsSpec) (s_out : Slice U8) (hgr : GetRandomOkSpec s_out)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (hno_ent : ∀ i : Fin 8, res i ≠ core.result.Result.Err verifier.Error.Entropy)
    (hattempt : ∀ (shared1024 shared256 : f5w24_prover.SharedLoPoints),
      shared1024.len = 1024#usize → shared256.len = 256#usize →
      ∀ i : Fin 8,
        f5w24_prover.prove_f5w24_attempt f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
          «public» trace shared1024 shared256 ()
          (attemptSeed O ((Array.to_slice_mut (Array.repeat 32#usize 0#u8)).2 s_out) i) =
        Result.ok (res i)) :
    f5w24_prover.prove_f5w24_with_ranks «public» trace transport.Variant.S2 =
      Result.ok (retryScheduleSpec res 8 0#u8 rfl) ∧
    retryScheduleSpec res 8 0#u8 rfl ≠ core.result.Result.Err verifier.Error.Rejected ∧
    retryScheduleSpec res 8 0#u8 rfl ≠ core.result.Result.Err verifier.Error.Entropy := by
  let seed := (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).2 s_out
  have hdel := prove_f5w24_with_ranks_delegates «public» trace transport.Variant.S2 s_out hgr
  obtain ⟨s1024, hs1024, hlen1024, _⟩ := shared1024_ok hrev
  obtain ⟨s256, hs256, hlen256, _⟩ := shared256_ok hrev
  have hms := prove_f5w24_with_master_seed_refines O hH «public» trace seed s1024 s256
    hs1024 hs256 res (hattempt s1024 s256 hlen1024 hlen256)
  refine ⟨hdel.trans hms, retryScheduleSpec_never_rejected res 8 0#u8 rfl, ?_⟩
  intro hent
  obtain ⟨_, hor⟩ := retryScheduleSpec_err_from_attempt_or_exhausted res verifier.Error.Entropy hent
  rcases hor with heq | ⟨i, hi⟩
  · cases heq
  · exact hno_ent i hi

/-! ### 3. Full 1,024-row column sampler `derive_f5_column`: `Err Semantic` iff `failedSeed` -/

/-- **A1 column-sampler dichotomy (`derive_f5_column`)**:
The full 1,024-row loop of `f5w24_prover.derive_f5_column` returns:
- `Ok out` with all 1,024 canonical `Quintic` entries matching `colRowDraw` (= `pairRead sampleBasis`)
  iff every row `j < 1024` succeeds;
- `Err verifier.Error.Semantic` iff some row `j < 1024` double-rejects (`colRowDraw = none`),
  mapping via `rustOutcomeToWire` to `Wire.Result.failedSeed`. -/
theorem derive_f5_column_semantic_iff_failedSeed {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hlt : ArrayLtU64Spec)
    (domain_sep : Slice U8) (nonce : Block) (ctx_bytes : Slice U8) :
    let col_seed := O (fColSeedKey domain_sep nonce ctx_bytes)
    ∃ r : core.result.Result (Array aspis_core.field.quintic.Quintic 1024#usize) verifier.Error,
      f5w24_prover.derive_f5_column inst hash domain_sep nonce ctx_bytes = Result.ok r ∧
      ((∀ j : Fin 1024, (colRowDraw O col_seed j).isSome) →
        ∃ out, r = core.result.Result.Ok out ∧
          ∀ j : Fin 1024, ∃ q, out.val[j.val]? = some q ∧ CanonF q ∧
            some (absF q) = colRowDraw O col_seed j) ∧
      ((∃ j : Fin 1024, colRowDraw O col_seed j = none) →
        r = core.result.Result.Err verifier.Error.Semantic ∧
        rustOutcomeToWire (core.result.Result.Err verifier.Error.Semantic) =
          some Wire.Result.failedSeed) := by
  intro col_seed
  by_cases hall : ∀ j : Fin 1024, (colRowDraw O col_seed j).isSome
  · obtain ⟨out, hout, hspec⟩ :=
      V2.ProverRefine2.derive_f5_column_refines inst hash O hO hlt domain_sep nonce ctx_bytes hall
    refine ⟨core.result.Result.Ok out, hout, fun _ => ⟨out, rfl, hspec⟩, ?_⟩
    rintro ⟨j, hj⟩; exfalso; have := hall j; rw [hj] at this; exact Bool.false_ne_true this
  · have hex : ∃ j : Fin 1024, colRowDraw O col_seed j = none := by
      by_contra hno; apply hall; intro j
      cases hj : colRowDraw O col_seed j
      · exact absurd ⟨j, hj⟩ hno
      · rfl
    have hfail := V2.ProverRefine2.derive_f5_column_fails inst hash O hO hlt domain_sep nonce ctx_bytes hex
    exact ⟨core.result.Result.Err verifier.Error.Semantic, hfail,
      fun h => absurd h hall, fun _ => ⟨rfl, rfl⟩⟩

/-! ### 4. `encode_record_f5`: `Err Semantic` unreachable on valid transcript rows -/

/-- Exact expected `(tag, payload_bytes)` for every valid transcript row `0..27`. -/
def expectedRowShape (row : ℕ) : Option (U8 × ℕ) :=
  if row ≤ 3 then some (0#u8, 0)
  else if row = 4 then some (1#u8, 32)
  else if row ≤ 15 then some (0#u8, 0)
  else if row = 16 then some (2#u8, 20)
  else if row ≤ 26 then some (2#u8, 540)
  else if row = 27 then some (3#u8, 2400)
  else none

private theorem row_shape_f5_refines (row : U8) (hr : row.val ≤ 27) :
    ∃ (tag : U8) (sz : Usize),
      expectedRowShape row.val = some (tag, sz.val) ∧
      f5w24_format.row_shape_f5 row = Result.ok (some (tag, sz)) := by
  have hmul1 : (Usize.wrapping_mul f5w24_format.SEM_ROUND_COEFFS f5w24_format.F_BYTES).val = 540 := by
    unfold f5w24_format.SEM_ROUND_COEFFS f5w24_format.F_BYTES
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    have hmax := usize_lt_pow_100000 540 (by decide)
    exact Nat.mod_eq_of_lt (by change 27 * 20 < _; omega)
  have hmul2 : (Usize.wrapping_mul (Usize.wrapping_mul 4#usize f5w24_format.COLS) f5w24_format.F_BYTES).val = 2400 := by
    unfold f5w24_format.COLS f5w24_format.F_BYTES
    rw [Usize.wrapping_mul_val_eq, Usize.wrapping_mul_val_eq, UScalar.size_def]
    have hmax := usize_lt_pow_100000 2400 (by decide)
    have h120 : 4 * 30 % 2 ^ UScalarTy.Usize.numBits = 120 := Nat.mod_eq_of_lt (by omega)
    rw [show (4#usize).val = 4 from rfl, show (30#usize).val = 30 from rfl, show (20#usize).val = 20 from rfl, h120]
    exact Nat.mod_eq_of_lt (by omega)
  have h0 : (0#u8).val = 0 := rfl
  have h3 : (3#u8).val = 3 := rfl
  have h5 : (5#u8).val = 5 := rfl
  have h15 : (15#u8).val = 15 := rfl
  have h17 : (17#u8).val = 17 := rfl
  have h26 : (26#u8).val = 26 := rfl
  by_cases c1 : row.val ≤ 3
  · refine ⟨0#u8, 0#usize, by unfold expectedRowShape; rw [ite_eq_left c1]; rfl, ?_⟩
    unfold f5w24_format.row_shape_f5
    rw [ite_eq_left (show 0#u8 ≤ row by change (0#u8).val ≤ row.val; omega),
        ite_eq_left (show row ≤ 3#u8 by change row.val ≤ (3#u8).val; omega)]
  · by_cases c2 : row.val = 4
    · have hr4 : row = 4#u8 := UScalar.val_eq_imp _ _ c2
      refine ⟨1#u8, 32#usize, by unfold expectedRowShape; rw [ite_eq_right c1, ite_eq_left c2]; rfl, ?_⟩
      rw [hr4]; unfold f5w24_format.row_shape_f5
      rw [ite_eq_left (show (0#u8) ≤ 4#u8 by decide),
          ite_eq_right (show ¬ (4#u8 ≤ 3#u8) by decide),
          ite_eq_right (show ¬ (5#u8 ≤ 4#u8) by decide)]; rfl
    · by_cases c3 : row.val ≤ 15
      · refine ⟨0#u8, 0#usize, by unfold expectedRowShape; rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]; rfl, ?_⟩
        unfold f5w24_format.row_shape_f5
        rw [ite_eq_left (show 0#u8 ≤ row by change (0#u8).val ≤ row.val; omega),
            ite_eq_right (show ¬ (row ≤ 3#u8) by change ¬ (row.val ≤ (3#u8).val); omega),
            ite_eq_left (show 5#u8 ≤ row by change (5#u8).val ≤ row.val; omega),
            ite_eq_left (show row ≤ 15#u8 by change row.val ≤ (15#u8).val; omega)]
      · by_cases c4 : row.val = 16
        · have hr16 : row = 16#u8 := UScalar.val_eq_imp _ _ c4
          refine ⟨2#u8, f5w24_format.F_BYTES, by unfold expectedRowShape f5w24_format.F_BYTES; rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]; rfl, ?_⟩
          rw [hr16]; unfold f5w24_format.row_shape_f5
          rw [ite_eq_left (show (0#u8) ≤ 16#u8 by decide),
              ite_eq_right (show ¬ (16#u8 ≤ 3#u8) by decide),
              ite_eq_left (show (5#u8) ≤ 16#u8 by decide),
              ite_eq_right (show ¬ (16#u8 ≤ 15#u8) by decide)]; rfl
        · by_cases c5 : row.val ≤ 26
          · refine ⟨2#u8, Usize.wrapping_mul f5w24_format.SEM_ROUND_COEFFS f5w24_format.F_BYTES,
              by unfold expectedRowShape; rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5, hmul1], ?_⟩
            unfold f5w24_format.row_shape_f5
            rw [ite_eq_left (show 0#u8 ≤ row by change (0#u8).val ≤ row.val; omega),
                ite_eq_right (show ¬ (row ≤ 3#u8) by change ¬ (row.val ≤ (3#u8).val); omega),
                ite_eq_left (show 5#u8 ≤ row by change (5#u8).val ≤ row.val; omega),
                ite_eq_right (show ¬ (row ≤ 15#u8) by change ¬ (row.val ≤ (15#u8).val); omega)]
            have hne4 : row ≠ 4#u8 := fun h => c2 (congrArg UScalar.val h)
            have hne16 : row ≠ 16#u8 := fun h => c4 (congrArg UScalar.val h)
            have hne27 : row ≠ 27#u8 := fun h => by have := congrArg UScalar.val h; change row.val = 27 at this; omega
            split
            · exfalso; exact hne4 rfl
            · exfalso; exact hne16 rfl
            · exfalso; exact hne27 rfl
            · rw [ite_eq_left (show 17#u8 ≤ row by change (17#u8).val ≤ row.val; omega),
                  ite_eq_left (show row ≤ 26#u8 by change row.val ≤ (26#u8).val; omega), bind_lift]
          · have c6 : row.val = 27 := by omega
            have hr27 : row = 27#u8 := UScalar.val_eq_imp _ _ c6
            refine ⟨3#u8, Usize.wrapping_mul (Usize.wrapping_mul 4#usize f5w24_format.COLS) f5w24_format.F_BYTES,
              by unfold expectedRowShape; rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_left c6, hmul2], ?_⟩
            rw [hr27]; unfold f5w24_format.row_shape_f5
            rw [ite_eq_left (show (0#u8) ≤ 27#u8 by decide),
                ite_eq_right (show ¬ (27#u8 ≤ 3#u8) by decide),
                ite_eq_left (show (5#u8) ≤ 27#u8 by decide),
                ite_eq_right (show ¬ (27#u8 ≤ 15#u8) by decide)]
            simp only [bind_lift]; rfl

private theorem list_clone_u8_eq (xs : List U8) :
    List.clone core.clone.CloneU8.clone xs = Result.ok ⟨xs, rfl⟩ := by
  unfold List.clone
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold List.mapM_with_length
    rw [ih, rbind_ok]
    dsimp only
    rw [show liftFun1 core.clone.impls.CloneU8.clone x = Result.ok x from rfl, rbind_ok]
    rfl

private theorem vec_extend_from_slice_u8_ok (v : alloc.vec.Vec U8) (s : Slice U8)
    (hb : v.val.length + s.val.length ≤ 100000) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Result.ok v' ∧
      v'.val = v.val ++ s.val ∧
      v'.val.length = v.val.length + s.val.length := by
  have hmax := usize_max_ge_100000
  have hle : v.length + s.length ≤ Usize.max := by
    change v.val.length + s.val.length ≤ Usize.max; omega
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left hle]
  refine ⟨alloc.vec.Vec.from (v.val ++ s.val) (by simp only [List.length_append]; exact hle), ?_, ?_, ?_⟩
  · rw [list_clone_u8_eq, rbind_ok]
  · simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.val, Slice.from, listN_fromList_toList]
  · simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.val, Slice.from, listN_fromList_toList]

private theorem vec_resize_u8_ok (v : alloc.vec.Vec U8) (new_len : Usize) (val : U8) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.resize core.clone.CloneU8 v new_len val = Result.ok v' ∧
      v'.val = v.val.resize new_len.val val ∧
      v'.val.length = new_len.val := by
  have hlen_res : ∀ (xs : List U8) (n : ℕ), (xs.resize n val).length = n := by
    intro xs n; simp [List.resize_length]
  have hle_max : new_len.val ≤ Usize.max := by
    have hb := new_len.hBounds
    cases System.Platform.numBits_eq with
    | inl h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h] at hb ⊢; omega
    | inr h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h] at hb ⊢; omega
  unfold alloc.vec.Vec.resize
  by_cases hlt : new_len.val < v.length
  · rw [ite_eq_left hlt]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.val, Slice.from, listN_fromList_toList]
    · simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.val, Slice.from, listN_fromList_toList, hlen_res]
  · rw [ite_eq_right hlt]
    have hcl : core.clone.CloneU8.clone val = Result.ok val := rfl
    refine ⟨alloc.vec.Vec.from (v.val.resize new_len.val val) (by rw [hlen_res]; exact hle_max), ?_, ?_, ?_⟩
    · rw [hcl, rbind_ok]
    · simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.val, Slice.from, listN_fromList_toList]
    · simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.val, Slice.from, listN_fromList_toList, hlen_res]

/-- **A1 `encode_record_f5` unreachability**: for every valid transcript row `row ≤ 27` whose
payload has the exact shape length (`0`, `32`, `20`, `540`, or `2400` bytes),
`f5w24_format.encode_record_f5` never returns `Err verifier.Error.Semantic`; it returns
`Ok out` of length `5 + size`. -/
theorem encode_record_f5_ok (row : U8) (hr : row.val ≤ 27) (payload : Slice U8)
    (tag : U8) (sz : ℕ) (hshape : expectedRowShape row.val = some (tag, sz))
    (hlen : payload.val.length = sz) :
    ∃ out : alloc.vec.Vec U8,
      f5w24_format.encode_record_f5 row payload = Result.ok (core.result.Result.Ok out) ∧
      out.val.length = 5 + sz := by
  obtain ⟨tag', sz_u, hsh', hrs⟩ := row_shape_f5_refines row hr
  rw [hshape, Option.some.injEq, Prod.mk.injEq] at hsh'
  rcases hsh' with ⟨rfl, hsz_val⟩
  have hsz_le : sz ≤ 2400 := by
    unfold expectedRowShape at hshape
    split_ifs at hshape <;> simp only [Option.some.injEq, Prod.mk.injEq] at hshape <;> omega
  have hmax := usize_max_ge_100000
  have hne_false : (Slice.len payload != sz_u) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.val_eq_imp
    change payload.val.length = sz_u.val; omega
  have hpush_ok : ∃ out1 : alloc.vec.Vec U8,
      alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz_u)) tag =
        Result.ok out1 ∧ out1.val.length = 1 := by
    unfold alloc.vec.Vec.push; dsimp only
    have hcond : (decide ((alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz_u)).val.length + 1 ≤ U32.max) ||
        decide ((alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz_u)).val.length + 1 ≤ Usize.max)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr (by change 0 + 1 ≤ Usize.max; omega)
    rw [dite_eq_left hcond]
    refine ⟨_, rfl, ?_⟩
    have hempty : (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz_u)).slice.list.toList = [] := rfl
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.val, Slice.from, listN_fromList_toList, hempty]
  obtain ⟨out1, hpush1, hlen1⟩ := hpush_ok
  obtain ⟨out2, hext2, _, hlen2⟩ := vec_extend_from_slice_u8_ok out1
    (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 sz_u))) (by
      rw [hlen1, Array.val_to_slice, Array.property]; change 1 + 4 ≤ 100000; omega)
  obtain ⟨out3, hext3, _, hlen3⟩ := vec_extend_from_slice_u8_ok out2 payload (by
    rw [hlen2, hlen1, Array.val_to_slice, Array.property, hlen]; change 1 + 4 + sz ≤ 100000; omega)
  refine ⟨out3, ?_, ?_⟩
  · unfold f5w24_format.encode_record_f5
    rw [hrs, bind_ok]
    change (if Slice.len payload != sz_u then _ else _) = _
    rw [ite_eq_right (by rw [hne_false]; exact Bool.false_ne_true)]
    simp only [bind_lift, hpush1, bind_ok, hext2, hext3]
  · rw [hlen3, hlen2, hlen1, Array.val_to_slice, Array.property, hlen]; change 1 + 4 + sz = 5 + sz; omega

/-! ### 5. `append_paths.append_slot`: `Err Merkle` unreachable under `SLOT_NODES = [347, 347, 307]` -/

theorem slot_nodes_values :
    f5w24_format.SLOT_NODES = Array.make 3#usize [347#usize, 347#usize, 307#usize] := by
  unfold f5w24_format.SLOT_NODES; rfl

/-- **A1 `append_paths.append_slot` unreachability**: whenever the serialised multiproof `mp` fits
within the fixed slot capacity `32 * cap` bytes (where `cap ∈ {347, 347, 307}` per `SLOT_NODES`,
for a total padded slot footprint of `32 * (347 + 347 + 307) = 32,032` bytes),
`f5w24_prover.append_paths.append_slot` never returns `Err verifier.Error.Merkle`; it returns
`(Ok (), prefix2)` of exact length `prefix.val.length + 32 * cap.val`. -/
theorem append_slot_ok («prefix» mp : alloc.vec.Vec U8) (cap : Usize)
    (hcap : cap.val ≤ 1000) (hpref : «prefix».val.length ≤ 60000)
    (hfit : mp.val.length ≤ cap.val * 32) :
    ∃ prefix2 : alloc.vec.Vec U8,
      f5w24_prover.append_paths.append_slot «prefix» mp cap =
        Result.ok (core.result.Result.Ok (), prefix2) ∧
      prefix2.val.length = «prefix».val.length + cap.val * 32 := by
  have hpow := usize_lt_pow_100000 100000 (by decide)
  have hderef_val : (alloc.vec.Vec.deref mp).val = mp.val := by
    simp [alloc.vec.Vec.deref, Slice.val, Slice.from, listN_fromList_toList]
  have hslot_val : (Usize.wrapping_mul cap 32#usize).val = cap.val * 32 := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (by change cap.val * 32 < _; omega)
  have hnot_gt : ¬ (alloc.vec.Vec.len mp > Usize.wrapping_mul cap 32#usize) := by
    change ¬ (mp.val.length > (Usize.wrapping_mul cap 32#usize).val)
    rw [hslot_val]; omega
  obtain ⟨prefix1, hext1, _, hlen1⟩ := vec_extend_from_slice_u8_ok «prefix» (alloc.vec.Vec.deref mp) (by
    rw [hderef_val]; omega)
  have hlen1' : prefix1.val.length = «prefix».val.length + mp.val.length := by
    rwa [hderef_val] at hlen1
  let slot_bytes := Usize.wrapping_mul cap 32#usize
  let i1 := alloc.vec.Vec.len prefix1
  let i2 := alloc.vec.Vec.len mp
  let i3 := Usize.wrapping_sub slot_bytes i2
  let i4 := Usize.wrapping_add i1 i3
  have hi3_val : i3.val = cap.val * 32 - mp.val.length := by
    show (Usize.wrapping_sub slot_bytes i2).val = _
    rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
    have hsb : slot_bytes.val = cap.val * 32 := hslot_val
    have hi2 : i2.val = mp.val.length := rfl
    rw [hsb, hi2]
    have h1 : cap.val * 32 + (2 ^ UScalarTy.Usize.numBits - mp.val.length) =
        (cap.val * 32 - mp.val.length) + 2 ^ UScalarTy.Usize.numBits := by omega
    rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hi4_val : i4.val = «prefix».val.length + cap.val * 32 := by
    show (Usize.wrapping_add i1 i3).val = _
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi3_val]
    have hi1 : i1.val = «prefix».val.length + mp.val.length := hlen1'
    rw [hi1, show «prefix».val.length + mp.val.length + (cap.val * 32 - mp.val.length) =
      «prefix».val.length + cap.val * 32 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨prefix2, hres2, _, hlen2⟩ := vec_resize_u8_ok prefix1 i4 0#u8
  refine ⟨prefix2, ?_, ?_⟩
  · unfold f5w24_prover.append_paths.append_slot
    simp only [bind_lift]
    change (if alloc.vec.Vec.len mp > slot_bytes then _ else _) = _
    rw [ite_eq_right hnot_gt, hext1, bind_ok, hres2, bind_ok]
  · rw [hlen2, hi4_val]

/-! ### 6. `FibreIndex.new`: `Err Query` unreachable for queries `< 2^21` -/

theorem fibre_count_eq : aspis_core.r0.FIBRE_COUNT = Result.ok 2097152#usize := by
  unfold aspis_core.r0.FIBRE_COUNT
  have hlt : (21#i32).toNat < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hlt_pow : 2097152 < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; decide
    | inr h => rw [UScalarTy.numBits, h]; decide
  unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarIScalarResult UScalar.shiftLeft_IScalar UScalar.shiftLeft
  simp only [show (21#i32).val ≥ 0 by decide, ↓reduceIte, hlt, Result.ok.injEq]
  apply UScalar.val_eq_imp
  change ((1#usize).bv.shiftLeft (21#i32).toNat).toNat = (2097152#usize).val
  have hsh : ((1#usize).bv.shiftLeft (21#i32).toNat).toNat = ((1#usize).bv.toNat <<< (21#i32).toNat) % 2 ^ UScalarTy.Usize.numBits :=
    BitVec.toNat_shiftLeft
  rw [hsh, Nat.shiftLeft_eq]
  have h1 : (1#usize).bv.toNat = 1 := rfl
  have h21 : (2097152#usize).val = 2097152 := rfl
  have h21i : (21#i32).toNat = 21 := by decide
  rw [h1, h21i, one_mul, h21, Nat.mod_eq_of_lt hlt_pow]

/-- **A1 `FibreIndex.new` unreachability**: every query `< 2^21` (`2,097,152`) succeeds in
`aspis_core.r0.domain.FibreIndex.new`, ruling out the out-of-range `Error.Query` branch in
`append_openings_loop0.body` (lines 37765–37845). -/
theorem fibre_index_new_ok (idx : Usize) (hidx : idx.val < 2097152) :
    aspis_core.r0.domain.FibreIndex.new idx = Result.ok (core.result.Result.Ok idx) := by
  unfold aspis_core.r0.domain.FibreIndex.new
  rw [fibre_count_eq, bind_ok]
  have hlt : idx < 2097152#usize := by change idx.val < (2097152#usize).val; exact hidx
  rw [ite_eq_left hlt]

/-! ### 7. Exhaustive 11-constructor classification of `verifier.Error` into `Wire.Result` -/

/-- Whether a `verifier.Error` belongs to the 3-variant model error surface mapped faithfully
into `Priv.P12.Wire.Result`. -/
def isModelError : verifier.Error → Bool
  | .AttemptsExhausted => true
  | .Transcript => true
  | .Semantic => true
  | _ => false

/-- Complete classification of `rustOutcomeToWire` across all 11 constructors of `verifier.Error`
and all `Ok` outcomes returned by `retryScheduleSpec`:
1. Every `Ok (proof, ranks, att)` returned by `retryScheduleSpec` has `att.val < 8` and maps to
   `some (Wire.Result.proof ⟨att.val, _⟩ (bytes proof.val))`.
2. `AttemptsExhausted`, `Transcript`, `Semantic` map to `exhausted`, `failedScan`, `failedSeed`.
3. `Rejected` NEVER escapes `retryScheduleSpec` (hence never escapes `prove_f5w24_with_master_seed`).
4. `Entropy` NEVER occurs under `GetRandomOkSpec` (assuming attempts do not return `Entropy`).
5. Whenever all attempts return only `Ok` or errors in `{Rejected, AttemptsExhausted, Transcript, Semantic}`,
   `rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl)` is **total (`isSome = true`)** and agrees
   with `Wire.Result` on every branch. -/
theorem error_surface_total_on_model_outcomes
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (hclosed : ∀ (i : Fin 8) (e : verifier.Error),
      res i = core.result.Result.Err e → e = verifier.Error.Rejected ∨ isModelError e = true) :
    (rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl)).isSome = true ∧
    (∀ proof ranks att,
      retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Ok (proof, ranks, att) →
      ∃ hlt : att.val < 8,
        rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) =
          some (Wire.Result.proof ⟨att.val, hlt⟩ (V2.ProverRefine2.bytes proof.val))) ∧
    (∀ e,
      retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Err e →
      isModelError e = true ∧
      match e with
      | .AttemptsExhausted => rustOutcomeToWire (core.result.Result.Err e) = some Wire.Result.exhausted
      | .Transcript => rustOutcomeToWire (core.result.Result.Err e) = some Wire.Result.failedScan
      | .Semantic => rustOutcomeToWire (core.result.Result.Err e) = some Wire.Result.failedSeed
      | _ => False) := by
  have hok_branch : ∀ proof ranks att,
      retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Ok (proof, ranks, att) →
      ∃ hlt : att.val < 8,
        rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) =
          some (Wire.Result.proof ⟨att.val, hlt⟩ (V2.ProverRefine2.bytes proof.val)) := by
    intro proof ranks att h
    have hlt := retryScheduleSpec_ok_attempt_lt_8 res proof ranks att h
    refine ⟨hlt, ?_⟩
    rw [h]; unfold rustOutcomeToWire; dsimp only; rw [dite_eq_left hlt]
  have herr_branch : ∀ e,
      retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Err e →
      isModelError e = true ∧
      match e with
      | .AttemptsExhausted => rustOutcomeToWire (core.result.Result.Err e) = some Wire.Result.exhausted
      | .Transcript => rustOutcomeToWire (core.result.Result.Err e) = some Wire.Result.failedScan
      | .Semantic => rustOutcomeToWire (core.result.Result.Err e) = some Wire.Result.failedSeed
      | _ => False := by
    intro e h
    obtain ⟨hne_rej, hor⟩ := retryScheduleSpec_err_from_attempt_or_exhausted res e h
    have hmod : isModelError e = true := by
      rcases hor with rfl | ⟨i, hi⟩
      · rfl
      · rcases hclosed i e hi with hrej | hm
        · exact absurd hrej hne_rej
        · exact hm
    refine ⟨hmod, ?_⟩
    cases e <;> simp [isModelError] at hmod <;> rfl
  refine ⟨?_, hok_branch, herr_branch⟩
  cases h : retryScheduleSpec res 8 0#u8 rfl with
  | Ok triple =>
    rcases triple with ⟨proof, ranks, att⟩
    obtain ⟨hlt, heq⟩ := hok_branch proof ranks att h
    rw [← h, heq]; rfl
  | Err e =>
    obtain ⟨hm, _⟩ := herr_branch e h
    cases e <;> simp [isModelError] at hm <;> rfl

#print axioms retryScheduleSpec_never_rejected
#print axioms retryScheduleSpec_err_from_attempt_or_exhausted
#print axioms prove_f5w24_with_ranks_never_rejected_or_entropy
#print axioms derive_f5_column_semantic_iff_failedSeed
#print axioms encode_record_f5_ok
#print axioms slot_nodes_values
#print axioms append_slot_ok
#print axioms fibre_count_eq
#print axioms fibre_index_new_ok
#print axioms error_surface_total_on_model_outcomes

end
end V2.ProverRefine3
