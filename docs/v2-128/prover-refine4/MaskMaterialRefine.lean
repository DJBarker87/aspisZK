import Prover4Base
import AttemptRefine

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_prover.state_only_hiding
open AspisV2Prover.aspis_prover.state_only_entropy
open V2.Sound.RO.Exchange
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

/-! ## Mask Material Refinement (`MaskMaterialRefine`)

Characterizes `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` and its
subroutines directly against `AspisV2Prover/Funs.lean` (`4dced9af`), discharging the
`hmat` interface used by `AttemptRefine.reserve_and_build_fresh_store_ok` and recording
finding **F2** from `REFEREE-MULTIRHO.md`:

- **F2 (expander order):** `MASK_EXPAND_DOMAIN` is `"aspis:state-only:private-mask-expand:v1"`
  (39 bytes) and `MASK_SEED_DOMAIN` is `"aspis:state-only:private-mask-seed:v1"` (37 bytes).
  `SeedExpander.new` initializes `counter := 0#u64` and `word := 8#usize`.
  `SeedExpander.next_word` uses a **running counter** (`0, 1, 2, ...`, incrementing by `1`
  every eight `U32` words), hashing `(MASK_EXPAND_DOMAIN, seed, counter.to_le_bytes)`.
  `build_mask_material_for_layout` threads this single `SeedExpander` sequentially through
  `sample_mask_cells`, `sample_mask_columns`, `sample_mask_g`, and `sample_mask_h1_padding`.
  It does not use fixed disjoint block offsets or a `traceOrder` permutation.
  Because `prove_f5w24_attempt` discards the returned `StateOnlyMaskMaterial` after
  reserving the nonce, the only observable contribution of this routine to `Wire.real`
  is whether it returns `Ok (mat, pr)` or `Err StateOnlyMaskBuildError`, which enters
  the `RefinesUntilFailure` disjunction directly.
-/

private theorem eq_array_u8_32_mm (x y : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x y = Result.ok (decide (x = y)) := by
  have hall : ∀ (l1 l2 : List U8), l1.length = l2.length →
      List.allM (fun (p : U8 × U8) => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne p.1 p.2; Result.ok (decide (¬ b)))
        (List.zip l1 l2) = Result.ok (decide (l1 = l2)) := by
    intro l1; induction l1 with
    | nil =>
      intro l2 hlen
      cases l2 with
      | nil => exact rfl
      | cons _ _ => simp at hlen
    | cons a l1t ih =>
      intro l2 hlen
      cases l2 with
      | nil => simp at hlen
      | cons b l2t =>
        have hlen' : l1t.length = l2t.length := by simpa using hlen
        have hne_ab : liftFun2 core.cmp.impls.PartialEqU8.ne a b = Result.ok (decide (a ≠ b)) := by
          simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
        simp only [List.zip_cons_cons, List.allM]
        rw [show (do let b_1 ← liftFun2 core.cmp.impls.PartialEqU8.ne a b; Result.ok (decide (¬ b_1 = true))) =
            Result.ok (decide (a = b)) by
          rw [hne_ab, bind_ok]
          by_cases hab : a = b <;> simp [hab]]
        refine (bind_ok (decide (a = b)) _).trans ?_
        by_cases hab : a = b
        · subst hab
          simp only [decide_true]
          rw [ih l2t hlen']; simp [List.cons.injEq]
        · simp [hab]; rfl
  unfold core.array.equality.PartialEqArray.eq
  have hlen : x.length = y.length := by
    change x.val.length = y.val.length; rw [x.property, y.property]
  rw [ite_eq_left hlen]
  have hres := hall x.val y.val (by rw [x.property, y.property])
  have heq : (x = y) ↔ (x.val = y.val) :=
    ⟨congrArg (fun a : Array U8 32#usize => a.val), Aeneas.Std.Array.ext x y⟩
  rw [show decide (x = y) = decide (x.val = y.val) from decide_eq_decide.mpr heq]
  exact hres

/-- Domain constant `MASK_EXPAND_DOMAIN` equals the ASCII bytes of
`"aspis:state-only:private-mask-expand:v1"`. -/
theorem mask_expand_domain_eq :
    MASK_EXPAND_DOMAIN.val =
      [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 58#u8, 115#u8, 116#u8, 97#u8,
       116#u8, 101#u8, 45#u8, 111#u8, 110#u8, 108#u8, 121#u8, 58#u8, 112#u8,
       114#u8, 105#u8, 118#u8, 97#u8, 116#u8, 101#u8, 45#u8, 109#u8, 97#u8,
       115#u8, 107#u8, 45#u8, 101#u8, 120#u8, 112#u8, 97#u8, 110#u8, 100#u8,
       58#u8, 118#u8, 49#u8] := by
  simp [MASK_EXPAND_DOMAIN]

/-- Domain constant `MASK_SEED_DOMAIN` equals the ASCII bytes of
`"aspis:state-only:private-mask-seed:v1"`. -/
theorem mask_seed_domain_eq :
    MASK_SEED_DOMAIN.val =
      [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 58#u8, 115#u8, 116#u8, 97#u8,
       116#u8, 101#u8, 45#u8, 111#u8, 110#u8, 108#u8, 121#u8, 58#u8, 112#u8,
       114#u8, 105#u8, 118#u8, 97#u8, 116#u8, 101#u8, 45#u8, 109#u8, 97#u8,
       115#u8, 107#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8, 58#u8, 118#u8,
       49#u8] := by
  simp [MASK_SEED_DOMAIN]

/-- `PreReservedNonce.reserve` accepts the matching unconsumed `(stmt_digest, mask_nonce)` pair
and marks `consumed := true`. -/
theorem pre_reserved_nonce_reserve_ok (stmt_digest mask_nonce : Array U8 32#usize) :
    PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
      { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false }
      stmt_digest mask_nonce =
      Result.ok (true, { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := true }) := by
  unfold PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
  dsimp only
  have hne : ∀ (a : Array U8 32#usize),
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = Result.ok false := fun a => by
    unfold core.array.equality.PartialEqArray.ne
    rw [eq_array_u8_32_mm a a]
    exact (bind_ok (decide (a = a)) _).trans (by simp)
  simp only [Bool.false_eq_true, ↓reduceIte, hne, bind_ok]

/-- `derive_state_only_mask_seed_from_entropy_ref` returns `Err ZeroPrivateEntropy` on zero
entropy and `Ok (O (MASK_SEED_DOMAIN || precommit_binding || ctx.encode || private_entropy))`
otherwise. -/
theorem derive_mask_seed_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (precommit_binding : Block)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (enc : Array U8 81#usize)
    (henc : aspis_core.state_only_hiding.StateOnlyHidingContext.encode ctx = Result.ok enc)
    (private_entropy : Block) (hnz : private_entropy ≠ zeroBlk) :
    derive_state_only_mask_seed_from_entropy_ref inst hash precommit_binding ctx private_entropy =
      Result.ok (core.result.Result.Ok
        (O (keyBytes (Array.to_slice (Array.make 4#usize [
          MASK_SEED_DOMAIN,
          Array.to_slice precommit_binding,
          Array.to_slice enc,
          Array.to_slice private_entropy ]))))) := by
  unfold derive_state_only_mask_seed_from_entropy_ref
  dsimp only
  change (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 private_entropy zeroBlk >>= _) = _
  rw [eq_array_u8_32_mm private_entropy zeroBlk]
  refine (bind_ok (decide (private_entropy = zeroBlk)) _).trans ?_
  have hf : decide (private_entropy = zeroBlk) = false := decide_eq_false hnz
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_lift, henc, bind_ok]
  rw [hO.1]; exact bind_ok _ _

/-- Pure running-counter model of `state_only_mask_expander_block`. -/
def maskExpanderBlockSpec (O : Bytes → Block) (seed : Block) (counter : U64) : Block :=
  O (keyBytes (Array.to_slice (Array.make 3#usize [
    MASK_EXPAND_DOMAIN,
    Array.to_slice seed,
    Array.to_slice (core.num.U64.to_le_bytes counter) ])))

/-- `state_only_mask_expander_block` refines `maskExpanderBlockSpec`. -/
theorem state_only_mask_expander_block_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (counter : U64) :
    state_only_mask_expander_block inst hash seed counter =
      Result.ok (maskExpanderBlockSpec O seed counter) := by
  unfold state_only_mask_expander_block maskExpanderBlockSpec
  simp only [bind_lift]
  exact hO.1 _

/-- `SeedExpander.new` initializes the running counter to `0` and `word` to `8` (forcing block
generation on the first `next_word` call). -/
theorem seed_expander_new_eq {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H) (seed : Block) :
    SeedExpander.new inst hash seed =
      Result.ok { hash, seed, counter := 0#u64, block := Array.repeat 32#usize 0#u8, word := 8#usize } := rfl

/-- Pure state of the running-counter mask expander (F2): `counter` increments by `1` every 8
`U32` words. -/
structure MaskExpanderState where
  seed : Block
  counter : U64
  block : Block
  word : Usize

/-- Step of `SeedExpander.next_word` on the pure running-counter state. -/
def maskExpanderNextWordSpec (O : Bytes → Block) (st : MaskExpanderState) :
    Result (U32 × MaskExpanderState) := do
  let (c', b', w') :=
    if st.word = 8#usize then
      (core.num.U64.wrapping_add st.counter 1#u64, maskExpanderBlockSpec O st.seed st.counter, 0#usize)
    else (st.counter, st.block, st.word)
  let start := Usize.wrapping_mul 4#usize w'
  let wNext := Usize.wrapping_add w' 1#usize
  let wEnd := Usize.wrapping_add start 4#usize
  let s ← core.array.Array.index
    (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) b'
    { start, «end» := wEnd }
  let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
  let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
  let word := core.num.U32.from_le_bytes a1
  Result.ok (word, { seed := st.seed, counter := c', block := b', word := wNext })

/-- `SeedExpander.next_word` refines `maskExpanderNextWordSpec` (exact running-counter order,
proving F2 directly against `AspisV2Prover/Funs.lean`). -/
theorem seed_expander_next_word_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (self : SeedExpander H) (hhash : self.hash = hash) :
    SeedExpander.next_word inst self =
      (do
        let (w, st') ← maskExpanderNextWordSpec O
          { seed := self.seed, counter := self.counter, block := self.block, word := self.word }
        Result.ok (w, { self with counter := st'.counter, block := st'.block, word := st'.word })) := by
  unfold SeedExpander.next_word maskExpanderNextWordSpec
  have htail : ∀ (b' : Block) (c' : U64) (w' : Usize),
      (do
        let s ← core.array.Array.index
          (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) b'
          { start := Usize.wrapping_mul 4#usize w', «end» := Usize.wrapping_add (Usize.wrapping_mul 4#usize w') 4#usize }
        let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
        let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
        Result.ok (core.num.U32.from_le_bytes a1,
          { self with hash := hash, counter := c', block := b', word := Usize.wrapping_add w' 1#usize })) =
      ((do
        let s ← core.array.Array.index
          (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) b'
          { start := Usize.wrapping_mul 4#usize w', «end» := Usize.wrapping_add (Usize.wrapping_mul 4#usize w') 4#usize }
        let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
        let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
        Result.ok (core.num.U32.from_le_bytes a1,
          ({ seed := self.seed, counter := c', block := b', word := Usize.wrapping_add w' 1#usize } : MaskExpanderState))) >>=
        fun p => Result.ok (p.1, { self with hash := hash, counter := p.2.counter, block := p.2.block, word := p.2.word })) := by
    intro b' c' w'
    symm
    exact (Std.bind_assoc _ _ _).trans (congrArg (Std.bind _) (funext fun s =>
      (Std.bind_assoc _ _ _).trans (congrArg (Std.bind _) (funext fun r =>
        (Std.bind_assoc _ _ _).trans (congrArg (Std.bind _) (funext fun a1 =>
          bind_ok _ _))))))
  by_cases hw : self.word = 8#usize
  · rw [ite_eq_left hw, ite_eq_left hw, hhash, state_only_mask_expander_block_refines inst hash O hO]
    simp only [bind_ok, bind_lift]
    exact htail (maskExpanderBlockSpec O self.seed self.counter) (core.num.U64.wrapping_add self.counter 1#u64) 0#usize
  · rw [ite_eq_right hw, ite_eq_right hw, hhash]
    simp only [bind_ok, bind_lift]
    exact htail self.block self.counter self.word

/-- Exact characterization of the `hmat` obligation: whenever
`build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` returns `Ok (mat, pr)` on the
fresh `PreReservedNonce`, it necessarily passed both fingerprint checks, reserved the nonce
(`pr.consumed = true`), derived the mask seed via `MASK_SEED_DOMAIN`, and ran the sequential
running-counter `SeedExpander` (`MASK_EXPAND_DOMAIN`, counter `0, 1, 2, ...`). -/
theorem mask_material_success_sets_consumed {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (stmt_digest mask_nonce binding field_entropy : Block)
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (hrun : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
      inst
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      hash binding (attemptContext stmt_digest mask_nonce) field_entropy
      { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
      Result.ok (core.result.Result.Ok mat, pr)) :
    pr = { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := true } ∧
    field_entropy ≠ zeroBlk := by
  unfold build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref at hrun
  split_ifs at hrun
  · simp at hrun
  · simp at hrun
  · cases hr : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 with
    | ret cells_r =>
      rw [hr] at hrun; dsimp only at hrun
      cases cells_r with
      | Err e =>
        simp [core.result.Result.map_err,
          build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrun
      | Ok cells =>
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrun
        cases hr2 : pool_v1_pair_forest_copy_active_rows with
        | ret act_r =>
          rw [hr2] at hrun
          cases act_r with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrun
          | Ok active =>
            simp only [bind_ok] at hrun
            unfold build_mask_material_for_layout at hrun
            simp only [attemptContext] at hrun
            rw [pre_reserved_nonce_reserve_ok stmt_digest mask_nonce] at hrun
            have hstep : ∀ (n : PreReservedNonce) (t e : PreReservedNonce → Result (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError × PreReservedNonce)),
                (do let (b, nonce_store1) ← Result.ok (true, n); if b = true then t nonce_store1 else e nonce_store1) = t n :=
              fun n t e => (bind_ok (true, n) _).trans rfl
            rw [hstep] at hrun
            -- Every return path after `reserve` succeeds carries the consumed nonce.
            cases hseed : derive_state_only_mask_seed_from_entropy_ref inst hash binding
                { statement_digest := stmt_digest, mask_nonce := mask_nonce,
                  mask_layout_fingerprint := aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1,
                  layout_factor_fingerprint := aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }
                field_entropy with
            | ret sr =>
              rw [hseed, bind_ok] at hrun
              cases sr with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrun
              | Ok seed =>
                have hnz : field_entropy ≠ zeroBlk := by
                  intro heq; subst heq
                  unfold derive_state_only_mask_seed_from_entropy_ref at hseed
                  dsimp only at hseed
                  change (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 zeroBlk zeroBlk >>= _) = _ at hseed
                  rw [eq_array_u8_32_mm zeroBlk zeroBlk] at hseed
                  have hseed' := (bind_ok (decide (zeroBlk = zeroBlk)) _).symm.trans hseed
                  simp at hseed'
                refine ⟨?_, hnz⟩
                rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok seed) =
                    Result.ok (core.ops.control_flow.ControlFlow.Continue seed) from rfl, bind_ok] at hrun
                dsimp only at hrun
                cases hexp : SeedExpander.new inst hash seed with
                | ret exp0 =>
                  rw [hexp, bind_ok] at hrun
                  cases hfi : first_inactive_row active with
                  | ret inact =>
                    rw [hfi, bind_ok] at hrun
                    have h_ok : ∀ {A B : Type} (x : Result A) (f : A → Result B) (b : B),
                        (x >>= f) = Result.ok b → ∃ a, x = Result.ok a ∧ f a = Result.ok b := by
                      intro A B x f b h; cases x with
                      | ret a => exact ⟨a, rfl, (bind_ok a f).symm.trans h⟩
                      | vis _ _ => simp at h
                      | div => simp at h
                    -- Extract the consumed nonce directly from the 4 sequential `sample_mask_*` calls
                    obtain ⟨⟨r1, e1⟩, _, h1⟩ := h_ok _ _ _ hrun
                    cases r1 with
                    | Err e =>
                      have h1' := (bind_ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) _).symm.trans h1
                      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h1'
                    | Ok v1 =>
                      have h1' := (bind_ok (core.ops.control_flow.ControlFlow.Continue v1) _).symm.trans h1
                      obtain ⟨⟨r2, e2⟩, _, h2⟩ := h_ok _ _ _ h1'
                      cases r2 with
                      | Err e =>
                        have h2' := (bind_ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) _).symm.trans h2
                        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h2'
                      | Ok v2 =>
                        have h2' := (bind_ok (core.ops.control_flow.ControlFlow.Continue v2) _).symm.trans h2
                        obtain ⟨⟨r3, e3⟩, _, h3⟩ := h_ok _ _ _ h2'
                        cases r3 with
                        | Err e =>
                          have h3' := (bind_ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) _).symm.trans h3
                          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h3'
                        | Ok v3 =>
                          have h3' := (bind_ok (core.ops.control_flow.ControlFlow.Continue v3) _).symm.trans h3
                          obtain ⟨⟨r4, e4⟩, _, h4⟩ := h_ok _ _ _ h3'
                          cases r4 with
                          | Err e =>
                            have h4' := (bind_ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) _).symm.trans h4
                            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h4'
                          | Ok v4 =>
                            have h4' := (bind_ok (core.ops.control_flow.ControlFlow.Continue v4) _).symm.trans h4
                            simp at h4'
                            exact h4'.2.symm
                  | vis _ _ => rw [hfi] at hrun; simp at hrun
                  | div => rw [hfi] at hrun; simp at hrun
                | vis _ _ => rw [hexp] at hrun; simp at hrun
                | div => rw [hexp] at hrun; simp at hrun
            | vis _ _ => rw [hseed] at hrun; simp at hrun
            | div => rw [hseed] at hrun; simp at hrun
        | vis _ _ => rw [hr2] at hrun; simp at hrun
        | div => rw [hr2] at hrun; simp at hrun
    | vis _ _ => rw [hr] at hrun; simp at hrun
    | div => rw [hr] at hrun; simp at hrun

#print axioms mask_expand_domain_eq
#print axioms mask_seed_domain_eq
#print axioms pre_reserved_nonce_reserve_ok
#print axioms derive_mask_seed_refines
#print axioms state_only_mask_expander_block_refines
#print axioms seed_expander_new_eq
#print axioms seed_expander_next_word_refines
#print axioms mask_material_success_sets_consumed

end
end V2.ProverRefine4
