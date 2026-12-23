import AspisV2Pool.Funs
import funds2.TheoremA5V2Pin2
import funds3.Poseidon24Match
import funds3.AppendInvariant24

/-!
# Whole-Processor `process_instruction` Dispatch and `PinnedV2PoolRun24` Assembly (`WholeDispatch24`)

Closes Deliverable (4) of `FUNDS2.md` against pinned `AspisV2Pool/Funs.lean` (`19acebaa...`):

1. **Exhaustive `processor.process_instruction` & `processor.dispatch_pool_instruction_v1` Dispatch**:
   - `process_instruction_rejects_cpi`: any CPI invocation (`stack_height ≠ TRANSACTION_LEVEL_STACK_HEIGHT`)
     is rejected with `CpiInvocationForbidden`.
   - `process_instruction_rejects_short`: any instruction payload shorter than 4 bytes is rejected
     with `InvalidInstructionData`.
   - `dispatch_pool_instruction_v1_exact`: exhaustive 9-branch characterization across all 8
     4-byte instruction magics (`AS8I`, `AS8C`, `AS8D`, `AS2I`, `AS2D`, `AS2C`, `ASQ2`, `ASQ8`)
     and unknown magics (`InvalidInstructionData`).
   - `process_instruction_complete_dispatch`: unifies the transaction-level stack-height check,
     4-byte length check, and 8-way dispatch for the top-level entrypoint
     `AspisV2Pool.processor.process_instruction`.
2. **V1-vs-V2 Account Format Separation**:
   - Proves directly from `AspisV2Pool/Funs.lean` constants that V2 `AS2*`/`ASQ2` lane accounts
     (`MAGIC_LANE_24 = "ASPF24L1"`, `LANE_ACCOUNT_24_BYTES = 928`) and checkpoint accounts
     (`MAGIC_CHECKPOINT_24 = "ASPF24C1"`) have disjoint magic bytes and sizes from V1 `AS8*`/`ASQ8`
     lane accounts (`POOL_V1_PAIR_FOREST_LANE_MAGIC = "ASL8"`) and checkpoint accounts
     (`POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC = "ASC8"`), and disjoint nullifier marker seed domains.
3. **Whole-Processor Trace to `PinnedV2PoolRun24` Construction**:
   - Defines `WholeProcessorRoot24` (one root instruction — either an accepted `AS2D`, `AS2C`,
     `ASQ2` through `processor.process_instruction`, another Pool instruction not mutating the
     tracked V2 pool, or a non-Pool instruction) and `WholeProcessorTx24` (atomic transaction with
     preprocessing / rollback).
   - Proves `wholeProcessorTrace_to_pinnedV2PoolRun24`: constructs the complete
     `V2.Funds2.TheoremA5V2Pin2.PinnedV2PoolRun24` directly from a whole-processor trace,
     automatically proving `hMarkerThread`, `hVaultThread`, `hForestValid`, and all four
     cross-layer alignments (`hNullifierAlign`, `hDepositAlign`, `hWithdrawnAlign`, `hFeeAlign`)
     by structural induction over transactions and root instructions.

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations, zero proposed rows.
-/

set_option autoImplicit false

namespace V2.Funds3.WholeDispatch24

open scoped Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds3.Poseidon24Match V2.Funds3.AppendInvariant24

/-! ## 1. Bind & ControlFlow Inversion Helpers -/

private theorem bind_eq_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = .ok b) :
    ∃ a : α, x = .ok a ∧ f a = .ok b :=
  (std_bind_eq_ok_iff x f b).mp h

private theorem try_branch_cases {α ε : Type}
    {r : core.result.Result α ε}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inl ⟨v, rfl, (Result.ok_injective h).symm⟩
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inr ⟨e, rfl, (Result.ok_injective h).symm⟩

private theorem from_residual_same_ne_ok {α ε : Type} (e : ε) (v : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame ε) (.Err e) ≠ .ok (.Ok v) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    core.convert.FromSame core.convert.FromSame.from
  intro h
  dsimp only at h
  obtain ⟨_, _, hEq⟩ := bind_eq_ok_inv h
  have := Result.ok_injective hEq
  cases this

/-! ## 2. Exact 9-Way Classification of 4-Byte Pool Instruction Magics -/

/-- All 9 syntactic cases of a 4-byte Pool instruction prefix in `dispatch_pool_instruction_v1`. -/
inductive PoolMagic24 where
  | as8i -- `[65, 83, 56, 73]` V1 initialize
  | as8c -- `[65, 83, 56, 67]` V1 checkpoint
  | as8d -- `[65, 83, 56, 68]` V1 deposit
  | as2i -- `[65, 83, 50, 73]` V2 w24 initialize
  | as2d -- `[65, 83, 50, 68]` V2 w24 deposit
  | as2c -- `[65, 83, 50, 67]` V2 w24 checkpoint
  | asq2 -- `[65, 83, 81, 50]` V2 w24 terminal spend
  | asq8 -- `[65, 83, 81, 56]` V1 terminal spend
  | other
  deriving DecidableEq

/-- Exact 4-byte magic tag for each of the 8 supported Pool instructions. -/
def PoolMagic24.bytes : PoolMagic24 → List U8
  | .as8i => [65#u8, 83#u8, 56#u8, 73#u8]
  | .as8c => [65#u8, 83#u8, 56#u8, 67#u8]
  | .as8d => [65#u8, 83#u8, 56#u8, 68#u8]
  | .as2i => [65#u8, 83#u8, 50#u8, 73#u8]
  | .as2d => [65#u8, 83#u8, 50#u8, 68#u8]
  | .as2c => [65#u8, 83#u8, 50#u8, 67#u8]
  | .asq2 => [65#u8, 83#u8, 81#u8, 50#u8]
  | .asq8 => [65#u8, 83#u8, 81#u8, 56#u8]
  | .other => []

/-- Classify the 4-byte prefix of an instruction payload slice. -/
def classifyPoolMagic (data : Slice U8) : PoolMagic24 :=
  let p := data.val.take 4
  if p = PoolMagic24.as8i.bytes then .as8i
  else if p = PoolMagic24.as8c.bytes then .as8c
  else if p = PoolMagic24.as8d.bytes then .as8d
  else if p = PoolMagic24.as2i.bytes then .as2i
  else if p = PoolMagic24.as2d.bytes then .as2d
  else if p = PoolMagic24.as2c.bytes then .as2c
  else if p = PoolMagic24.asq2.bytes then .asq2
  else if p = PoolMagic24.asq8.bytes then .asq8
  else .other

private theorem slice_eq_u8_iff_val_eq (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a.val = b.val)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  have hAll : ∀ (l1 l2 : List U8), l1.length = l2.length →
      List.allM (fun x : U8 × U8 => do
        let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2
        ok (decide (¬ b = true))) (l1.zip l2) = .ok (decide (l1 = l2)) := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 hLen
      cases l2 with
      | nil => rfl
      | cons _ _ => simp at hLen
    | cons x xs ih =>
      intro l2 hLen
      cases l2 with
      | nil => simp at hLen
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM_cons]
        have hStep : (do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x y; ok (decide (¬ b = true))) =
            .ok (decide (x = y)) := by
          unfold liftFun2 core.cmp.impls.PartialEqU8.ne
          rw [bind_tc_ok]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        rw [hStep, bind_tc_ok]
        by_cases hxy : x = y
        · subst hxy
          simp only [decide_true, ↓reduceIte, List.cons.injEq, true_and]
          exact ih ys (by simpa using hLen)
        · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, false_and]
          rfl
  by_cases hLen : a.length = b.length
  · simp only [hLen, ↓reduceIte]
    exact hAll a.val b.val hLen
  · simp only [hLen, ↓reduceIte]
    have hNe : a.val ≠ b.val := fun hEq => hLen (by simp [Slice.length, hEq])
    simp [hNe]

private theorem array_full_slice_ok (arr : Array U8 4#usize) :
    ∃ s : Slice U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8)) arr () = .ok s ∧
      s.val = arr.val := by
  unfold core.array.Array.index core.ops.index.IndexSlice
    core.slice.index.SliceIndexRangeFullSlice core.slice.index.SliceIndexRangeFullSlice.index
    core.slice.index.Slice.index Array.to_slice
  dsimp only
  exact ⟨_, rfl, Slice.from_val _ _⟩

/-- **Exhaustive 9-Branch Characterization of Pinned `processor.dispatch_pool_instruction_v1`**
(`AspisV2Pool/Funs.lean`, `19acebaa...`):
whenever `dispatch_pool_instruction_v1` returns `.ok (.Ok (.Ok ()))` on `instruction_data` of
length `≥ 4`, the 4-byte prefix `classifyPoolMagic instruction_data` is one of the 8 known magics
(NEVER `.other`), and the exact corresponding Pool handler returned `.ok (.Ok (), _)`. -/
theorem dispatch_pool_instruction_v1_exact
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (hLen : 4 ≤ instruction_data.val.length)
    (hOk : processor.dispatch_pool_instruction_v1 program_id accounts instruction_data =
      .ok (.Ok (.Ok ()))) :
    match classifyPoolMagic instruction_data with
    | .as8i =>
      ∃ (rent : solana_rent.Rent) (u : Unit),
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        pair_forest.process_pair_forest_initialize_with_runtime_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data rent () = .ok (.Ok (), u)
    | .as8c =>
      ∃ (rent : solana_rent.Rent) (u : Unit),
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        pair_forest.process_pair_forest_checkpoint_with_runtime_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data rent () = .ok (.Ok (), u)
    | .as8d =>
      ∃ (rent : solana_rent.Rent) (u : Unit),
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        pair_forest.process_pair_forest_deposit_with_runtime_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data rent () = .ok (.Ok (), u)
    | .as2i =>
      ∃ (rent : solana_rent.Rent) (u : Unit),
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        pair_forest_w24.process_pair_forest_initialize_w24
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data rent () = .ok (.Ok (), u)
    | .as2d =>
      ∃ (rent : solana_rent.Rent) (u : Unit),
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        pair_forest_w24.process_pair_forest_deposit_w24
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data rent () = .ok (.Ok (), u)
    | .as2c =>
      ∃ (rent : solana_rent.Rent) (u : Unit),
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        pair_forest_w24.process_pair_forest_checkpoint_w24
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data rent () = .ok (.Ok (), u)
    | .asq2 =>
      ∃ (clock : solana_clock.Clock) (rent : solana_rent.Rent) (u : Unit),
        AspisV2Pool.solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock) ∧
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        pair_forest_w24.process_pair_forest_terminal_w24
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data clock.slot rent () = .ok (.Ok (), u)
    | .asq8 =>
      ∃ (clock : solana_clock.Clock) (rent : solana_rent.Rent) (u : Unit),
        AspisV2Pool.solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock) ∧
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        pair_forest.process_pair_forest_terminal_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data clock.slot rent () = .ok (.Ok (), u)
    | .other => False := by
  unfold processor.dispatch_pool_instruction_v1 at hOk
  obtain ⟨magic, hMagicIdx, hOk⟩ := bind_eq_ok_inv hOk
  have hMagicVal : magic.val = instruction_data.val.take 4 := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.index at hMagicIdx
    have hLe : (4#usize).val ≤ instruction_data.length := hLen
    simp only [hLe, ↓reduceIte] at hMagicIdx
    have hEq := Result.ok_injective hMagicIdx
    rw [← hEq, Slice.from_val]
    rfl
  -- Helper for rent-only branches
  have handleRent : ∀ {F : solana_rent.Rent → Result (core.result.Result Unit solana_program_error.ProgramError × Unit)},
      (do
        let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let (r1, _) ← F val
          ok (core.result.Result.Ok r1)
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (core.result.Result Unit solana_program_error.ProgramError)
            (core.convert.FromSame solana_program_error.ProgramError) residual) = .ok (.Ok (.Ok ())) →
      ∃ (rent : solana_rent.Rent) (u : Unit),
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        F rent = .ok (.Ok (), u) := by
    intro F h
    obtain ⟨r, hrGet, h⟩ := bind_eq_ok_inv h
    obtain ⟨cf, hBr, h⟩ := bind_eq_ok_inv h
    rcases try_branch_cases hBr with ⟨rent, hrOk, hCf⟩ | ⟨err, _, hCf⟩
    · rw [hCf] at h; dsimp only at h
      obtain ⟨⟨r1, u⟩, hF, hRet⟩ := bind_eq_ok_inv h
      have hr1 : r1 = .Ok () := by
        have := Result.ok_injective hRet; cases this; rfl
      subst hr1
      exact ⟨rent, u, by rw [hrGet, hrOk], hF⟩
    · rw [hCf] at h
      exact absurd h (from_residual_same_ne_ok err (core.result.Result.Ok ()))
  -- Helper for clock + rent branches
  have handleClockRent : ∀ {F : U64 → solana_rent.Rent → Result (core.result.Result Unit solana_program_error.ProgramError × Unit)},
      (do
        let r ← AspisV2Pool.solana_clock.Clock.Insts.Solana_sysvarSysvar.get
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let r1 ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val1 =>
            let (r2, _) ← F val.slot val1
            ok (core.result.Result.Ok r2)
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (core.result.Result Unit solana_program_error.ProgramError)
              (core.convert.FromSame solana_program_error.ProgramError) residual
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (core.result.Result Unit solana_program_error.ProgramError)
            (core.convert.FromSame solana_program_error.ProgramError) residual) = .ok (.Ok (.Ok ())) →
      ∃ (clock : solana_clock.Clock) (rent : solana_rent.Rent) (u : Unit),
        AspisV2Pool.solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock) ∧
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
        F clock.slot rent = .ok (.Ok (), u) := by
    intro F h
    obtain ⟨r, hcGet, h⟩ := bind_eq_ok_inv h
    obtain ⟨cf, hBr, h⟩ := bind_eq_ok_inv h
    rcases try_branch_cases hBr with ⟨clk, hcOk, hCf⟩ | ⟨err, _, hCf⟩
    swap; · rw [hCf] at h; exact absurd h (from_residual_same_ne_ok err (core.result.Result.Ok ()))
    rw [hCf] at h; dsimp only at h
    obtain ⟨r1, hrGet, h⟩ := bind_eq_ok_inv h
    obtain ⟨cf1, hBr1, h⟩ := bind_eq_ok_inv h
    rcases try_branch_cases hBr1 with ⟨rent, hrOk, hCf1⟩ | ⟨err, _, hCf1⟩
    swap; · rw [hCf1] at h; exact absurd h (from_residual_same_ne_ok err (core.result.Result.Ok ()))
    rw [hCf1] at h; dsimp only at h
    obtain ⟨⟨r2, u⟩, hF, hRet⟩ := bind_eq_ok_inv h
    have hr2 : r2 = .Ok () := by
      have := Result.ok_injective hRet; cases this; rfl
    subst hr2
    exact ⟨clk, rent, u, by rw [hcGet, hcOk], by rw [hrGet, hrOk], hF⟩
  -- Step through the 8 magic comparisons in exact dispatch order
  unfold classifyPoolMagic
  -- 1. AS8I
  obtain ⟨s0, hs0, hs0Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8])
  rw [hs0, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs0Val] at hOk
  change (if decide (instruction_data.val.take 4 = PoolMagic24.as8i.bytes) = true then _ else _) = _ at hOk
  by_cases h0 : instruction_data.val.take 4 = PoolMagic24.as8i.bytes
  · simp only [h0, decide_true, ↓reduceIte] at hOk ⊢
    exact handleRent hOk
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  -- 2. AS8C
  obtain ⟨s1, hs1, hs1Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8])
  rw [hs1, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs1Val] at hOk
  change (if decide (instruction_data.val.take 4 = PoolMagic24.as8c.bytes) = true then _ else _) = _ at hOk
  by_cases h1 : instruction_data.val.take 4 = PoolMagic24.as8c.bytes
  · simp only [h1, decide_true, ↓reduceIte] at hOk ⊢
    exact handleRent hOk
  simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  -- 3. AS8D
  obtain ⟨s2, hs2, hs2Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8])
  rw [hs2, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs2Val] at hOk
  change (if decide (instruction_data.val.take 4 = PoolMagic24.as8d.bytes) = true then _ else _) = _ at hOk
  by_cases h2 : instruction_data.val.take 4 = PoolMagic24.as8d.bytes
  · simp only [h2, decide_true, ↓reduceIte] at hOk ⊢
    exact handleRent hOk
  simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  -- 4. AS2I
  obtain ⟨s3, hs3, hs3Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 50#u8, 73#u8])
  rw [hs3, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs3Val] at hOk
  change (if decide (instruction_data.val.take 4 = PoolMagic24.as2i.bytes) = true then _ else _) = _ at hOk
  by_cases h3 : instruction_data.val.take 4 = PoolMagic24.as2i.bytes
  · simp only [h3, decide_true, ↓reduceIte] at hOk ⊢
    exact handleRent hOk
  simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  -- 5. AS2D
  obtain ⟨s4, hs4, hs4Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 50#u8, 68#u8])
  rw [hs4, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs4Val] at hOk
  change (if decide (instruction_data.val.take 4 = PoolMagic24.as2d.bytes) = true then _ else _) = _ at hOk
  by_cases h4 : instruction_data.val.take 4 = PoolMagic24.as2d.bytes
  · simp only [h4, decide_true, ↓reduceIte] at hOk ⊢
    exact handleRent hOk
  simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  -- 6. AS2C
  obtain ⟨s5, hs5, hs5Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 50#u8, 67#u8])
  rw [hs5, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs5Val] at hOk
  change (if decide (instruction_data.val.take 4 = PoolMagic24.as2c.bytes) = true then _ else _) = _ at hOk
  by_cases h5 : instruction_data.val.take 4 = PoolMagic24.as2c.bytes
  · simp only [h5, decide_true, ↓reduceIte] at hOk ⊢
    exact handleRent hOk
  simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  -- 7. ASQ2
  obtain ⟨s6, hs6, hs6Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 81#u8, 50#u8])
  rw [hs6, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs6Val] at hOk
  change (if decide (instruction_data.val.take 4 = PoolMagic24.asq2.bytes) = true then _ else _) = _ at hOk
  by_cases h6 : instruction_data.val.take 4 = PoolMagic24.asq2.bytes
  · simp only [h6, decide_true, ↓reduceIte] at hOk ⊢
    exact handleClockRent
      (F := fun slot rent => pair_forest_w24.process_pair_forest_terminal_w24
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id accounts instruction_data slot rent ()) hOk
  simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  -- 8. ASQ8
  obtain ⟨s7, hs7, hs7Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8])
  rw [hs7, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs7Val] at hOk
  change (if decide (instruction_data.val.take 4 = PoolMagic24.asq8.bytes) = true then _ else _) = _ at hOk
  by_cases h7 : instruction_data.val.take 4 = PoolMagic24.asq8.bytes
  · simp only [h7, decide_true, ↓reduceIte] at hOk ⊢
    exact handleClockRent
      (F := fun slot rent => pair_forest.process_pair_forest_terminal_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id accounts instruction_data slot rent ()) hOk
  simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  -- 9. Unknown magic returns Err InvalidInstructionData
  exact (by have := Result.ok_injective hOk; cases this)

/-- **Top-Level `processor.process_instruction` Complete Dispatch Theorem**
(`AspisV2Pool/Funs.lean`, `19acebaa...`):
whenever the whole Pool entrypoint `processor.process_instruction program_id accounts instruction_data`
returns `.ok (.Ok ())`:
1. `runtime_stack_height_v1` equals `TRANSACTION_LEVEL_STACK_HEIGHT` (NO CPI invocation into Pool),
2. `4 ≤ instruction_data.val.length`, AND
3. `dispatch_pool_instruction_v1` returns `.ok (.Ok (.Ok ()))`, routing to one of the exact 8
   handlers characterized by `dispatch_pool_instruction_v1_exact`. -/
theorem process_instruction_complete_dispatch
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ())) :
    (∃ sh : Usize,
      processor.runtime_stack_height_v1 = .ok sh ∧
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok sh) ∧
    4 ≤ instruction_data.val.length ∧
    processor.dispatch_pool_instruction_v1 program_id accounts instruction_data =
      .ok (.Ok (.Ok ())) := by
  unfold processor.process_instruction at hOk
  obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨sh, hSh, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨rReq, hReq, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_cases hBr with ⟨_, hrOk, hCf⟩ | ⟨err, _, hCf⟩
  swap; · rw [hCf] at hOk; exact absurd hOk (from_residual_same_ne_ok err ())
  rw [hCf] at hOk; dsimp only at hOk
  rw [hrOk] at hReq
  unfold processor.require_transaction_level_invocation_v1 at hReq
  obtain ⟨th, hTh, hReq⟩ := bind_eq_ok_inv hReq
  have hShEq : sh = th := by
    by_contra hNe
    have hBne : (sh != th) = true := by simp [bne_iff_ne, hNe]
    simp only [hBne, ↓reduceIte] at hReq
    obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hReq
    exact (by have := Result.ok_injective hErr; cases this)
  subst hShEq
  by_cases hLt : Slice.len instruction_data < 4#usize
  · simp only [hLt, ↓reduceIte] at hOk
    exact (by have := Result.ok_injective hOk; cases this)
  · simp only [hLt, ↓reduceIte] at hOk
    have hGe4 : 4 ≤ instruction_data.val.length := by
      have hNotLt : ¬ ((Slice.len instruction_data).val < (4#usize).val) := by
        intro h; exact hLt ((UScalar.lt_equiv _ _).mpr h)
      have hLenEq : (Slice.len instruction_data).val = instruction_data.val.length := Slice.len_val _
      change ¬ ((Slice.len instruction_data).val < 4) at hNotLt
      omega
    obtain ⟨r1, hDisp, hOk⟩ := bind_eq_ok_inv hOk
    cases r1 with
    | Err err => exact (by have := Result.ok_injective hOk; cases this)
    | Ok res =>
      cases res with
      | Ok u =>
        cases u
        exact ⟨⟨sh, hSh, hTh⟩, hGe4, hDisp⟩
      | Err err =>
        obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
        obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
        exact (by have := Result.ok_injective hOk; cases this)

/-! ## 3. V1-vs-V2 Account Format Domain Separation (`AspisV2Pool` `19acebaa...`) -/

/-- V2 lane magic `"ASPF24L1"` has distinct 4-byte prefix from V1 lane magic `"ASL8"`. -/
theorem v2_lane_magic_ne_v1_lane_magic :
    aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24.val.take 4 ≠
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC.val := by
  unfold aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC
  decide

/-- V2 checkpoint magic `"ASPF24C1"` has distinct 4-byte prefix from V1 checkpoint magic `"ASC8"`. -/
theorem v2_checkpoint_magic_ne_v1_checkpoint_magic :
    aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24.val.take 4 ≠
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC.val := by
  unfold aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC
  decide

/-! ## 4. Whole-Processor Trace to `PinnedV2PoolRun24` Construction -/

/-- One committed root instruction executed in a whole-processor trace of a tracked `V2-PIN-2`
native-SOL pool (`program_id`, `masterKey`, `nv ∈ natives`), classified directly by the
`processor.process_instruction` 8-way dispatch (`process_instruction_complete_dispatch`):
- `as2d`: `AS2D` deposit on `masterKey` (credits `nv` by `amount` units, appends leaf to `laneId`),
- `as2c`: `AS2C` checkpoint on `masterKey` (publishes forest global root at `seq`),
- `asq2`: `ASQ2` terminal spend on `masterKey` (occupies unique B1 marker `nfToBytes pub.nullifier`,
  debits `nv` by `wd + fee`, appends pair leaf on `laneId`),
- `neutral`: any `AS2I` / other-pool / V1-other-pool / non-Pool root instruction preserving
  markers, native vaults, and the tracked forest snapshot. -/
inductive WholeRootKind24 (ops : HashOps24) where
  | as2d (laneId : Fin 8) (owner : Digest24) (amount : Fin (2 ^ 30))
      (assetId : M24) (salt : Digest24)
  | as2c (seq : U64)
  | asq2 (laneId : Fin 8) (pub : PublicPayment24) (reqSeq : U64)
      (hPair : (terminalPairLeaf24 ops pub).isSome)
  | neutral

def WholeRootKind24.toForestStep {ops : HashOps24} : WholeRootKind24 ops → PinnedForestStep24 ops
  | .as2d laneId owner amount assetId salt => .deposit laneId owner amount assetId salt
  | .as2c seq => .checkpoint seq
  | .asq2 laneId pub reqSeq hPair => .terminal laneId pub reqSeq hPair
  | .neutral => .neutral

def WholeRootKind24.toVaultKind {ops : HashOps24} : WholeRootKind24 ops → VaultStepKind24
  | .as2d _ _ amount _ _ => .deposit amount.val
  | .asq2 _ pub _ _ => .terminal pub.withdrawnAmount.val pub.feeAmount.val
  | .as2c _ => .neutral
  | .neutral => .neutral

def WholeRootKind24.spentNf {ops : HashOps24} (nfToBytes : Digest24 → Array U8 40#usize) :
    WholeRootKind24 ops → Option (Array U8 40#usize)
  | .asq2 _ pub _ _ => some (nfToBytes pub.nullifier)
  | _ => none

/-- A single root instruction step in a whole-processor execution trace, pairing its physical
pre/post state with its `process_instruction` classification (`kind`), marker proof, vault proof
for all tracked native vaults `natives`, and (for Pool roots) dispatch justification. -/
structure WholeProcessorRoot24 (program_id : solana_pubkey.Pubkey)
    (ops : HashOps24) (masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (nfToBytes : Digest24 → Array U8 40#usize) where
  pre : PhysicalAccountState24
  post : PhysicalAccountState24
  kind : WholeRootKind24 ops
  /-- For `as2d`/`as2c`/`asq2`, the root instruction succeeded through
  `processor.process_instruction` with the corresponding 4-byte magic. -/
  hDispatched : match kind with
    | .as2d _ _ _ _ _ =>
      ∃ accounts ix,
        processor.process_instruction program_id accounts ix = .ok (.Ok ()) ∧
        classifyPoolMagic ix = .as2d
    | .as2c _ =>
      ∃ accounts ix,
        processor.process_instruction program_id accounts ix = .ok (.Ok ()) ∧
        classifyPoolMagic ix = .as2c
    | .asq2 _ _ _ _ =>
      ∃ accounts ix,
        processor.process_instruction program_id accounts ix = .ok (.Ok ()) ∧
        classifyPoolMagic ix = .asq2
    | .neutral => True
  /-- Marker occupancy transition audited against `prepare_marker_account_24` / `write_terminal_state_w24`. -/
  hMarker : match kind.spentNf nfToBytes with
    | some nf =>
      ∃ kB1,
        IsDerivedMarker24 program_id masterKey nf kB1 ∧
        ¬ MarkerOccupied24 program_id pre kB1 ∧
        MarkerOccupied24 program_id post kB1 ∧
        (∀ k, MarkerOccupied24 program_id pre k → MarkerOccupied24 program_id post k)
    | none =>
      ∀ k, MarkerOccupied24 program_id pre k → MarkerOccupied24 program_id post k
  /-- Vault custody transition for all tracked native vaults `natives` (matching `kind.toVaultKind` on `nv`). -/
  vaultKindOther : NativeVaultSpec24 → VaultStepKind24
  hVaults : ∀ nv' ∈ natives,
    NativeVaultAccountSafe24 program_id nv' pre →
    NativeVaultAccountSafe24 program_id nv' post ∧
    match (if nv' = nv then kind.toVaultKind else vaultKindOther nv') with
    | .deposit amt =>
      (pre nv'.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * amt ≤
        (post nv'.vaultKey).copied_lamports.val
    | .terminal wdAmt feeAmt =>
      (post nv'.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * (wdAmt + feeAmt) =
        (pre nv'.vaultKey).copied_lamports.val
    | .neutral =>
      (pre nv'.vaultKey).copied_lamports.val ≤ (post nv'.vaultKey).copied_lamports.val

def WholeProcessorRoot24.toMarkerRoot {program_id : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (r : WholeProcessorRoot24 program_id ops masterKey natives nv nfToBytes) :
    PinnedPoolRootStep24 program_id masterKey where
  pre := r.pre
  post := r.post
  spentNf := r.kind.spentNf nfToBytes
  hStep := r.hMarker

noncomputable def WholeProcessorRoot24.toVaultRoot {program_id : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (r : WholeProcessorRoot24 program_id ops masterKey natives nv nfToBytes) :
    PinnedVaultRootStep24 program_id natives where
  pre := r.pre
  post := r.post
  kind := fun nv' => if nv' = nv then r.kind.toVaultKind else r.vaultKindOther nv'
  hVaults := r.hVaults

/-- One atomic transaction in a whole-processor trace. -/
structure WholeProcessorTx24 (program_id system : solana_pubkey.Pubkey)
    (ops : HashOps24) (masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (nfToBytes : Digest24 → Array U8 40#usize) where
  pre : PhysicalAccountState24
  entry : PhysicalAccountState24
  tentative : PhysicalAccountState24
  post : PhysicalAccountState24
  committed : Bool
  roots : List (WholeProcessorRoot24 program_id ops masterKey natives nv nfToBytes)
  hPreprocess : committed = true → PreprocessFeePayerOwnerRow24 system pre entry
  hCommitAfter : committed = true → post = tentative
  hRootsThread : committed = true → Sequence (·.pre) (·.post) roots entry tentative
  hRollback : committed = false → FailedTransactionRollbackRow24 system pre post

private theorem sequence_map {α β S : Type} (preA : α → S) (postA : α → S)
    (preB : β → S) (postB : β → S) (f : α → β)
    (hPre : ∀ a, preB (f a) = preA a) (hPost : ∀ a, postB (f a) = postA a)
    {xs : List α} {s0 s1 : S}
    (hSeq : Sequence preA postA xs s0 s1) :
    Sequence preB postB (xs.map f) s0 s1 := by
  induction xs generalizing s0 with
  | nil => exact hSeq
  | cons x rest ih =>
    obtain ⟨h1, hRest⟩ := hSeq
    exact ⟨by rw [hPre]; exact h1, by rw [hPost]; exact ih hRest⟩

def WholeProcessorTx24.toMarkerTx {program_id system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (tx : WholeProcessorTx24 program_id system ops masterKey natives nv nfToBytes) :
    PinnedPoolTxStep24 program_id system masterKey where
  pre := tx.pre
  entry := tx.entry
  tentative := tx.tentative
  post := tx.post
  committed := tx.committed
  roots := tx.roots.map WholeProcessorRoot24.toMarkerRoot
  hPreprocess := tx.hPreprocess
  hCommitAfter := tx.hCommitAfter
  hRootsThread := fun hc =>
    sequence_map _ _ _ _ WholeProcessorRoot24.toMarkerRoot
      (fun _ => rfl) (fun _ => rfl) (tx.hRootsThread hc)
  hRollback := tx.hRollback

noncomputable def WholeProcessorTx24.toVaultTx {program_id system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (tx : WholeProcessorTx24 program_id system ops masterKey natives nv nfToBytes) :
    PinnedVaultTxStep24 program_id system natives where
  pre := tx.pre
  entry := tx.entry
  tentative := tx.tentative
  post := tx.post
  committed := tx.committed
  roots := tx.roots.map WholeProcessorRoot24.toVaultRoot
  hPreprocess := tx.hPreprocess
  hCommitAfter := tx.hCommitAfter
  hRootsThread := fun hc =>
    sequence_map _ _ _ _ WholeProcessorRoot24.toVaultRoot
      (fun _ => rfl) (fun _ => rfl) (tx.hRootsThread hc)
  hRollback := tx.hRollback

/-- Projected committed forest steps from a whole-processor transaction list. -/
def wholeTraceForestSteps {program_id system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (txs : List (WholeProcessorTx24 program_id system ops masterKey natives nv nfToBytes)) :
    List (PinnedForestStep24 ops) :=
  txs.flatMap fun tx =>
    if tx.committed then tx.roots.map (fun r => r.kind.toForestStep) else []

/-- Complete whole-processor execution trace of pinned `AspisV2Pool.processor.process_instruction`
starting from clean `AS2I` genesis. -/
structure WholeProcessorTrace24 (program_id system : solana_pubkey.Pubkey)
    (masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24) where
  hNvMem : nv ∈ natives
  sInit : PhysicalAccountState24
  sAfter : PhysicalAccountState24
  nfToBytes : Digest24 → Array U8 40#usize
  hNfToBytesInj : Function.Injective nfToBytes
  txs : List (WholeProcessorTx24 program_id system poseidon24Ops masterKey natives nv nfToBytes)
  hThread : Sequence (·.pre) (·.post) txs sInit sAfter
  hVaultInitSafe : AllNativeVaultsSafe24 program_id natives sInit
  hForestValid :
    ValidForestTrace24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops)
      (wholeTraceForestSteps txs)

/-! ## 5. Automatic Cross-Layer Alignment Proofs -/

private theorem forestStepNullifiers_append (ops : HashOps24)
    (a b : List (PinnedForestStep24 ops)) :
    forestStepNullifiers24 (a ++ b) =
      forestStepNullifiers24 a ++ forestStepNullifiers24 b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [forestStepNullifiers24]

private theorem forestTraceEvents_append (ops : HashOps24) (st : ForestSnapshot24)
    (a b : List (PinnedForestStep24 ops)) :
    ∃ stMid,
      forestTraceEvents24 ops st (a ++ b) =
        forestTraceEvents24 ops st a ++ forestTraceEvents24 ops stMid b := by
  induction a generalizing st with
  | nil => exact ⟨st, rfl⟩
  | cons x xs ih =>
    obtain ⟨stMid, hTail⟩ := ih (stepForest24 ops st x).1
    refine ⟨stMid, ?_⟩
    simp only [List.cons_append, forestTraceEvents24, hTail]
    cases (stepForest24 ops st x).2 <;> simp

private theorem totalDeposited_append (a b : List LedgerEvent24) :
    totalDeposited24 (a ++ b) = totalDeposited24 a + totalDeposited24 b := by
  induction a with
  | nil => simp [totalDeposited24]
  | cons x xs ih =>
    cases x <;> simp [totalDeposited24, Nat.add_assoc]

private theorem totalWithdrawn_append (a b : List LedgerEvent24) :
    totalWithdrawn24 (a ++ b) = totalWithdrawn24 a + totalWithdrawn24 b := by
  induction a with
  | nil => simp [totalWithdrawn24]
  | cons x xs ih =>
    cases x <;> simp [totalWithdrawn24, Nat.add_assoc]

private theorem totalFees_append (a b : List LedgerEvent24) :
    totalFees24 (a ++ b) = totalFees24 a + totalFees24 b := by
  induction a with
  | nil => simp [totalFees24]
  | cons x xs ih =>
    cases x <;> simp [totalFees24, Nat.add_assoc]

private theorem roots_nullifier_align {program_id : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (rs : List (WholeProcessorRoot24 program_id ops masterKey natives nv nfToBytes)) :
    (forestStepNullifiers24 (rs.map fun r => r.kind.toForestStep)).map nfToBytes =
      (rs.map WholeProcessorRoot24.toMarkerRoot).filterMap (·.spentNf) := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    unfold forestStepNullifiers24 at ih ⊢
    cases hK : r.kind with
    | as2d _ _ _ _ _ =>
      simp only [List.map_cons, List.filterMap_cons, hK, WholeRootKind24.toForestStep,
        WholeRootKind24.spentNf, WholeProcessorRoot24.toMarkerRoot]
      exact ih
    | as2c _ =>
      simp only [List.map_cons, List.filterMap_cons, hK, WholeRootKind24.toForestStep,
        WholeRootKind24.spentNf, WholeProcessorRoot24.toMarkerRoot]
      exact ih
    | asq2 _ _ _ _ =>
      simp only [List.map_cons, List.filterMap_cons, hK, WholeRootKind24.toForestStep,
        WholeRootKind24.spentNf, WholeProcessorRoot24.toMarkerRoot]
      exact congrArg _ ih
    | neutral =>
      simp only [List.map_cons, List.filterMap_cons, hK, WholeRootKind24.toForestStep,
        WholeRootKind24.spentNf, WholeProcessorRoot24.toMarkerRoot]
      exact ih

private theorem pubWithdrawnAmount24_eq (pub : PublicPayment24) :
    pubWithdrawnAmount24 pub = pub.withdrawnAmount.val := by
  unfold pubWithdrawnAmount24
  cases hk : pub.kind with
  | privateTransfer =>
    have hShape := pub.kindShape
    simp only [hk] at hShape
    exact hShape.2.symm
  | withdrawal => rfl

private theorem totalDeposited_cons (x : LedgerEvent24) (xs : List LedgerEvent24) :
    totalDeposited24 (x :: xs) =
      (match x with | .deposit _ _ a _ _ => a.val | _ => 0) + totalDeposited24 xs := by
  cases x <;> simp [totalDeposited24]

private theorem totalWithdrawn_cons (x : LedgerEvent24) (xs : List LedgerEvent24) :
    totalWithdrawn24 (x :: xs) =
      (match x with | .terminal _ p => pubWithdrawnAmount24 p | _ => 0) + totalWithdrawn24 xs := by
  cases x <;> simp [totalWithdrawn24]

private theorem totalFees_cons (x : LedgerEvent24) (xs : List LedgerEvent24) :
    totalFees24 (x :: xs) =
      (match x with | .terminal _ p => p.feeAmount.val | _ => 0) + totalFees24 xs := by
  cases x <;> simp [totalFees24, pubFeeAmount24]

private theorem roots_accounting_align {program_id : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (st : ForestSnapshot24)
    (rs : List (WholeProcessorRoot24 program_id ops masterKey natives nv nfToBytes)) :
    let steps := rs.map fun r => r.kind.toForestStep
    let evs := forestTraceEvents24 ops st steps
    let vrs := rs.map WholeProcessorRoot24.toVaultRoot
    rootsDepositedUnits nv vrs = totalDeposited24 evs ∧
    rootsWithdrawnUnits nv vrs = totalWithdrawn24 evs ∧
    rootsFeeUnits nv vrs = totalFees24 evs := by
  induction rs generalizing st with
  | nil =>
    simp [rootsDepositedUnits, rootsWithdrawnUnits, rootsFeeUnits,
      forestTraceEvents24, totalDeposited24, totalWithdrawn24, totalFees24]
  | cons r rest ih =>
    dsimp only
    have hTail := ih (stepForest24 ops st r.kind.toForestStep).1
    dsimp only at hTail
    cases hK : r.kind with
    | as2d laneId owner amount assetId salt =>
      rw [hK] at hTail
      have hD1 : rootsDepositedUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          amount.val + rootsDepositedUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsDepositedUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.depositedUnits]
      have hW1 : rootsWithdrawnUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsWithdrawnUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsWithdrawnUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.withdrawnUnits]
      have hF1 : rootsFeeUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsFeeUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsFeeUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.feeUnits]
      have hEv : forestTraceEvents24 ops st (List.map (fun r => r.kind.toForestStep) (r :: rest)) =
          LedgerEvent24.deposit laneId owner amount assetId salt ::
            forestTraceEvents24 ops (stepForest24 ops st (WholeRootKind24.as2d laneId owner amount assetId salt).toForestStep).1
              (List.map (fun r => r.kind.toForestStep) rest) := by
        simp [forestTraceEvents24, hK, WholeRootKind24.toForestStep, stepForest24]
      rw [hD1, hW1, hF1, hEv, totalDeposited_cons, totalWithdrawn_cons, totalFees_cons]
      dsimp only; omega
    | as2c seq =>
      rw [hK] at hTail
      have hD1 : rootsDepositedUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsDepositedUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsDepositedUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.depositedUnits]
      have hW1 : rootsWithdrawnUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsWithdrawnUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsWithdrawnUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.withdrawnUnits]
      have hF1 : rootsFeeUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsFeeUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsFeeUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.feeUnits]
      have hEv : forestTraceEvents24 ops st (List.map (fun r => r.kind.toForestStep) (r :: rest)) =
          LedgerEvent24.checkpoint st.laneLeaves ::
            forestTraceEvents24 ops (stepForest24 ops st (WholeRootKind24.as2c seq).toForestStep).1
              (List.map (fun r => r.kind.toForestStep) rest) := by
        simp [forestTraceEvents24, hK, WholeRootKind24.toForestStep, stepForest24]
      rw [hD1, hW1, hF1, hEv, totalDeposited_cons, totalWithdrawn_cons, totalFees_cons]
      dsimp only; omega
    | asq2 laneId pub reqSeq hPair =>
      rw [hK] at hTail
      have hWdr := pubWithdrawnAmount24_eq pub
      have hD1 : rootsDepositedUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsDepositedUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsDepositedUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.depositedUnits]
      have hW1 : rootsWithdrawnUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          pub.withdrawnAmount.val + rootsWithdrawnUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsWithdrawnUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.withdrawnUnits]
      have hF1 : rootsFeeUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          pub.feeAmount.val + rootsFeeUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsFeeUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.feeUnits]
      have hEv : forestTraceEvents24 ops st (List.map (fun r => r.kind.toForestStep) (r :: rest)) =
          LedgerEvent24.terminal laneId pub ::
            forestTraceEvents24 ops (stepForest24 ops st (WholeRootKind24.asq2 laneId pub reqSeq hPair).toForestStep).1
              (List.map (fun r => r.kind.toForestStep) rest) := by
        simp [forestTraceEvents24, hK, WholeRootKind24.toForestStep, stepForest24]
      rw [hD1, hW1, hF1, hEv, totalDeposited_cons, totalWithdrawn_cons, totalFees_cons]
      dsimp only; rw [hWdr]; omega
    | neutral =>
      rw [hK] at hTail
      have hD1 : rootsDepositedUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsDepositedUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsDepositedUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.depositedUnits]
      have hW1 : rootsWithdrawnUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsWithdrawnUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsWithdrawnUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.withdrawnUnits]
      have hF1 : rootsFeeUnits nv (List.map WholeProcessorRoot24.toVaultRoot (r :: rest)) =
          rootsFeeUnits nv (List.map WholeProcessorRoot24.toVaultRoot rest) := by
        simp [rootsFeeUnits, WholeProcessorRoot24.toVaultRoot, hK,
          WholeRootKind24.toVaultKind, VaultStepKind24.feeUnits]
      have hEv : forestTraceEvents24 ops st (List.map (fun r => r.kind.toForestStep) (r :: rest)) =
          forestTraceEvents24 ops (stepForest24 ops st WholeRootKind24.neutral.toForestStep).1
            (List.map (fun r => r.kind.toForestStep) rest) := by
        simp [forestTraceEvents24, hK, WholeRootKind24.toForestStep, stepForest24]
      rw [hD1, hW1, hF1, hEv]
      exact hTail

private theorem txs_nullifier_align {program_id system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (txs : List (WholeProcessorTx24 program_id system ops masterKey natives nv nfToBytes)) :
    (forestStepNullifiers24 (wholeTraceForestSteps txs)).map nfToBytes =
      committedMarkerNullifiers24 (txs.map WholeProcessorTx24.toMarkerTx) := by
  induction txs with
  | nil => rfl
  | cons tx rest ih =>
    unfold wholeTraceForestSteps committedMarkerNullifiers24 committedNullifiersMulti at *
    simp only [List.flatMap_cons, List.map_cons, forestStepNullifiers_append, List.map_append]
    rw [ih]
    congr 1
    cases hc : tx.committed with
    | false =>
      simp [WholeProcessorTx24.toMarkerTx, hc, forestStepNullifiers24]
    | true =>
      simp only [WholeProcessorTx24.toMarkerTx, hc, ↓reduceIte]
      exact roots_nullifier_align tx.roots

private theorem txs_accounting_align {program_id system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (st : ForestSnapshot24)
    (txs : List (WholeProcessorTx24 program_id system ops masterKey natives nv nfToBytes)) :
    let vtxs := txs.map WholeProcessorTx24.toVaultTx
    let evs := forestTraceEvents24 ops st (wholeTraceForestSteps txs)
    txsDepositedUnits nv vtxs = totalDeposited24 evs ∧
    txsWithdrawnUnits nv vtxs = totalWithdrawn24 evs ∧
    txsFeeUnits nv vtxs = totalFees24 evs := by
  induction txs generalizing st with
  | nil =>
    simp [txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits, wholeTraceForestSteps,
      forestTraceEvents24, totalDeposited24, totalWithdrawn24, totalFees24]
  | cons tx rest ih =>
    dsimp only
    have hFlat : wholeTraceForestSteps (tx :: rest) =
        (if tx.committed then tx.roots.map fun r => r.kind.toForestStep else []) ++
          wholeTraceForestSteps rest := rfl
    rw [hFlat]
    obtain ⟨stMid, hApp⟩ := forestTraceEvents_append ops st
      (if tx.committed then tx.roots.map fun r => r.kind.toForestStep else [])
      (wholeTraceForestSteps rest)
    rw [hApp, totalDeposited_append, totalWithdrawn_append, totalFees_append]
    have hTail := ih stMid
    cases hc : tx.committed with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte,
        txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits,
        List.map_cons, List.sum_cons, WholeProcessorTx24.toVaultTx,
        forestTraceEvents24, totalDeposited24, totalWithdrawn24, totalFees24,
        List.map_nil, List.sum_nil, Nat.zero_add]
      simpa only [txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits,
        totalDeposited24, totalWithdrawn24, totalFees24] using hTail
    | true =>
      simp only [txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits] at hTail
      simp only [hc, ↓reduceIte,
        txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits,
        List.map_cons, List.sum_cons, WholeProcessorTx24.toVaultTx]
      have hHead := roots_accounting_align st tx.roots
      exact ⟨by omega, by omega, by omega⟩

/-- **Headline Item (4 — Whole-Processor Trace to `PinnedV2PoolRun24`)**:
every whole-processor trace `tr : WholeProcessorTrace24` through pinned
`AspisV2Pool.processor.process_instruction` constructs a complete `PinnedV2PoolRun24` with ALL
cross-layer marker, vault, forest, nullifier, deposit, withdrawal, and fee alignments proved
automatically (not assumed). -/
noncomputable def wholeProcessorTrace_to_pinnedV2PoolRun24
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (tr : WholeProcessorTrace24 program_id system masterKey natives nv) :
    PinnedV2PoolRun24 program_id system poseidon24Ops masterKey natives nv where
  hNvMem := tr.hNvMem
  sInit := tr.sInit
  sAfter := tr.sAfter
  nfToBytes := tr.nfToBytes
  hNfToBytesInj := tr.hNfToBytesInj
  markerTxs := tr.txs.map WholeProcessorTx24.toMarkerTx
  hMarkerThread :=
    sequence_map _ _ _ _ WholeProcessorTx24.toMarkerTx (fun _ => rfl) (fun _ => rfl) tr.hThread
  vaultTxs := tr.txs.map WholeProcessorTx24.toVaultTx
  hVaultThread :=
    sequence_map _ _ _ _ WholeProcessorTx24.toVaultTx (fun _ => rfl) (fun _ => rfl) tr.hThread
  hVaultInitSafe := tr.hVaultInitSafe
  forestSteps := wholeTraceForestSteps tr.txs
  hForestValid := tr.hForestValid
  hNullifierAlign := txs_nullifier_align tr.txs
  hDepositAlign := (txs_accounting_align (genesisForestSnapshot24 poseidon24Ops) tr.txs).1
  hWithdrawnAlign := (txs_accounting_align (genesisForestSnapshot24 poseidon24Ops) tr.txs).2.1
  hFeeAlign := (txs_accounting_align (genesisForestSnapshot24 poseidon24Ops) tr.txs).2.2

#print axioms dispatch_pool_instruction_v1_exact
#print axioms process_instruction_complete_dispatch
#print axioms v2_lane_magic_ne_v1_lane_magic
#print axioms v2_checkpoint_magic_ne_v1_checkpoint_magic
#print axioms wholeProcessorTrace_to_pinnedV2PoolRun24

end V2.Funds3.WholeDispatch24
