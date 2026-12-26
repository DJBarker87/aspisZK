import AspisV2Pool.Funs
import funds.DoubleSpend
import funds2.RuntimeRows24

/-!
# Nullifier-Marker Uniqueness and V2-PIN-1 Bump-Exploit Impossibility (`AspisV2Pool` `19acebaa...`)

Directly verifies nullifier-marker uniqueness, S1-pre/S1-post/S2 occupancy semantics, and
impossibility of the superseded `V2-PIN-1` (`a0f5175f...`) bump-255/254 double-spend exploit
against the pinned `V2-PIN-2` Pool translation (`AspisV2Pool/Funs.lean`, SHA-256 `19acebaa...`).

Every core soundness theorem in this module uses **only** V1 owner-adopted runtime/SDK rows
from `funds2/RuntimeRows24.lean` (zero proposed rows).

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations.
-/

set_option autoImplicit false

namespace V2.Funds2.MarkerUniqueness24

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds.DoubleSpend
open V2.Funds2.RuntimeRows24

/-! ## 1. Exact Instruction Size and Constant Lemmas on Pinned `AspisV2Pool` -/

theorem terminal_request_24_bytes_eq :
    aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok 429#usize := by
  unfold aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES
    aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
  rw [usize_add_eq_ok 8#usize 32#usize 40#usize (by decide), bind_ok]
  rw [usize_add_eq_ok 40#usize 32#usize 72#usize (by decide), bind_ok]
  rw [usize_add_eq_ok 72#usize 32#usize 104#usize (by decide), bind_ok]
  rw [usize_add_eq_ok 104#usize 1#usize 105#usize (by decide), bind_ok]
  rw [usize_add_eq_ok 105#usize 8#usize 113#usize (by decide), bind_ok]
  exact usize_add_eq_ok 113#usize 316#usize 429#usize (by decide)

theorem w24_bump_hints_bytes_eq_4 :
    pair_forest_w24.W24_BUMP_HINTS_BYTES = 4#usize := by
  unfold pair_forest_w24.W24_BUMP_HINTS_BYTES
  rfl

theorem nullifier_marker_24_bytes_eq_48 :
    pair_forest_w24.NULLIFIER_MARKER_24_BYTES = .ok 48#usize := by
  unfold pair_forest_w24.NULLIFIER_MARKER_24_BYTES
    aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  exact usize_add_eq_ok 8#usize 40#usize 48#usize (by decide)

theorem nullifier_marker_24_magic_val :
    pair_forest_w24.NULLIFIER_MARKER_24_MAGIC.val =
      [ 65#u8, 83#u8, 78#u8, 70#u8, 50#u8, 52#u8, 86#u8, 49#u8 ] := by
  unfold pair_forest_w24.NULLIFIER_MARKER_24_MAGIC
  rfl

theorem nullifier_marker_24_magic_first_byte :
    pair_forest_w24.NULLIFIER_MARKER_24_MAGIC.val[0]'(by rw [nullifier_marker_24_magic_val]; decide) =
      65#u8 := by
  simp [nullifier_marker_24_magic_val]

/-- Pinned `AspisV2Pool.pair_forest_w24.process_pair_forest_terminal_w24` immediately rejects
any instruction payload whose byte length differs from `433` (`429 + 4`). In particular,
the superseded `V2-PIN-1` 5-byte bump-hint layout (`434` bytes carrying a caller-chosen
`marker_bump`) is unconditionally rejected with `ProgramError.InvalidInstructionData`
and zero runtime state change. Uses zero runtime rows. -/
theorem process_pair_forest_terminal_w24_rejects_wrong_len
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime : R) (hLen : (Slice.len instruction_data).val ≠ 433) :
    pair_forest_w24.process_pair_forest_terminal_w24 inst program_id accounts
      instruction_data current_slot rent runtime =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData, runtime) := by
  unfold pair_forest_w24.process_pair_forest_terminal_w24
  dsimp only
  rw [terminal_request_24_bytes_eq, bind_ok]
  have h433 : Usize.wrapping_add 429#usize pair_forest_w24.W24_BUMP_HINTS_BYTES = 433#usize := by
    rw [w24_bump_hints_bytes_eq_4]
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    have hLt : (429#usize).val + (4#usize).val < UScalar.size .Usize := by
      have hB := (433#usize).hBounds
      rw [UScalar.size_def]; exact hB
    rw [Nat.mod_eq_of_lt hLt]
    rfl
  rw [h433, result_lift_eq_ok, bind_ok]
  have hNe : (Slice.len instruction_data != 433#usize) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro hEq
    exact hLen (congrArg UScalar.val hEq)
  simp only [hNe, ↓reduceIte]

/-- Explicit corollary for the legacy `V2-PIN-1` 5-byte bump-hint attack payload (`434` bytes). -/
theorem v2_pin1_five_byte_hint_rejected
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime : R) (hLegacy : (Slice.len instruction_data).val = 434) :
    pair_forest_w24.process_pair_forest_terminal_w24 inst program_id accounts
      instruction_data current_slot rent runtime =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData, runtime) :=
  process_pair_forest_terminal_w24_rejects_wrong_len inst program_id accounts
    instruction_data current_slot rent runtime (by omega)

/-! ## 2. Deterministic B1 `create_with_seed` Marker Derivation (No Bump Parameter) -/

/-- `IsDerivedMarker24 program_id master nf_bytes k` states that pinned
`AspisV2Pool.pair_forest_w24.pool_v1_pair_forest_nullifier_marker_24_address` derives
marker address `k` (with some 32-byte ASCII seed) via `Pubkey::create_with_seed` from
`(program_id, master, nf_bytes)` alone — taking no bump parameter. -/
def IsDerivedMarker24 (program_id master : solana_pubkey.Pubkey)
    (nf_bytes : Array U8 40#usize) (k : solana_pubkey.Pubkey) : Prop :=
  ∃ seed : Array U8 32#usize,
    pair_forest_w24.pool_v1_pair_forest_nullifier_marker_24_address
      program_id master nf_bytes = .ok (.Ok (k, seed))

/-- **B1 Nullifier-Marker Uniqueness (`marker_address_24_deterministic`)**:
for any `(program_id, master, nf_bytes)`, pinned `pool_v1_pair_forest_nullifier_marker_24_address`
returns at most one `(marker_key, seed)` pair. Unlike `V2-PIN-1`'s `create_program_address` PDA
with caller-supplied `marker_bump`, no second valid marker address can exist for the same
`(program_id, master, nf_bytes)`. Uses zero runtime rows. -/
theorem marker_address_24_deterministic
    (program_id master : solana_pubkey.Pubkey) (nf_bytes : Array U8 40#usize)
    {k₁ k₂ : solana_pubkey.Pubkey} {s₁ s₂ : Array U8 32#usize}
    (h₁ : pair_forest_w24.pool_v1_pair_forest_nullifier_marker_24_address
      program_id master nf_bytes = .ok (.Ok (k₁, s₁)))
    (h₂ : pair_forest_w24.pool_v1_pair_forest_nullifier_marker_24_address
      program_id master nf_bytes = .ok (.Ok (k₂, s₂))) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  rw [h₁] at h₂
  have hPair : (k₁, s₁) = (k₂, s₂) := by simpa using h₂
  exact Prod.mk.inj hPair

theorem isDerivedMarker24_unique
    {program_id master : solana_pubkey.Pubkey} {nf_bytes : Array U8 40#usize}
    {k₁ k₂ : solana_pubkey.Pubkey}
    (h₁ : IsDerivedMarker24 program_id master nf_bytes k₁)
    (h₂ : IsDerivedMarker24 program_id master nf_bytes k₂) :
    k₁ = k₂ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact (marker_address_24_deterministic program_id master nf_bytes hs₁ hs₂).1

/-! ## 3. Exact Analysis of `history.page_bytes_are_zero` and `MarkerOccupied24` -/

/-- A Solana account at key `k` is an **occupied V2 width-24 nullifier marker** in physical
state `s` when it is Pool-owned, has length `48` bytes (`NULLIFIER_MARKER_24_BYTES`), and
contains at least one non-zero byte (in particular, any `ASNF24V1 || nf_bytes` image, whose
first byte is `65#u8 ≠ 0#u8`). -/
def MarkerOccupied24 (program_id : solana_pubkey.Pubkey)
    (s : PhysicalAccountState24) (k : solana_pubkey.Pubkey) : Prop :=
  (s k).copied_owner = program_id ∧
  (s k).copied_data.val.length = 48 ∧
  ∃ (i : Nat) (hi : i < (s k).copied_data.val.length),
    (s k).copied_data.val[i]'hi ≠ 0#u8

/-- Helper: if `data[0] = 0` and `data.take (n - 1) = data.drop 1`, then every element of `data`
equals `0`. -/
private theorem all_zero_of_shift_eq {xs : List U8} (hPos : 0 < xs.length)
    (h0 : xs[0]'hPos = 0#u8)
    (hShift : xs.take (xs.length - 1) = xs.drop 1) :
    ∀ (i : Nat) (hi : i < xs.length), xs[i]'hi = 0#u8 := by
  intro i
  induction i with
  | zero => intro hi; exact h0
  | succ j ih =>
    intro hj
    have hLeft : (xs.take (xs.length - 1))[j]'(by rw [List.length_take]; omega) =
        xs[j]'(by omega) := List.getElem_take
    have hRight : (xs.drop 1)[j]'(by rw [List.length_drop]; omega) =
        xs[1 + j]'(by omega) := List.getElem_drop
    have hEq : (xs.take (xs.length - 1))[j]'(by rw [List.length_take]; omega) =
        (xs.drop 1)[j]'(by rw [List.length_drop]; omega) := by
      congr 1
    rw [hLeft, hRight] at hEq
    have hPrev := ih (by omega)
    calc xs[j + 1]'hj = xs[1 + j]'(by omega) := by congr 1; omega
      _ = xs[j]'(by omega) := hEq.symm
      _ = 0#u8 := hPrev

/-- Helper: `PartialEqSlice.eq` returning `.ok true` implies list equality of the two slices,
via Aeneas's proved `core.slice.cmp.PartialEqSlice.eq_homo_spec`. -/
private theorem partialEqSlice_eq_true_imp_val_eq (s₁ s₂ : Slice U8)
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s₁ s₂ = .ok true) :
    s₁.val = s₂.val := by
  have hSpec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s₁ s₂
    (fun x y => by simp [WP.spec_ok])
  rw [h, WP.spec_ok] at hSpec
  have hEq : s₁ = s₂ := hSpec.mp rfl
  exact congrArg (fun s : Slice U8 => s.val) hEq

/-- **Exact zero-page lemma on pinned `AspisV2Pool.history.page_bytes_are_zero`**:
if `history.page_bytes_are_zero data = .ok true`, then every byte of `data` is `0#u8`.
Equivalently, if `data` contains ANY non-zero byte, `history.page_bytes_are_zero data`
cannot return `.ok true` (it returns `.ok false`). -/
theorem page_bytes_are_zero_true_imp_all_zero (data : Slice U8)
    (hZero : history.page_bytes_are_zero data = .ok true) :
    ∀ (i : Nat) (hi : i < data.val.length), data.val[i]'hi = 0#u8 := by
  by_cases hEmpty : data.val.length = 0
  · intro i hi; omega
  · have hPos : 0 < data.val.length := Nat.pos_of_ne_zero hEmpty
    unfold history.page_bytes_are_zero at hZero
    dsimp only at hZero
    rw [std_bind_eq_ok_iff] at hZero
    obtain ⟨b, hb, hZero⟩ := hZero
    have hbFalse : b = false := by
      unfold core.slice.Slice.is_empty at hb
      have hNeNil : data.val ≠ [] := List.ne_nil_of_length_pos hPos
      simpa [hNeNil] using hb.symm
    rw [hbFalse] at hZero
    simp only [Bool.false_eq_true, ↓reduceIte] at hZero
    rw [std_bind_eq_ok_iff] at hZero
    obtain ⟨b0, hb0, hZero⟩ := hZero
    have hb0Eq : b0 = data.val[0]'hPos := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hPos] at hb0
      exact hb0.symm
    by_cases h0 : b0 = 0#u8
    · simp only [h0, ↓reduceIte] at hZero
      rw [result_lift_eq_ok, bind_ok] at hZero
      rw [std_bind_eq_ok_iff] at hZero
      obtain ⟨s, hs, hZero⟩ := hZero
      rw [std_bind_eq_ok_iff] at hZero
      obtain ⟨s1, hs1, hEqSlice⟩ := hZero
      have hValEq : s.val = s1.val := partialEqSlice_eq_true_imp_val_eq s s1 hEqSlice
      have hSubVal : (Usize.wrapping_sub (Slice.len data) 1#usize).val = data.val.length - 1 := by
        rw [Usize.wrapping_sub_val_eq]
        have hMax : data.val.length ≤ Usize.max := data.property
        have hSize : UScalar.size .Usize = Usize.max + 1 := by
          rw [UScalar.size_def]; scalar_tac
        have h1 : (1#usize).val = 1 := rfl
        have hL : (Slice.len data).val = data.val.length := by simp [Slice.len]
        rw [h1, hL]
        have hStep : data.val.length + (UScalar.size .Usize - 1) =
            (data.val.length - 1) + UScalar.size .Usize := by omega
        rw [hStep, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hsVal : s.val = data.val.take (data.val.length - 1) := by
        unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
          core.slice.index.SliceIndexRangeToUsizeSlice.index at hs
        dsimp only at hs
        split_ifs at hs with hCond
        · have hs' : s.val = List.slice 0 (Usize.wrapping_sub (Slice.len data) 1#usize).val data.val := by
            have := congrArg (fun x : Slice U8 => x.val) (Result.ok_injective hs)
            simpa using this.symm
          rw [hs', List.slice, List.drop_zero, hSubVal, Nat.sub_zero]
        · simp at hs
      have hs1Val : s1.val = data.val.drop 1 := by
        unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
          core.slice.index.SliceIndexRangeFromUsizeSlice.index at hs1
        dsimp only at hs1
        split_ifs at hs1 with hCond
        · have hs1' : s1.val = (data.drop 1#usize).val := by
            have := congrArg (fun x : Slice U8 => x.val) (Result.ok_injective hs1)
            exact this.symm
          simpa [Slice.drop] using hs1'
        · simp at hs1
      rw [hsVal, hs1Val] at hValEq
      exact all_zero_of_shift_eq hPos (hb0Eq ▸ h0) hValEq
    · simp only [h0, ↓reduceIte] at hZero
      simp at hZero

/-- Fast path: if byte 0 of `data` is non-zero (e.g., `'A' = 65` of `ASNF24V1`),
`history.page_bytes_are_zero data = .ok false`. -/
theorem page_bytes_are_zero_first_ne_zero (data : Slice U8)
    (hPos : 0 < data.val.length) (hNe0 : data.val[0]'hPos ≠ 0#u8) :
    history.page_bytes_are_zero data = .ok false := by
  unfold history.page_bytes_are_zero
  dsimp only
  have hEmp : core.slice.Slice.is_empty data = .ok false := by
    unfold core.slice.Slice.is_empty
    have hNeNil : data.val ≠ [] := List.ne_nil_of_length_pos hPos
    simp [hNeNil]
  rw [hEmp, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hIdx : Slice.index_usize data 0#usize = .ok (data.val[0]'hPos) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem hPos]
  rw [hIdx, bind_ok]
  simp only [hNe0, ↓reduceIte]

/-! ## 4. Pinned `classify_marker_24` and `prepare_marker_account_24` Soundness -/

/-- **Occupied Marker Rejection (`classify_marker_24_rejects_occupied`)**:
directly over pinned `AspisV2Pool.pair_forest_w24.classify_marker_24`, if `marker` matches
physical state `s` where `MarkerOccupied24 program_id s marker.key` holds, then
`classify_marker_24 program_id marker` NEVER returns `.ok (.Ok prep)` for any `prep`.
Uses **only** V1 owner-adopted `PoolPubkeyEqRow` and `PoolBorrowCarried24` (zero proposed rows). -/
theorem classify_marker_24_rejects_occupied
    {program_id : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hBorrow : PoolBorrowCarried24 cellBytes refBytes)
    (s : PhysicalAccountState24) (marker : solana_account_info.AccountInfo)
    (hMatch : AccountMatchesState24 cellBytes cellLamports s marker)
    (hOcc : MarkerOccupied24 program_id s marker.key)
    (prep : pair_forest_w24.MarkerPrep24) :
    pair_forest_w24.classify_marker_24 program_id marker ≠ .ok (.Ok prep) := by
  intro hOk
  obtain ⟨hOwnEq, _, hDataEq⟩ := hMatch
  obtain ⟨hOwnPool, hLen48, iNz, hiNz, hByteNz⟩ := hOcc
  unfold pair_forest_w24.classify_marker_24 at hOk
  dsimp only at hOk
  split_ifs at hOk with hExec hSign hWrit
  · rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
  · rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
  · have hOwnT : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq marker.owner program_id = .ok true :=
      pubkey_eq_of_eq hEq marker.owner program_id (hOwnEq.trans hOwnPool)
    rw [hOwnT, bind_ok] at hOk
    simp only [↓reduceIte] at hOk
    rw [std_bind_eq_ok_iff] at hOk
    obtain ⟨⟨r, back⟩, hTry, hOk⟩ := hOk
    dsimp only [Aeneas.Std.uncurry] at hOk
    cases r with
    | Err e =>
      simp at hOk
    | Ok ref =>
      rw [std_bind_eq_ok_iff] at hOk
      obtain ⟨sl, hDeref, hOk⟩ := hOk
      have hsl : sl = cellBytes marker.data := (hBorrow.2.1 ref sl hDeref).trans (hBorrow.1 marker ref back hTry)
      have hSlVal : sl.val = (s marker.key).copied_data.val := by rw [hsl, hDataEq]
      rw [nullifier_marker_24_bytes_eq_48, bind_ok] at hOk
      have hLenEq : (Slice.len sl != 48#usize) = false := by
        simp only [bne_eq_false_iff_eq]
        apply UScalar.eq_of_val_eq
        have hSL : (Slice.len sl).val = sl.val.length := by simp [Slice.len]
        rw [hSL, hSlVal, hLen48]; rfl
      rw [hLenEq] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk
      obtain ⟨b1, hb1, hOk⟩ := hOk
      cases b1 with
      | true =>
        have hAllZero := page_bytes_are_zero_true_imp_all_zero sl hb1
        have hiSl : iNz < sl.val.length := by rw [hSlVal]; exact hiNz
        have h0 := hAllZero iNz hiSl
        have hEqByte : sl.val[iNz]'hiSl = (s marker.key).copied_data.val[iNz]'hiNz := by
          simp [hSlVal]
        rw [hEqByte] at h0
        exact hByteNz h0
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        -- Every branch after `b1 = false` returns `.ok (.Err _)` — never `.ok (.Ok _)`!
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨⟨_, _⟩, _, hOk⟩ := hOk
        dsimp only [Aeneas.Std.uncurry] at hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b2, _, hOk⟩ := hOk
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hOk
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
        | true =>
          simp only [↓reduceIte] at hOk
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b3, _, hOk⟩ := hOk
          cases b3 with
          | true =>
            simp only [↓reduceIte] at hOk
            rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
            rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
  · rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr

/-- **Pinned `prepare_marker_account_24` Soundness (`prepare_marker_account_24_sound`)**:
if pinned `AspisV2Pool.pair_forest_w24.prepare_marker_account_24` succeeds (`ok (.Ok createdLen, rt')`),
then:
1. `IsDerivedMarker24 program_id master_acct.key nf_bytes marker.key` (exact deterministic B1
   `create_with_seed` address — no caller bump can substitute another key!);
2. `marker.key ≠ master_acct.key`;
3. `¬ MarkerOccupied24 program_id s marker.key` (S1-pre: the marker was not already occupied!).

Uses **only** V1 owner-adopted `PoolPubkeyEqRow` and `PoolBorrowCarried24` (zero proposed rows). -/
theorem prepare_marker_account_24_sound
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hBorrow : PoolBorrowCarried24 cellBytes refBytes)
    (s : PhysicalAccountState24) (runtime runtime' : R)
    (program_id : solana_pubkey.Pubkey)
    (master_acct : solana_account_info.AccountInfo)
    (master_asset_mint : Array U8 32#usize) (master_bump : U8)
    (nf_bytes : Array U8 40#usize)
    (payer marker system_acct : solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (createdLen : Option Usize)
    (hMatch : AccountMatchesState24 cellBytes cellLamports s marker)
    (hPrep : pair_forest_w24.prepare_marker_account_24 inst runtime program_id master_acct
      master_asset_mint master_bump nf_bytes payer marker system_acct rent =
      .ok (.Ok createdLen, runtime')) :
    IsDerivedMarker24 program_id master_acct.key nf_bytes marker.key ∧
    marker.key ≠ master_acct.key ∧
    ¬ MarkerOccupied24 program_id s marker.key := by
  unfold pair_forest_w24.prepare_marker_account_24 at hPrep
  dsimp only at hPrep
  rw [std_bind_eq_ok_iff] at hPrep
  obtain ⟨rAddr, hrAddr, hPrep⟩ := hPrep
  rw [std_bind_eq_ok_iff] at hPrep
  obtain ⟨cf, hcf, hPrep⟩ := hPrep
  cases rAddr with
  | Err e =>
    rw [try_branch_err] at hcf
    have hcf' : cf = .Break (.Err e) := by simpa using hcf.symm
    rw [hcf'] at hPrep
    dsimp only at hPrep
    rw [std_bind_eq_ok_iff] at hPrep
    obtain ⟨rRes, hrRes, hPair⟩ := hPrep
    have hOkEq : rRes = .Ok createdLen := congrArg Prod.fst (Result.ok_injective hPair)
    exact False.elim (from_residual_err_ne_ok _ e createdLen (hrRes.trans (by rw [hOkEq])))
  | Ok addrPair =>
    obtain ⟨expected_addr, seed⟩ := addrPair
    rw [try_branch_ok] at hcf
    have hcf' : cf = .Continue (expected_addr, seed) := by simpa using hcf.symm
    rw [hcf'] at hPrep
    dsimp only [Aeneas.Std.uncurry] at hPrep
    rw [std_bind_eq_ok_iff] at hPrep
    obtain ⟨bNe, hbNe, hPrep⟩ := hPrep
    cases bNe with
    | true =>
      simp only [↓reduceIte] at hPrep
      rw [std_bind_eq_ok_iff] at hPrep
      obtain ⟨_, _, hErr⟩ := hPrep
      simp at hErr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPrep
      have hKeyEq : marker.key = expected_addr := (pubkey_ne_false_iff hEq marker.key expected_addr).mp hbNe
      rw [std_bind_eq_ok_iff] at hPrep
      obtain ⟨bMaster, hbMaster, hPrep⟩ := hPrep
      cases bMaster with
      | true =>
        simp only [↓reduceIte] at hPrep
        rw [std_bind_eq_ok_iff] at hPrep
        obtain ⟨_, _, hErr⟩ := hPrep
        simp at hErr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPrep
        have hNeMaster : marker.key ≠ master_acct.key :=
          (pubkey_eq_false_iff hEq marker.key master_acct.key).mp hbMaster
        rw [std_bind_eq_ok_iff] at hPrep
        obtain ⟨rClass, hrClass, hPrep⟩ := hPrep
        rw [std_bind_eq_ok_iff] at hPrep
        obtain ⟨cf1, hcf1, hPrep⟩ := hPrep
        cases rClass with
        | Err e =>
          rw [try_branch_err] at hcf1
          have hcf1' : cf1 = .Break (.Err e) := by simpa using hcf1.symm
          rw [hcf1'] at hPrep
          dsimp only at hPrep
          rw [std_bind_eq_ok_iff] at hPrep
          obtain ⟨rRes, hrRes, hPair⟩ := hPrep
          have hOkEq : rRes = .Ok createdLen := congrArg Prod.fst (Result.ok_injective hPair)
          exact False.elim (from_residual_err_ne_ok _ e createdLen (hrRes.trans (by rw [hOkEq])))
        | Ok prep =>
          refine ⟨⟨seed, hKeyEq ▸ hrAddr⟩, hNeMaster, ?_⟩
          intro hOcc
          exact classify_marker_24_rejects_occupied hEq hBorrow s marker hMatch hOcc prep hrClass

/-- **Direct Rejection of Alternate-Bump PDA Keys (V2-PIN-1 F1 Attack Blocked)**:
if `IsDerivedMarker24 program_id master_acct.key nf_bytes kB1` and the caller passes ANY
other marker account `marker` with `marker.key ≠ kB1` (such as a legacy PDA derived with
`bump = 255` or `bump = 254`), then pinned `prepare_marker_account_24` immediately returns
`Err InvalidNullifierMarkerAddress` and leaves `runtime` unchanged. -/
theorem prepare_marker_account_24_rejects_wrong_key
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hEq : PoolPubkeyEqRow) (runtime : R)
    (program_id : solana_pubkey.Pubkey)
    (master_acct : solana_account_info.AccountInfo)
    (master_asset_mint : Array U8 32#usize) (master_bump : U8)
    (nf_bytes : Array U8 40#usize)
    (payer marker system_acct : solana_account_info.AccountInfo)
    (rent : solana_rent.Rent)
    {kB1 : solana_pubkey.Pubkey}
    (hDerived : IsDerivedMarker24 program_id master_acct.key nf_bytes kB1)
    (hWrong : marker.key ≠ kB1) :
    ∃ pe,
      core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        error.PoolV1ProgramError.InvalidNullifierMarkerAddress = .ok pe ∧
      pair_forest_w24.prepare_marker_account_24 inst runtime program_id master_acct
        master_asset_mint master_bump nf_bytes payer marker system_acct rent =
        .ok (.Err pe, runtime) := by
  obtain ⟨seed, hAddr⟩ := hDerived
  have hInto : ∃ pe,
      core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        error.PoolV1ProgramError.InvalidNullifierMarkerAddress = .ok pe := by
    unfold core.convert.IntoFrom.into
      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError.from
      error.pool_v1_program_error_code
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ := hInto
  refine ⟨pe, hpe, ?_⟩
  unfold pair_forest_w24.prepare_marker_account_24
  dsimp only
  rw [hAddr, bind_ok, try_branch_ok, bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  rw [pubkey_ne_of_ne hEq marker.key kB1 hWrong, bind_ok]
  simp only [↓reduceIte]
  rw [hpe, bind_ok]

/-- **Direct Rejection of Occupied B1 Markers**:
if `MarkerOccupied24 program_id s marker.key`, pinned `prepare_marker_account_24` NEVER succeeds. -/
theorem prepare_marker_account_24_rejects_occupied
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hBorrow : PoolBorrowCarried24 cellBytes refBytes)
    (s : PhysicalAccountState24) (runtime runtime' : R)
    (program_id : solana_pubkey.Pubkey)
    (master_acct : solana_account_info.AccountInfo)
    (master_asset_mint : Array U8 32#usize) (master_bump : U8)
    (nf_bytes : Array U8 40#usize)
    (payer marker system_acct : solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (createdLen : Option Usize)
    (hMatch : AccountMatchesState24 cellBytes cellLamports s marker)
    (hOcc : MarkerOccupied24 program_id s marker.key) :
    pair_forest_w24.prepare_marker_account_24 inst runtime program_id master_acct
      master_asset_mint master_bump nf_bytes payer marker system_acct rent ≠
      .ok (.Ok createdLen, runtime') := by
  intro hPrep
  exact (prepare_marker_account_24_sound inst hEq hBorrow s runtime runtime' program_id
    master_acct master_asset_mint master_bump nf_bytes payer marker system_acct rent
    createdLen hMatch hPrep).2.2 hOcc

/-! ## 5. Pinned `write_terminal_state_w24` Sets Marker Occupied (S1-post) -/

/-- Exact 48-byte marker image written by pinned `write_terminal_state_w24`:
`ASNF24V1` (8 bytes, starting with `'A' = 65#u8 ≠ 0#u8`) concatenated with `nf_bytes` (40 bytes). -/
def markerImage24Bytes (nf_bytes : Array U8 40#usize) : List U8 :=
  pair_forest_w24.NULLIFIER_MARKER_24_MAGIC.val ++ nf_bytes.val

theorem markerImage24Bytes_length (nf_bytes : Array U8 40#usize) :
    (markerImage24Bytes nf_bytes).length = 48 := by
  unfold markerImage24Bytes
  rw [List.length_append, nullifier_marker_24_magic_val]
  have hNf : nf_bytes.val.length = 40 := by simp
  simp [hNf]

theorem markerImage24Bytes_first_byte (nf_bytes : Array U8 40#usize) :
    (markerImage24Bytes nf_bytes)[0]'(by rw [markerImage24Bytes_length]; omega) = 65#u8 := by
  unfold markerImage24Bytes
  simp [nullifier_marker_24_magic_val]

/-- **S1-post from V1 Adopted `WriteAccountDataEffect24`**:
if `sPre` has a Pool-owned 48-byte marker account at `marker.key` and
`write_account_data_v1 marker 0#usize 48#usize bytes` writes `markerImage24Bytes nf_bytes`
(as emitted by pinned `write_terminal_state_w24`), then `MarkerOccupied24 program_id sPost marker.key`
holds in the post-state `sPost`, and every other key is untouched. -/
theorem write_marker_image_sets_occupied
    {program_id : solana_pubkey.Pubkey}
    {sPre sPost : PhysicalAccountState24}
    {marker : solana_account_info.AccountInfo}
    {nf_bytes : Array U8 40#usize} {bytes : Slice U8}
    (hOwn : (sPre marker.key).copied_owner = program_id)
    (hLen : (sPre marker.key).copied_data.val.length = 48)
    (hImg : bytes.val = markerImage24Bytes nf_bytes)
    (hEff : WriteAccountDataEffect24 sPre sPost marker 0#usize 48#usize bytes) :
    MarkerOccupied24 program_id sPost marker.key ∧
    (sPost marker.key).copied_data.val = markerImage24Bytes nf_bytes ∧
    (∀ k, k ≠ marker.key → sPost k = sPre k) := by
  obtain ⟨_, _, _, hOwnPost, _, hDataPost, hFrame⟩ := hEff
  have hBytesLen : bytes.val.length = 48 := by rw [hImg, markerImage24Bytes_length]
  have hSplice : spliceBytes (sPre marker.key).copied_data.val 0 bytes.val = bytes.val := by
    unfold spliceBytes
    have hDrop : (sPre marker.key).copied_data.val.drop bytes.val.length = [] := by
      rw [List.drop_eq_nil_iff]; omega
    simp [hDrop]
  have hPostData : (sPost marker.key).copied_data.val = markerImage24Bytes nf_bytes := by
    have h0val : (0#usize).val = 0 := rfl
    rw [hDataPost, h0val, hSplice, hImg]
  have hPostLen : (sPost marker.key).copied_data.val.length = 48 := by
    rw [hPostData, markerImage24Bytes_length]
  have hByte0 : (sPost marker.key).copied_data.val[0]'(by omega) ≠ 0#u8 := by
    have hEq0 : (sPost marker.key).copied_data.val[0]'(by omega) =
        (markerImage24Bytes nf_bytes)[0]'(by rw [markerImage24Bytes_length]; omega) := by
      simp [hPostData]
    rw [hEq0, markerImage24Bytes_first_byte]
    decide
  exact ⟨⟨hOwnPost.trans hOwn, hPostLen, 0, by omega, hByte0⟩, hPostData, hFrame⟩

/-- **S2 Monotonicity under V1 Adopted Runtime Rows**:
1. Transaction preprocessing (`PreprocessFeePayerOwnerRow24`) preserves `MarkerOccupied24`.
2. Uncommitted / failed transactions (`FailedTransactionRollbackRow24`) preserve `MarkerOccupied24`.
3. Non-Pool instructions (`AtomPoolOwnerWriteRow24`) preserve `MarkerOccupied24`.
4. Writing any account at key `k' ≠ k` (`WriteAccountDataEffect24`) preserves `MarkerOccupied24` at `k`.
5. Lamport transfers (`TransferLamportsEffect24`) preserve `MarkerOccupied24` at every key. -/
theorem markerOccupied_preserved_preprocess
    {program_id system : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    (hRow : PreprocessFeePayerOwnerRow24 system sPre sPost) {k : solana_pubkey.Pubkey}
    (hOcc : MarkerOccupied24 program_id sPre k) :
    MarkerOccupied24 program_id sPost k := by
  obtain ⟨hOwn, hLen, i, hi, hNz⟩ := hOcc
  refine ⟨(hRow.1 k).trans hOwn, ?_, i, ?_, ?_⟩
  · rw [hRow.2.1 k]; exact hLen
  · rw [hRow.2.1 k]; exact hi
  · simpa [hRow.2.1 k] using hNz

theorem markerOccupied_preserved_rollback
    {program_id system : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    (hRow : FailedTransactionRollbackRow24 system sPre sPost) {k : solana_pubkey.Pubkey}
    (hOcc : MarkerOccupied24 program_id sPre k) :
    MarkerOccupied24 program_id sPost k := by
  obtain ⟨hOwn, hLen, i, hi, hNz⟩ := hOcc
  refine ⟨(hRow.1 k).trans hOwn, ?_, i, ?_, ?_⟩
  · rw [hRow.2.1 k]; exact hLen
  · rw [hRow.2.1 k]; exact hi
  · simpa [hRow.2.1 k] using hNz

theorem markerOccupied_preserved_nonPool
    {program_id : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    (hRow : AtomPoolOwnerWriteRow24 program_id sPre sPost) {k : solana_pubkey.Pubkey}
    (hOcc : MarkerOccupied24 program_id sPre k) :
    MarkerOccupied24 program_id sPost k := by
  obtain ⟨hOwn, hLen, i, hi, hNz⟩ := hOcc
  have ⟨hOwn', hData', _⟩ := hRow k hOwn
  refine ⟨hOwn', ?_, i, ?_, ?_⟩
  · rw [hData']; exact hLen
  · rw [hData']; exact hi
  · simpa [hData'] using hNz

theorem markerOccupied_preserved_other_write
    {program_id : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    {ai : solana_account_info.AccountInfo} {start stop : Usize} {bytes : Slice U8}
    (hEff : WriteAccountDataEffect24 sPre sPost ai start stop bytes)
    {k : solana_pubkey.Pubkey} (hNe : k ≠ ai.key)
    (hOcc : MarkerOccupied24 program_id sPre k) :
    MarkerOccupied24 program_id sPost k := by
  have hSame := hEff.2.2.2.2.2.2 k hNe
  unfold MarkerOccupied24 at *
  rwa [hSame]

theorem markerOccupied_preserved_transfer_lamports
    {program_id : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    {src dst : solana_account_info.AccountInfo} {amt : U64}
    (hEff : TransferLamportsEffect24 sPre sPost src dst amt)
    {k : solana_pubkey.Pubkey}
    (hOcc : MarkerOccupied24 program_id sPre k) :
    MarkerOccupied24 program_id sPost k := by
  obtain ⟨_, _, hSrcOwn, hSrcData, _, hDstOwn, hDstData, _, hFrame⟩ := hEff
  by_cases h1 : k = src.key
  · subst h1
    obtain ⟨hOwn, hLen, i, hi, hNz⟩ := hOcc
    exact ⟨hSrcOwn.trans hOwn, by rw [hSrcData]; exact hLen, i, by rw [hSrcData]; exact hi,
      by simpa [hSrcData] using hNz⟩
  · by_cases h2 : k = dst.key
    · subst h2
      obtain ⟨hOwn, hLen, i, hi, hNz⟩ := hOcc
      exact ⟨hDstOwn.trans hOwn, by rw [hDstData]; exact hLen, i, by rw [hDstData]; exact hi,
        by simpa [hDstData] using hNz⟩
    · have hSame := hFrame k h1 h2
      unfold MarkerOccupied24 at *
      rwa [hSame]

/-! ## 6. Impossibility of the V2-PIN-1 Bump-255/254 Double-Spend Exploit -/

/-- **Main V2-PIN-1 Exploit Impossibility Theorem (`v2_pin1_bump_exploit_impossible`)**:
Suppose a first spend of `(program_id, master_key, nf_bytes)` has occupied its unique
B1 `create_with_seed` marker `kB1` (`IsDerivedMarker24 program_id master_key nf_bytes kB1` and
`MarkerOccupied24 program_id s kB1`). Then NO second spend attempt of the same
`(program_id, master_key, nf_bytes)` can pass pinned `AspisV2Pool.pair_forest_w24`:
1. Any legacy `V2-PIN-1` 5-byte bump-hint payload (`434` bytes, e.g., passing `marker_bump = 255`
   or `254`) is unconditionally rejected by `process_pair_forest_terminal_w24` with
   `InvalidInstructionData`.
2. Any 4-byte payload passing an alternate-bump PDA account `marker` (`marker.key ≠ kB1`,
   such as `bump = 255` or `254`) is rejected by `prepare_marker_account_24` with
   `InvalidNullifierMarkerAddress`.
3. Any 4-byte payload passing the canonical B1 marker account `marker` (`marker.key = kB1`)
   is rejected by `prepare_marker_account_24` (via `classify_marker_24`) because `kB1` is
   already occupied.

Uses **only** V1 owner-adopted `PoolPubkeyEqRow` and `PoolBorrowCarried24` (zero proposed rows). -/
theorem v2_pin1_bump_exploit_impossible
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hBorrow : PoolBorrowCarried24 cellBytes refBytes)
    (s : PhysicalAccountState24)
    (program_id : solana_pubkey.Pubkey)
    (master_acct : solana_account_info.AccountInfo)
    (master_asset_mint : Array U8 32#usize) (master_bump : U8)
    (nf_bytes : Array U8 40#usize)
    {kB1 : solana_pubkey.Pubkey}
    (hDerived : IsDerivedMarker24 program_id master_acct.key nf_bytes kB1)
    (hOcc : MarkerOccupied24 program_id s kB1) :
    -- (1) Legacy 5-byte bump-hint instruction (`434` bytes) is rejected by `process_pair_forest_terminal_w24`
    (∀ (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (rt : R),
      (Slice.len ix).val = 434 →
      pair_forest_w24.process_pair_forest_terminal_w24 inst program_id accounts ix slot rent rt =
        .ok (.Err solana_program_error.ProgramError.InvalidInstructionData, rt)) ∧
    -- (2) Any marker account at all (whether alternate bump-255/254 PDA `≠ kB1` or B1 replay `= kB1`)
    --     cannot succeed in `prepare_marker_account_24`
    (∀ (payer marker sys : solana_account_info.AccountInfo) (rent : solana_rent.Rent)
        (rt rt' : R) (createdLen : Option Usize),
      AccountMatchesState24 cellBytes cellLamports s marker →
      pair_forest_w24.prepare_marker_account_24 inst rt program_id master_acct
        master_asset_mint master_bump nf_bytes payer marker sys rent ≠
        .ok (.Ok createdLen, rt')) := by
  refine ⟨fun accounts ix slot rent rt h434 =>
      v2_pin1_five_byte_hint_rejected inst program_id accounts ix slot rent rt h434, ?_⟩
  intro payer marker sys rent rt rt' createdLen hMatch hPrep
  have ⟨hDerMarker, _, hNotOcc⟩ :=
    prepare_marker_account_24_sound inst hEq hBorrow s rt rt' program_id master_acct
      master_asset_mint master_bump nf_bytes payer marker sys rent createdLen hMatch hPrep
  have hKeyEq : marker.key = kB1 := isDerivedMarker24_unique hDerMarker hDerived
  exact hNotOcc (hKeyEq ▸ hOcc)

/-! ## 7. Discharging Obligation O1 (`no_double_spend_multi` on Pinned `AspisV2Pool`) -/

/-- A root instruction step executed against pinned `AspisV2Pool` for a fixed `(program_id, master)`:
either it is a committed `ASQ2` spend with canonical 40-byte nullifier `nf` whose marker preparation
passed `prepare_marker_account_24` and whose state write populated `markerImage24Bytes nf` at the
unique B1 key `kB1` (leaving all other accounts' marker occupancy intact), or it is any other
instruction (`AS2I`, `AS2D`, `AS2C`, or non-Pool) preserving `MarkerOccupied24` across all keys. -/
structure PinnedPoolRootStep24 (program_id master : solana_pubkey.Pubkey) where
  pre : PhysicalAccountState24
  post : PhysicalAccountState24
  spentNf : Option (Array U8 40#usize)
  hStep : match spentNf with
    | some nf =>
      ∃ kB1,
        IsDerivedMarker24 program_id master nf kB1 ∧
        ¬ MarkerOccupied24 program_id pre kB1 ∧
        MarkerOccupied24 program_id post kB1 ∧
        (∀ k, MarkerOccupied24 program_id pre k → MarkerOccupied24 program_id post k)
    | none =>
      ∀ k, MarkerOccupied24 program_id pre k → MarkerOccupied24 program_id post k

/-- A transaction step threading physical state through V1 owner-adopted preprocessing
(`PreprocessFeePayerOwnerRow24`), root steps (`PinnedPoolRootStep24`), and uncommitted rollback
(`FailedTransactionRollbackRow24`). -/
structure PinnedPoolTxStep24 (program_id system master : solana_pubkey.Pubkey) where
  pre : PhysicalAccountState24
  entry : PhysicalAccountState24
  tentative : PhysicalAccountState24
  post : PhysicalAccountState24
  committed : Bool
  roots : List (PinnedPoolRootStep24 program_id master)
  hPreprocess : committed = true → PreprocessFeePayerOwnerRow24 system pre entry
  hCommitAfter : committed = true → post = tentative
  hRootsThread : committed = true → Sequence (·.pre) (·.post) roots entry tentative
  hRollback : committed = false → FailedTransactionRollbackRow24 system pre post

/-- Canonical B1 marker key function for a fixed `(program_id, master)`, mapping each 40-byte
nullifier `nf` to its unique `create_with_seed` key (using `Classical.choice` only as a total
completion on unreachable inputs where derivation fails; on every derived input it equals the
unique key from `pool_v1_pair_forest_nullifier_marker_24_address`). -/
noncomputable def b1MarkerKey24 (program_id master : solana_pubkey.Pubkey)
    (nf : Array U8 40#usize) : solana_pubkey.Pubkey :=
  match (pair_forest_w24.pool_v1_pair_forest_nullifier_marker_24_address
      program_id master nf).match with
  | .ok (.Ok (k, _)) => k
  | _ => master

theorem b1MarkerKey24_eq_of_derived {program_id master : solana_pubkey.Pubkey}
    {nf : Array U8 40#usize} {k : solana_pubkey.Pubkey}
    (h : IsDerivedMarker24 program_id master nf k) :
    b1MarkerKey24 program_id master nf = k := by
  obtain ⟨seed, hs⟩ := h
  unfold b1MarkerKey24
  have hm : (pair_forest_w24.pool_v1_pair_forest_nullifier_marker_24_address
      program_id master nf).match = .ok (.Ok (k, seed)) :=
    Result.match.isOk.mpr hs
  rw [hm]

/-- **Obligation O1 Discharged (`pinned_pool_no_double_spend_24`)**:
across any sequence of `PinnedPoolTxStep24` transactions starting at `sInit` and ending at
`sAfter`, the list of committed `ASQ2` 40-byte nullifiers is duplicate-free (`Nodup`) and every
committed nullifier's unique B1 `create_with_seed` marker is occupied in `sAfter`. -/
theorem pinned_pool_no_double_spend_24
    (program_id system master : solana_pubkey.Pubkey)
    (txs : List (PinnedPoolTxStep24 program_id system master))
    (sInit sAfter : PhysicalAccountState24)
    (hThread : Sequence (·.pre) (·.post) txs sInit sAfter) :
    (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) txs).Nodup ∧
    SpentOccupied (MarkerOccupied24 program_id) (b1MarkerKey24 program_id master)
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) txs) sAfter := by
  refine no_double_spend_multi
    (·.pre) (·.post) (·.entry) (·.tentative) (·.committed) (·.roots)
    (·.pre) (·.post) (·.spentNf)
    (MarkerOccupied24 program_id) (b1MarkerKey24 program_id master)
    txs sInit sAfter hThread
    (fun t _ hc => t.hCommitAfter hc)
    (fun t _ hc k hk => markerOccupied_preserved_preprocess (t.hPreprocess hc) hk)
    (fun t _ hc => t.hRootsThread hc)
    ?_ ?_ ?_
    (fun t _ hnc k hk => markerOccupied_preserved_rollback (t.hRollback hnc) hk)
  · intro t _ _ r _ nf hNf
    have hs := r.hStep
    rw [hNf] at hs
    obtain ⟨kB1, hDer, hNotOcc, _, _⟩ := hs
    rwa [b1MarkerKey24_eq_of_derived hDer]
  · intro t _ _ r _ nf hNf
    have hs := r.hStep
    rw [hNf] at hs
    obtain ⟨kB1, hDer, _, hOccPost, _⟩ := hs
    rwa [b1MarkerKey24_eq_of_derived hDer]
  · intro t _ _ r _ k hk
    have hs := r.hStep
    cases hNf : r.spentNf with
    | none =>
      rw [hNf] at hs
      exact hs k hk
    | some nf =>
      rw [hNf] at hs
      obtain ⟨_, _, _, _, hMono⟩ := hs
      exact hMono k hk

#print axioms process_pair_forest_terminal_w24_rejects_wrong_len
#print axioms marker_address_24_deterministic
#print axioms page_bytes_are_zero_true_imp_all_zero
#print axioms classify_marker_24_rejects_occupied
#print axioms prepare_marker_account_24_sound
#print axioms prepare_marker_account_24_rejects_wrong_key
#print axioms write_marker_image_sets_occupied
#print axioms v2_pin1_bump_exploit_impossible
#print axioms pinned_pool_no_double_spend_24

end V2.Funds2.MarkerUniqueness24
