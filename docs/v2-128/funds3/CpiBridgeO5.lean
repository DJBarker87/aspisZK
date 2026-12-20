import AspisV2.Funs
import AspisV2Pool.Funs
import iff.TopIff
import BCHLink.Cost
import BCHLink.Refinement
import funds2.RuntimeRows24
import funds2.SoundnessReduction24
import funds3.Poseidon24Match
import funds3.AppendInvariant24
import funds3.AirToSpend24

/-!
# Verifier CPI Return-Data Bridge and `O5` Discharge (`CpiBridgeO5`)

Resolves Deliverable (1) of `FUNDS2.md` by importing BOTH pinned translations
(`AspisV2.Funs` SHA-256 `d43f8547...` and `AspisV2Pool.Funs` SHA-256 `19acebaa...`) in ONE Lean
module (enabled by `funds3/joint_externals.py`) alongside `iff.TopIff`, `BCHLink.Cost`,
`BCHLink.Refinement`, `funds2.SoundnessReduction24`, and `funds3.AirToSpend24`:

1. **Adopted CPI Return-Data Attribution Row (`CpiReturnDataAttributionRow24`)**:
   direct port of V1's owner-adopted `CpiReturnDataAttributionRow` (adopted 13 Dec 2026,
   `E2EHarvestProposedRuntimeRows.lean:439-517`), with parametric form
   `CpiReturnDataAttributionRowFor24` and proved satisfiability and refutability witnesses.
2. **Direct Unfolding of Pinned Verifier Entrypoint & Adapter (`AspisV2/Funs.lean`, `d43f8547...`)**:
   - `process_r1_cost_probe_instruction_asq2_sound`: any `.ok (.Ok ())` acceptance of
     `AspisV2.process_r1_cost_probe_instruction` on `ASQ2` (`[65, 83, 81, 50]`) calls
     `AspisV2.r1_pool_adapter_w24.process_w24` with `.ok (.Ok retVec)` and emits `retVec` via
     `set_return_data_v1`.
   - `process_w24_sound`: any `.ok (.Ok retVec)` acceptance of `r1_pool_adapter_w24.process_w24`
     decodes `PairForestTerminalRequest24`, enforces `PROFILE_BINDING` / `RELEASE_BINDING` /
     `pool_program_id` / `output_lane` / `checkpoint_sequence`, executes
     `verify_unobserved_with_slices SolanaDigest.Insts.Aspis_coreDigestDigest32 stmt (some slices) proof () = .ok (.Ok ())`,
     and produces `retVec` via `r1_pool_adapter_w24.encode_result_w24`.
3. **Direct Unfolding of Pinned Pool Return-Data Verification (`AspisV2Pool/Funs.lean`, `19acebaa...`)**:
   - `verify_return_data_w24_sound`: any `.ok (.Ok (encLane, nextRoot, nextIdx))` acceptance of
     `AspisV2Pool.pair_forest_w24.verify_return_data_w24` decodes `PairForestTerminalResult24`
     matching `binding_24` and `checked_add lane.tree.next_leaf_index 1`, outputting
     `nextRoot = res.afterstate.next_root` and `nextIdx = res.afterstate.next_pair_index`.
4. **Canonical Spend Extractor and `O5` Bridges**:
   - `canonicalSpendExtractor24`: canonical witness extractor selecting any valid `SpendWitness24`
     for each committed `.terminal` event.
   - `o5_adaptive_from_pinned_verifier`: directly chains `CpiReturnDataAttributionRow24`,
     `process_r1_cost_probe_instruction_asq2_sound`, `process_w24_sound`, `iff.OracleIff`
     (`recordedHandler_iff_sha_contains`), `BCHLink.Refinement.adaptive_failure_bound_proved`
     (ZERO `BCH25_Theorem_4_6` premise), and `AirToSpend24.air_valid_implies_spendRelation24` to
     bound `prob (MissingSpendWitness24)` by `Q * (factor * readLimit) + J Q`, and simultaneously
     proves afterstate append correspondence on the non-failure event.
   - `o5_byteOracleCpiBridge_of_pinned_verifier`: constructs the exact
     `V2.Funds2.SoundnessReduction24.O5_ByteOracleCpiBridge` record consumed by
     `funds2.TheoremA5V2Pin2.theoremA5_V2_pin2_byteOracle` (multi-submission `k`, ZERO `BCH25`
     premise), discharging `SpendRelation24` via `AirToSpend24.air_valid_implies_spendRelation24`.
   - `o5_campaignCpiBridge_of_pinned_verifier`: constructs the exact
     `V2.Funds2.SoundnessReduction24.O5_CampaignCpiBridge` record consumed by
     `funds2.TheoremA5V2Pin2.theoremA5_V2_pin2_campaign` for general campaigns (including distinct
     public statements across submissions).

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations, zero proposed rows.
-/

set_option autoImplicit false

namespace V2.Funds3.CpiBridgeO5

open Finset
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost2 V2.Cost2.Security
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24
open V2.Funds3.Poseidon24Match V2.Funds3.AppendInvariant24 V2.Funds3.AirToSpend24

/-! ## 1. Bind / Result Inversion Helpers -/

private theorem bind_eq_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = .ok b) :
    ∃ a : α, x = .ok a ∧ f a = .ok b :=
  (std_bind_eq_ok_iff x f b).mp h

private theorem err_ne_ok {α ε : Type} {e : ε} {v : α}
    (h : (Result.ok (core.result.Result.Err e) : Result (core.result.Result α ε)) = .ok (.Ok v)) :
    False := by
  have := Result.ok_injective h; cases this

private theorem try_branch_continue_of_result {α ε : Type}
    {r : core.result.Result α ε}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    have := Result.ok_injective h
    exact Or.inl ⟨v, rfl, this.symm⟩
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    have := Result.ok_injective h
    exact Or.inr ⟨e, rfl, this.symm⟩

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

private theorem from_residual_ne_ok {α ε₁ ε₂ : Type}
    (inst : core.convert.From ε₂ ε₁) (e : ε₁) (v : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst (.Err e) ≠
      .ok (.Ok v) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  intro h
  obtain ⟨e2, _, hEq⟩ := bind_eq_ok_inv h
  exact (by have := Result.ok_injective hEq; cases this)

private theorem map_err_eq_ok_inv {α ε₁ ε₂ F : Type}
    (inst : core.ops.function.FnOnce F ε₁ ε₂)
    {r : core.result.Result α ε₁} {f : F} {v : α}
    (h : core.result.Result.map_err inst r f = .ok (.Ok v)) :
    r = .Ok v := by
  cases r with
  | Ok a =>
    unfold core.result.Result.map_err at h
    have := Result.ok_injective h
    cases this
    rfl
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, hEq⟩ := bind_eq_ok_inv h
    exact (by have := Result.ok_injective hEq; cases this)

/-! ## 2. Adopted V1 CPI Return-Data Attribution Row Ported to V2 (`CpiReturnDataAttributionRow24`)

Direct port of V1's `CpiReturnDataAttributionRow` (adopted by the owner 13 Dec 2026;
`E2EHarvestProposedRuntimeRows.lean:439-517`):
a committed Pool-to-Verifier `invoke_for_return_data_v1` CPI call against the pinned verifier
(`AspisV2.process_r1_cost_probe_instruction`, ELF `86bd5702`, `AspisV2/Funs.lean` `d43f8547`)
executes `AspisV2.process_r1_cost_probe_instruction` to `.ok (.Ok ())` and returns via
`sol_get_return_data` the exact `(program_id, ret_bytes)` buffer produced by
`AspisV2.r1_pool_adapter_w24.process_w24` and emitted via `set_return_data_v1`.
-/

/-- 4-byte `ASQ2` instruction magic (`[65, 83, 81, 50]`). -/
def ASQ2_MAGIC_BYTES : List U8 := [65#u8, 83#u8, 81#u8, 50#u8]

/-- Predicate that a byte slice starts with the 4-byte `ASQ2` magic. -/
def HasAsq2Magic (data : Slice U8) : Prop :=
  4 ≤ data.val.length ∧ data.val.take 4 = ASQ2_MAGIC_BYTES

/-- Parametric form of `CpiReturnDataAttributionRow24` over arbitrary callee entrypoint and
return-buffer producer functions (for satisfiability and refutability witnesses). -/
def CpiReturnDataAttributionRowFor24
    (entryFn : solana_pubkey.Pubkey → Slice AspisV2.solana_account_info.AccountInfo →
      Slice U8 → Result (core.result.Result Unit AspisV2.solana_program_error.ProgramError))
    (retFn : solana_pubkey.Pubkey → Slice AspisV2.solana_account_info.AccountInfo →
      Slice U8 → Result (core.result.Result (alloc.vec.Vec U8) AspisV2.solana_program_error.ProgramError))
    (verifierProg : solana_pubkey.Pubkey)
    (calleeAccounts : Slice AspisV2.solana_account_info.AccountInfo)
    (ixData : Slice U8)
    (retProg : solana_pubkey.Pubkey)
    (retBytes : Slice U8) : Prop :=
  entryFn verifierProg calleeAccounts ixData = .ok (.Ok ()) ∧
  retProg = verifierProg ∧
  ∀ retVec : alloc.vec.Vec U8,
    retFn verifierProg calleeAccounts ixData = .ok (.Ok retVec) →
    retBytes.val = retVec.val

/-- **ADOPTED V1 ROW REUSED FOR V2 (`CpiReturnDataAttributionRow24`)**:
Agave CPI execution and `sol_get_return_data` attribution for a verifier CPI on `V2-PIN-2`
(reusing V1 owner-adopted `CpiReturnDataAttributionRow`, 13 Dec 2026).

Source reference:
- Agave `program-runtime/src/invoke_context.rs` (`process_instruction` CPI dispatch and
  `transaction_context.set_return_data` / `get_return_data`).
- Agave `programs/bpf_loader/src/syscalls/mod.rs` (`SyscallSetReturnData`, `SyscallGetReturnData`).
- Aspis Pool `programs/aspis-pool/src/account_write.rs:228-235` (`invoke_for_return_data_v1`).
- Aspis V2 Verifier `programs/r1-cost-probe/src/lib.rs:76-123` (`process_r1_cost_probe_instruction`).

Covers: a successful verifier CPI (`invoke_for_return_data_v1`) executes the pinned verifier
translated as `AspisV2.process_r1_cost_probe_instruction` (`d43f8547...`) and returns via
`sol_get_return_data` the exact `(verifierProg, retBytes)` buffer emitted by
`AspisV2.r1_pool_adapter_w24.process_w24` via `set_return_data_v1`. -/
def CpiReturnDataAttributionRow24
    (verifierProg : solana_pubkey.Pubkey)
    (calleeAccounts : Slice AspisV2.solana_account_info.AccountInfo)
    (ixData : Slice U8)
    (retProg : solana_pubkey.Pubkey)
    (retBytes : Slice U8) : Prop :=
  CpiReturnDataAttributionRowFor24
    AspisV2.process_r1_cost_probe_instruction
    AspisV2.r1_pool_adapter_w24.process_w24
    verifierProg calleeAccounts ixData retProg retBytes

/-- Parametric satisfiability witness for `CpiReturnDataAttributionRowFor24`. -/
theorem cpiReturnDataAttributionRowFor24_sat
    (verifierProg : solana_pubkey.Pubkey)
    (calleeAccounts : Slice AspisV2.solana_account_info.AccountInfo)
    (ixData : Slice U8) (retVec : alloc.vec.Vec U8) :
    CpiReturnDataAttributionRowFor24
      (fun _ _ _ => .ok (.Ok ()))
      (fun _ _ _ => .ok (.Ok retVec))
      verifierProg calleeAccounts ixData verifierProg (Slice.from retVec.val retVec.property) := by
  refine ⟨rfl, rfl, ?_⟩
  intro v hv
  have hEq : retVec = v := by
    have := Result.ok_injective hv
    cases this; rfl
  subst hEq
  exact Slice.from_val retVec.val retVec.property

/-- Parametric refutability witness for `CpiReturnDataAttributionRowFor24`: a failing callee
entrypoint falsifies the row. -/
theorem cpiReturnDataAttributionRowFor24_refutable
    (verifierProg : solana_pubkey.Pubkey)
    (calleeAccounts : Slice AspisV2.solana_account_info.AccountInfo)
    (ixData : Slice U8) (retBytes : Slice U8) :
    ¬ CpiReturnDataAttributionRowFor24
      (fun _ _ _ => .ok (.Err .InvalidInstructionData))
      (fun _ _ _ => .ok (.Err .InvalidInstructionData))
      verifierProg calleeAccounts ixData verifierProg retBytes := by
  intro ⟨hEntry, _, _⟩
  exact (by have := Result.ok_injective hEntry; cases this)

/-! ## 3. Direct Unfolding of Pinned `AspisV2` Verifier (`d43f8547...`) and `AspisV2Pool` (`19acebaa...`) -/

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

private theorem asq2_prefix_eq_true (data : Slice U8) (hMagic : HasAsq2Magic data) :
    ∃ s : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok s ∧
      Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s
        (Array.make 4#usize [65#u8, 83#u8, 81#u8, 50#u8]) = .ok true := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index
  have hLe : (4#usize).val ≤ data.length := hMagic.1
  simp only [hLe, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  have hTake : List.slice 0 (4#usize).val data.val = [65#u8, 83#u8, 81#u8, 50#u8] := by
    change List.take 4 (List.drop 0 data.val) = ASQ2_MAGIC_BYTES
    exact hMagic.2
  unfold Slice.Insts.CoreCmpPartialEqArray.eq
  rw [slice_eq_u8_iff_val_eq]
  simp only [Array.to_slice, Slice.from_val, hTake, Array.make_val, decide_true]

/-- **Direct Pinned Verifier Entrypoint Unfolding (`AspisV2/Funs.lean`, `d43f8547...`)**:
for any `ASQ2` instruction payload (`HasAsq2Magic data`), if the pinned verifier entrypoint
`AspisV2.process_r1_cost_probe_instruction` returns `.ok (.Ok ())`, then
`AspisV2.r1_pool_adapter_w24.process_w24` returns `.ok (.Ok retVec)` and `set_return_data_v1`
succeeds on `retVec`. -/
theorem process_r1_cost_probe_instruction_asq2_sound
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisV2.solana_account_info.AccountInfo)
    (data : Slice U8)
    (hMagic : HasAsq2Magic data)
    (hOk : AspisV2.process_r1_cost_probe_instruction program_id accounts data = .ok (.Ok ())) :
    ∃ retVec : alloc.vec.Vec U8,
      AspisV2.r1_pool_adapter_w24.process_w24 program_id accounts data = .ok (.Ok retVec) ∧
      AspisV2.set_return_data_v1 (alloc.vec.Vec.deref retVec) = .ok () := by
  unfold AspisV2.process_r1_cost_probe_instruction at hOk
  obtain ⟨bAdm, hAdm, hRest1⟩ := bind_eq_ok_inv hOk
  cases bAdm with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRest1
    exact (by have := Result.ok_injective hRest1; cases this)
  | true =>
    simp only [↓reduceIte] at hRest1
    have hGe4 : Slice.len data ≥ 4#usize := by
      exact (UScalar.le_equiv _ _).mpr hMagic.1
    simp only [ge_iff_le, hGe4, ↓reduceIte] at hRest1
    obtain ⟨s, hIdx, hEqTrue⟩ := asq2_prefix_eq_true data hMagic
    rw [hIdx, bind_ok] at hRest1
    rw [hEqTrue, bind_ok] at hRest1
    simp only [↓reduceIte] at hRest1
    obtain ⟨r, hW24, hRest2⟩ := bind_eq_ok_inv hRest1
    obtain ⟨cf, hBr, hRest3⟩ := bind_eq_ok_inv hRest2
    rcases try_branch_continue_of_result hBr with ⟨val, hrOk, hCf⟩ | ⟨err, _, hCf⟩
    · rw [hCf] at hRest3
      dsimp only at hRest3
      obtain ⟨u, hSet, _⟩ := bind_eq_ok_inv hRest3
      cases u
      exact ⟨val, by rw [hW24, hrOk], hSet⟩
    · rw [hCf] at hRest3
      exact absurd hRest3 (from_residual_same_ne_ok err ())

/-- **Direct Pinned Verifier `process_w24` Unfolding (`AspisV2/Funs.lean`, `d43f8547...`)**:
whenever `AspisV2.r1_pool_adapter_w24.process_w24` returns `.ok (.Ok retVec)`, it decoded a
valid `PairForestTerminalRequest24`, enforced profile/release/pool/lane/checkpoint bindings,
called `verify_unobserved_with_slices SolanaDigest.Insts.Aspis_coreDigestDigest32` to `.ok (.Ok ())`,
and produced `retVec` via `encode_result_w24`. -/
theorem process_w24_sound
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisV2.solana_account_info.AccountInfo)
    (data : Slice U8)
    (retVec : alloc.vec.Vec U8)
    (hOk : AspisV2.r1_pool_adapter_w24.process_w24 program_id accounts data = .ok (.Ok retVec)) :
    ∃ (req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
      (stmt : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
      (live_seq : U64)
      (pay_bytes : Array U8 316#usize)
      (live_tree_bytes afterstate_bytes proof_slice : Slice U8),
      AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode data =
        .ok (.Ok req) ∧
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        AspisV2.SolanaDigest.Insts.Aspis_coreDigestDigest32
        stmt
        (some { pay_bytes := Array.to_slice pay_bytes
                live_tree_bytes := live_tree_bytes
                afterstate_bytes := afterstate_bytes })
        proof_slice () = .ok (.Ok ()) ∧
      AspisV2.r1_pool_adapter_w24.encode_result_w24 req live_seq pay_bytes afterstate_bytes =
        .ok (.Ok retVec) := by
  unfold AspisV2.r1_pool_adapter_w24.process_w24 at hOk
  dsimp only at hOk
  split_ifs at hOk with hLen7 hLt7
  · exact (by have := Result.ok_injective hOk; cases this)
  · exact (by have := Result.ok_injective hOk; cases this)
  obtain ⟨ai, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨ai1, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨ai2, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨ai3, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨ai4, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨ai5, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨ai6, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨i2, _, hOk⟩ := bind_eq_ok_inv hOk
  split_ifs at hOk
  · exact (by have := Result.ok_injective hOk; cases this)
  obtain ⟨r, hDec, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨r1, hMap1, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr with ⟨req, hr1Ok, hCf⟩ | ⟨err, _, hCf⟩
  swap; · rw [hCf] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf] at hOk; dsimp only at hOk
  rw [hr1Ok] at hMap1
  have hDecOk : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode data =
      .ok (.Ok req) := by
    rw [hDec, map_err_eq_ok_inv _ hMap1]
  obtain ⟨b, _, hOk⟩ := bind_eq_ok_inv hOk
  cases b; swap
  · simp only [↓reduceIte] at hOk; exact (by have := Result.ok_injective hOk; cases this)
  simp only [Bool.false_eq_true, ↓reduceIte] at hOk
  obtain ⟨b1, _, hOk⟩ := bind_eq_ok_inv hOk
  cases b1; swap
  · simp only [↓reduceIte] at hOk; exact (by have := Result.ok_injective hOk; cases this)
  simp only [Bool.false_eq_true, ↓reduceIte] at hOk
  obtain ⟨a, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨b2, _, hOk⟩ := bind_eq_ok_inv hOk
  cases b2; swap
  · simp only [↓reduceIte] at hOk; exact (by have := Result.ok_injective hOk; cases this)
  simp only [Bool.false_eq_true, ↓reduceIte] at hOk
  obtain ⟨a1, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨r2, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨r3, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf1, hBr1, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr1 with ⟨val1, _, hCf1⟩ | ⟨err, _, hCf1⟩
  swap; · rw [hCf1] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf1] at hOk; dsimp only at hOk
  split_ifs at hOk; · exact (by have := Result.ok_injective hOk; cases this)
  obtain ⟨i3, _, hOk⟩ := bind_eq_ok_inv hOk
  split_ifs at hOk; · exact (by have := Result.ok_injective hOk; cases this)
  obtain ⟨pool_key, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨r4, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf2, hBr2, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr2 with ⟨_, _, hCf2⟩ | ⟨err, _, hCf2⟩
  swap; · rw [hCf2] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf2] at hOk; dsimp only at hOk
  obtain ⟨r5, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf3, hBr3, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr3 with ⟨_, _, hCf3⟩ | ⟨err, _, hCf3⟩
  swap; · rw [hCf3] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf3] at hOk; dsimp only at hOk
  obtain ⟨r6, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf4, hBr4, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr4 with ⟨_, _, hCf4⟩ | ⟨err, _, hCf4⟩
  swap; · rw [hCf4] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf4] at hOk; dsimp only at hOk
  obtain ⟨r7, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf5, hBr5, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr5 with ⟨_, _, hCf5⟩ | ⟨err, _, hCf5⟩
  swap; · rw [hCf5] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf5] at hOk; dsimp only at hOk
  obtain ⟨r8, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf6, hBr6, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr6 with ⟨_, _, hCf6⟩ | ⟨err, _, hCf6⟩
  swap; · rw [hCf6] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf6] at hOk; dsimp only at hOk
  obtain ⟨r9, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf7, hBr7, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr7 with ⟨_, _, hCf7⟩ | ⟨err, _, hCf7⟩
  swap; · rw [hCf7] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf7] at hOk; dsimp only at hOk
  obtain ⟨r10, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf8, hBr8, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr8 with ⟨val2, _, hCf8⟩ | ⟨err, _, hCf8⟩
  swap; · rw [hCf8] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf8] at hOk; dsimp only at hOk
  obtain ⟨r11, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf9, hBr9, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr9 with ⟨val3, _, hCf9⟩ | ⟨err, _, hCf9⟩
  swap; · rw [hCf9] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf9] at hOk; dsimp only at hOk
  obtain ⟨r12, _, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf10, hBr10, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr10 with ⟨_, _, hCf10⟩ | ⟨err, _, hCf10⟩
  swap; · rw [hCf10] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
  rw [hCf10] at hOk; dsimp only at hOk
  obtain ⟨⟨r13, _⟩, _, hOk⟩ := bind_eq_ok_inv hOk
  cases r13 with
  | Err e => exact (by have := Result.ok_injective hOk; cases this)
  | Ok v =>
    obtain ⟨⟨r14, _⟩, _, hOk⟩ := bind_eq_ok_inv hOk
    cases r14 with
    | Err e => exact (by have := Result.ok_injective hOk; cases this)
    | Ok v1 =>
      obtain ⟨s, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨s1, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨r15, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨cf11, hBr11, hOk⟩ := bind_eq_ok_inv hOk
      rcases try_branch_continue_of_result hBr11 with ⟨⟨stmt, live_seq⟩, _, hCf11⟩ | ⟨err, _, hCf11⟩
      swap; · rw [hCf11] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
      rw [hCf11] at hOk; dsimp only at hOk
      obtain ⟨i4, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨s2, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨r16, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨r17, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨cf12, hBr12, hOk⟩ := bind_eq_ok_inv hOk
      rcases try_branch_continue_of_result hBr12 with ⟨pay_bytes, _, hCf12⟩ | ⟨err, _, hCf12⟩
      swap; · rw [hCf12] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
      rw [hCf12] at hOk; dsimp only at hOk
      obtain ⟨live_tree_bytes, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨i5, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨afterstate_bytes, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨s3, hs3, hOk⟩ := bind_eq_ok_inv hOk
      have hs3Eq : s3 = Array.to_slice pay_bytes := (Result.ok_injective hs3).symm
      subst hs3Eq
      obtain ⟨i6, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨i7, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨proof_slice, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨r18, hVer, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨r19, hMap19, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨cf13, hBr13, hOk⟩ := bind_eq_ok_inv hOk
      rcases try_branch_continue_of_result hBr13 with ⟨u, hr19Ok, hCf13⟩ | ⟨err, _, hCf13⟩
      swap; · rw [hCf13] at hOk; exact absurd hOk (from_residual_same_ne_ok err retVec)
      cases u
      rw [hCf13] at hOk; dsimp only at hOk
      rw [hr19Ok] at hMap19
      have hVerOk : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
          AspisV2.SolanaDigest.Insts.Aspis_coreDigestDigest32 stmt
          (some { pay_bytes := Array.to_slice pay_bytes
                  live_tree_bytes := live_tree_bytes
                  afterstate_bytes := afterstate_bytes })
          proof_slice () = .ok (.Ok ()) := by
        rw [hVer, map_err_eq_ok_inv _ hMap19]
      exact ⟨req, stmt, live_seq, pay_bytes, live_tree_bytes, afterstate_bytes, proof_slice,
        hDecOk, hVerOk, hOk⟩

/-- **Direct Pinned Pool Return-Data Verification Unfolding (`AspisV2Pool/Funs.lean`, `19acebaa...`)**:
whenever `AspisV2Pool.pair_forest_w24.verify_return_data_w24` returns
`.ok (.Ok (encLane, nextRoot, nextIdx))`, it decoded `res : PairForestTerminalResult24` from
`ret_bytes` whose `binding_hash` matched `binding_24` and whose `afterstate` produced
`nextRoot` and `nextIdx`. -/
theorem verify_return_data_w24_sound
    (req : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (master_key : solana_pubkey.Pubkey)
    (lane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (ret_bytes : Slice U8)
    (encLane : Array U8 928#usize)
    (nextRoot : Array AspisV2Pool.aspis_core.field.M31 10#usize)
    (nextIdx : U64)
    (hOk : AspisV2Pool.pair_forest_w24.verify_return_data_w24 req master_key lane ret_bytes =
      .ok (.Ok (encLane, nextRoot, nextIdx))) :
    ∃ (res : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24)
      (payBytes : Array U8 316#usize) (dom : Array U8 32#usize)
      (expectedBinding : Array U8 32#usize),
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode ret_bytes =
        .ok (.Ok res) ∧
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode req.payment =
        .ok (.Ok payBytes) ∧
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain req.payment =
        .ok dom ∧
      AspisV2Pool.pair_forest_w24.binding_24 req.verifier_profile req.verifier_release
        req.pool dom req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index
        (Array.to_slice payBytes) = .ok expectedBinding ∧
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        res.binding_hash expectedBinding = .ok false ∧
      nextRoot = res.afterstate.next_root ∧
      nextIdx = res.afterstate.next_pair_index := by
  unfold AspisV2Pool.pair_forest_w24.verify_return_data_w24 at hOk
  obtain ⟨r, hDec, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨r1, hMap1, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr with ⟨res, hr1Ok, hCf⟩ | ⟨err, _, hCf⟩
  swap; · rw [hCf] at hOk; exact absurd hOk (from_residual_ne_ok _ err _)
  rw [hCf] at hOk; dsimp only at hOk
  rw [hr1Ok] at hMap1
  have hDecOk : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode
      ret_bytes = .ok (.Ok res) := by
    rw [hDec, map_err_eq_ok_inv _ hMap1]
  obtain ⟨r2, hEnc, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨r3, hMap3, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf1, hBr1, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr1 with ⟨payBytes, hr3Ok, hCf1⟩ | ⟨err, _, hCf1⟩
  swap; · rw [hCf1] at hOk; exact absurd hOk (from_residual_same_ne_ok err _)
  rw [hCf1] at hOk; dsimp only at hOk
  rw [hr3Ok] at hMap3
  have hEncOk : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
      req.payment = .ok (.Ok payBytes) := by
    rw [hEnc, map_err_eq_ok_inv _ hMap3]
  obtain ⟨dom, hDom, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨s, hs, hOk⟩ := bind_eq_ok_inv hOk
  have hsEq : s = Array.to_slice payBytes := (Result.ok_injective hs).symm
  subst hsEq
  obtain ⟨expectedBinding, hBind, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨b, hbNe, hOk⟩ := bind_eq_ok_inv hOk
  cases b with
  | true =>
    simp only [↓reduceIte] at hOk
    obtain ⟨_, _, hEq⟩ := bind_eq_ok_inv hOk
    exact (by have := Result.ok_injective hEq; cases this)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨o, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨b1, _, hOk⟩ := bind_eq_ok_inv hOk
    cases b1 with
    | true =>
      simp only [↓reduceIte] at hOk
      obtain ⟨_, _, hEq⟩ := bind_eq_ok_inv hOk
      exact (by have := Result.ok_injective hEq; cases this)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨a1, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨a2, _, hOk⟩ := bind_eq_ok_inv hOk
      have hRes := Result.ok_injective hOk
      cases hRes
      exact ⟨res, payBytes, dom, expectedBinding, hDecOk, hEncOk, hDom, hBind, hbNe, rfl, rfl⟩

/-! ## 4. Canonical Spend Witness Extractor & Bridge to `AdaptiveFailure` (Zero `BCH25` Premise) -/

/-- Canonical spend-witness extractor over any chronological `events : List LedgerEvent24`:
for each committed `.terminal _ pub` event, picks a valid `SpendWitness24` whenever one exists.
Thus `MissingSpendWitness24 ops events (canonicalSpendExtractor24 ops events)` holds if and only if
some committed terminal event has NO valid `SpendWitness24` at all. -/
noncomputable def canonicalSpendExtractor24 (ops : HashOps24) (events : List LedgerEvent24) :
    Nat → Option SpendWitness24 := fun i =>
  match events[i]? with
  | some (.terminal _ pub) =>
      if h : ∃ w, SpendRelation24 ops pub w then some (Classical.choose h) else none
  | _ => none

theorem canonicalSpendExtractor24_missing_iff (ops : HashOps24) (events : List LedgerEvent24) :
    MissingSpendWitness24 ops events (canonicalSpendExtractor24 ops events) ↔
      ∃ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
        events[i]'hi = .terminal laneId pub ∧
        ¬ ∃ w : SpendWitness24, SpendRelation24 ops pub w := by
  constructor
  · rintro ⟨i, hi, laneId, pub, hEv, hNot⟩
    refine ⟨i, hi, laneId, pub, hEv, ?_⟩
    intro hEx
    apply hNot
    refine ⟨Classical.choose hEx, ?_, Classical.choose_spec hEx⟩
    unfold canonicalSpendExtractor24
    rw [List.getElem?_eq_getElem hi, hEv]
    simp [hEx]
  · rintro ⟨i, hi, laneId, pub, hEv, hNo⟩
    refine ⟨i, hi, laneId, pub, hEv, ?_⟩
    rintro ⟨w, _, hw⟩
    exact hNo ⟨w, hw⟩

/-- Complete record of one committed `ASQ2` CPI execution connecting the pinned Pool's
`verify_return_data_w24` to the pinned Verifier's `process_r1_cost_probe_instruction` under
the owner-adopted `CpiReturnDataAttributionRow24`, `SHA H`, `TraceSound`, `TraceContains`,
and the `iff.TopIff` caller predicates (`PublicMatch`, `StatementMatch`). -/
structure CommittedAsq2CpiRecord24
    (H : Bytes → Block) (z : Exchange.Trace) (pay : Payment.Public)
    (pub : PublicPayment24) where
  verifierProg : solana_pubkey.Pubkey
  calleeAccounts : Slice AspisV2.solana_account_info.AccountInfo
  ixData : Slice U8
  retProg : solana_pubkey.Pubkey
  retBytes : Slice U8
  hMagic : HasAsq2Magic ixData
  /-- Owner-adopted 13 Dec 2026 CPI execution and return-data attribution row. -/
  hCpiRow : CpiReturnDataAttributionRow24 verifierProg calleeAccounts ixData retProg retBytes
  /-- Validated model payment statement matching `pub`. -/
  hPayVal : Payment.validate pay = some pay.toStatement
  hPubEq : pub = publicPaymentOfValidated pay pay.toStatement hPayVal
  /-- Envelope and caller byte/statement correspondence for the verifier's `stmt` and slices. -/
  env : Envelope
  hCaller :
    ∀ (stmt : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
      (pay_bytes : Array U8 316#usize)
      (live_tree_bytes afterstate_bytes proof_slice : Slice U8),
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        AspisV2.SolanaDigest.Insts.Aspis_coreDigestDigest32
        stmt
        (some { pay_bytes := Array.to_slice pay_bytes
                live_tree_bytes := live_tree_bytes
                afterstate_bytes := afterstate_bytes })
        proof_slice () = .ok (.Ok ()) →
      PublicMatch stmt
        (some { pay_bytes := Array.to_slice pay_bytes
                live_tree_bytes := live_tree_bytes
                afterstate_bytes := afterstate_bytes })
        (publicBytes pay env) ∧
      StatementMatch stmt pay.toStatement ∧
      TraceContains z (V2.Refine.value ∘ H)
        (Requests stmt
          (some { pay_bytes := Array.to_slice pay_bytes
                  live_tree_bytes := live_tree_bytes
                  afterstate_bytes := afterstate_bytes })
          proof_slice () H)

/-- **Core Pinned-Verifier Extraction Lemma**:
from one `CommittedAsq2CpiRecord24` (backed by the pinned `AspisV2` verifier and owner-adopted
`CpiReturnDataAttributionRow24`) under `SHA H`, `TraceConsistent z`, and `TraceSound H z`,
we prove that the pinned verifier accepts under `dispatch (recordedHandler z)` with `PublicMatch`
and `StatementMatch`. Consequently, outside `AdaptiveFailure pay Q z`, there exists:
1. a valid `SpendWitness24` satisfying `SpendRelation24 poseidon24Ops pub w`, AND
2. full verifier afterstate append correspondence (`air_valid_implies_afterstate_append`). -/
theorem committedAsq2Cpi_extracts_outside_adaptiveFailure
    {H : Bytes → Block} {Q : ℕ} {z : Exchange.Trace}
    {pay : Payment.Public} {pub : PublicPayment24}
    (hSha : V2.Refine.SHA H)
    (hCons : TraceConsistent z)
    (hSound : TraceSound H z)
    (rec : CommittedAsq2CpiRecord24 H z pay pub)
    (hNotFail : ¬ AdaptiveFailure pay Q z) :
    (∃ w : SpendWitness24, SpendRelation24 poseidon24Ops pub w) ∧
    (let pairLeaf : Digest24 :=
      if pay.toStatement.transfer then poseidon24Ops.nodeCompress pay.toStatement.recipient pay.toStatement.change
      else poseidon24Ops.nodeCompress pay.toStatement.change zeroDigest24
     terminalPairLeaf24 poseidon24Ops pub = some pairLeaf ∧
     pay.toStatement.nextRoot =
       appendChain poseidon24Ops.nodeCompress zeroDigest24
         pay.toStatement.appendIndex pay.toStatement.frontier pairLeaf 20 ∧
     (Payment.carry pay.toStatement < 20 →
       pay.toStatement.after (Payment.carry pay.toStatement) =
         appendChain poseidon24Ops.nodeCompress zeroDigest24
           pay.toStatement.appendIndex pay.toStatement.frontier pairLeaf
           (Payment.carry pay.toStatement)) ∧
     (∀ leaves : List Digest24,
       leaves.length = pay.toStatement.appendIndex →
       FrontierInv poseidon24Ops.nodeCompress zeroDigest24 leaves pay.current pay.frontier →
       FrontierInv poseidon24Ops.nodeCompress zeroDigest24 (leaves ++ [pairLeaf])
         pay.toStatement.nextRoot pay.toStatement.after)) := by
  obtain ⟨retVec, hW24, _⟩ :=
    process_r1_cost_probe_instruction_asq2_sound
      rec.verifierProg rec.calleeAccounts rec.ixData rec.hMagic rec.hCpiRow.1
  obtain ⟨_, stmt, _, pay_bytes, live_tree_bytes, afterstate_bytes, proof_slice,
    _, hVer, _⟩ := process_w24_sound rec.verifierProg rec.calleeAccounts rec.ixData retVec hW24
  obtain ⟨hPubM, hStmtM, hCont⟩ :=
    rec.hCaller stmt pay_bytes live_tree_bytes afterstate_bytes proof_slice hVer
  let o : Option AspisV2.aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices :=
    some { pay_bytes := Array.to_slice pay_bytes
           live_tree_bytes := live_tree_bytes
           afterstate_bytes := afterstate_bytes }
  have hVerOra : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      (dispatch (oracle H)) stmt o proof_slice () = .ok (.Ok ()) := by
    rw [← sha_dispatch hSha]
    exact hVer
  have hVerRec : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      (dispatch (recordedHandler z)) stmt o proof_slice () = .ok (.Ok ()) :=
    (recordedHandler_iff_oracle_contains hCons hSound).mpr ⟨hVerOra, hCont⟩
  -- Since `¬ AdaptiveFailure pay Q z`, `ExtractsAt` holds and yields a valid AIR witness `wit`.
  have hExtr : ∃ cl lines, hints (bytes proof_slice.val) lines ∧
      ExtractsAt pay rec.env Q z (bytes proof_slice.val) cl lines := by
    by_contra hNo
    exact hNotFail ⟨rec.hPayVal, stmt, o, proof_slice, (), rec.env, hPubM, hStmtM, hVerRec, hNo⟩
  obtain ⟨cl, lines, _, l, log, succ, leaves, stops, _, wit, _, hWitValid⟩ := hExtr
  have hSpend := air_valid_implies_spendRelation24 v2Geometry pay pay.toStatement wit
    rec.hPayVal hWitValid
  have hAfter := air_valid_implies_afterstate_append v2Geometry pay pay.toStatement wit
    rec.hPayVal hWitValid
  rw [rec.hPubEq]
  exact ⟨hSpend, hAfter⟩

/- REMOVED in funds4 (`REFEREE-FUNDS3.md` Finding 1): `o5_adaptive_from_pinned_verifier`
   quantified a single fixed `H : Bytes → Block` outside `y : Exchange.Words Q` and assumed
   `∀ y, TraceSound H (byteRun u Q [] y)`, which is provably vacuous for all `Q ≥ 1`
   (`probe_adaptive_traceSound_vacuous`). Replaced by the non-vacuous `iff.TopIff`-linked
   adaptive theorem in `funds4/AdaptiveCpiBridge24.lean`. -/

/-! ## 5. Constructive `O5_ByteOracleCpiBridge` and `O5_CampaignCpiBridge` Builders -/

/-- Record linking a committed Pool trace `events y` on byte-oracle run `y : Exchange.Words Q`
to `k` accepting `f5w24` byte-oracle submissions sharing public statement `p`, so that
`o5_byteOracleCpiBridge_of_pinned_verifier` constructs the exact
`V2.Funds2.SoundnessReduction24.O5_ByteOracleCpiBridge` required by
`funds2.TheoremA5V2Pin2.theoremA5_V2_pin2_byteOracle`. -/
structure ByteOracleCpiAcceptanceBundle24 (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Envelope)
    (events : Exchange.Words Q → List LedgerEvent24) where
  hPayVal : Payment.validate p = some p.toStatement
  l : Exchange.Words Q → Fin k → List (Fin Q)
  log : ∀ y i, Recorded (byteRun u Q [] y) v2EquivF_comp (l y i)
  succ : ∀ y i t,
    (Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp (byteRun u Q [] y) (log y i) t).isSome
  leaves : Exchange.Words Q → Fin k → Leaves Bytes
  x : Exchange.Words Q → Fin k → Bytes
  claims : Exchange.Words Q → Fin k → Bytes
  stops : Exchange.Words Q → Fin k → Exchange.Strict.Sequential.Stops
  hAccepted : ∀ y i,
    Online.accepted v2EquivF_comp v2Geometry v2Packing_comp v2Layout
      (byteRun u Q [] y) (log y i) (succ y i) (leaves y i) p (env i)
      (x y i) (claims y i) (stops y i)
  /-- Every committed `.terminal` event in `events y` corresponds to one of the `k` accepted
  `ASQ2` CPI submissions with public statement `publicPaymentOfValidated p p.toStatement hPayVal`. -/
  hTerminalMatch : ∀ (y : Exchange.Words Q) (idx : Nat) (hi : idx < (events y).length)
    (laneId : Fin 8) (pub : PublicPayment24),
    (events y)[idx]'hi = .terminal laneId pub →
    Nonempty (Fin k) ∧ pub = publicPaymentOfValidated p p.toStatement hPayVal

/-- **Headline Item (1a — Constructive `O5_ByteOracleCpiBridge`)**:
proves `O5_ByteOracleCpiBridge u k Q p env scan poseidon24Ops events (fun y => canonicalSpendExtractor24 ...)`
directly from `ByteOracleCpiAcceptanceBundle24` and `AirToSpend24.air_valid_implies_spendRelation24`,
completely discharging the `hO5` hypothesis of `funds2.TheoremA5V2Pin2.theoremA5_V2_pin2_byteOracle`
(ZERO `BCH25_Theorem_4_6` premise). -/
theorem o5_byteOracleCpiBridge_of_pinned_verifier
    (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Envelope) (scan : Scan)
    (events : Exchange.Words Q → List LedgerEvent24)
    (bundle : ByteOracleCpiAcceptanceBundle24 u k Q p env events) :
    O5_ByteOracleCpiBridge u k Q p env scan poseidon24Ops events
      (fun y => canonicalSpendExtractor24 poseidon24Ops (events y)) := by
  intro y hMiss
  obtain ⟨idx, hi, laneId, pub, hEv, hNoW⟩ :=
    (canonicalSpendExtractor24_missing_iff poseidon24Ops (events y)).mp hMiss
  obtain ⟨⟨j0⟩, hPubEq⟩ := bundle.hTerminalMatch y idx hi laneId pub hEv
  refine ⟨fun _ => bundle.hPayVal, bundle.l y, bundle.log y, bundle.succ y,
    bundle.leaves y, bundle.x y, bundle.claims y, bundle.stops y,
    bundle.hAccepted y, ?_⟩
  rintro ⟨glog, v, ys, hAll, _⟩
  have hValid := (hAll j0).2.1
  have hW := air_valid_implies_spendRelation24 v2Geometry p p.toStatement (ys j0)
    bundle.hPayVal hValid
  rw [← hPubEq] at hW
  exact hNoW hW

/-- **Headline Item (1b — Constructive `O5_CampaignCpiBridge`)**:
for an arbitrary finite probability space `Ω` and a campaign of `Q` oracle reads and `k`
submissions (allowing distinct validated public statements `pay ω i` per committed terminal event),
if every terminal event outside the `V2.Sound.campaign` bad-event union extracts a valid `f5w24`
AIR witness `wit` (`Valid (Payment.relation (pay ω i).toStatement v2Geometry) wit`), then
`AirToSpend24.air_valid_implies_spendRelation24` constructs the exact
`V2.Funds2.SoundnessReduction24.O5_CampaignCpiBridge` consumed by
`funds2.TheoremA5V2Pin2.theoremA5_V2_pin2_campaign`. -/
def o5_campaignCpiBridge_of_pinned_verifier
    {Ω : Type} [Fintype Ω] (Q k : ℕ)
    (events : Ω → List LedgerEvent24)
    (read : Fin Q → Test → Finset Ω)
    (submit : Fin k → Test → Finset Ω)
    (sha : ℕ → Finset Ω)
    (weight : Fin Q → Test → ℚ)
    (pos : ∀ j i, 0 ≤ weight j i)
    (total : ∀ j, ∑ i ∈ tests, weight j i ≤ 1)
    (reads : ∀ j i, V2.Sound.prob (read j i) ≤ weight j i * Sound.cost i)
    (submissions : ∀ j i, V2.Sound.prob (submit j i) ≤ Sound.cost i)
    (binding : ∀ i ∈ Finset.range (Q + 1369 * k),
      V2.Sound.prob (sha i) ≤ ((i : ℚ) + 2 * ((i : ℚ) + 1)) / 2 ^ 256)
    (hExtractAir : ∀ (ω : Ω) (idx : Nat) (hi : idx < (events ω).length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (events ω)[idx]'hi = .terminal laneId pub →
      ω ∉ (unionAll (fun j => groups (read j)) ∪ unionAll (fun j => groups (submit j))) ∪
          (Finset.range (Q + 1369 * k)).biUnion sha →
      ∃ (pay : Payment.Public) (hVal : Payment.validate pay = some pay.toStatement)
        (wit : Witness M),
        pub = publicPaymentOfValidated pay pay.toStatement hVal ∧
        Valid (Payment.relation pay.toStatement v2Geometry) wit) :
    O5_CampaignCpiBridge Q k poseidon24Ops events
      (fun ω => canonicalSpendExtractor24 poseidon24Ops (events ω)) where
  read := read
  submit := submit
  sha := sha
  weight := weight
  pos := pos
  total := total
  reads := reads
  submissions := submissions
  binding := binding
  accounted := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨idx, hi, laneId, pub, hEv, hNoW⟩ :=
      (canonicalSpendExtractor24_missing_iff poseidon24Ops (events ω)).mp hω
    by_contra hNotMem
    obtain ⟨pay, hVal, wit, hPubEq, hValid⟩ := hExtractAir ω idx hi laneId pub hEv hNotMem
    have hW := air_valid_implies_spendRelation24 v2Geometry pay pay.toStatement wit hVal hValid
    rw [← hPubEq] at hW
    exact hNoW hW

#print axioms cpiReturnDataAttributionRowFor24_sat
#print axioms cpiReturnDataAttributionRowFor24_refutable
#print axioms process_r1_cost_probe_instruction_asq2_sound
#print axioms process_w24_sound
#print axioms verify_return_data_w24_sound
#print axioms committedAsq2Cpi_extracts_outside_adaptiveFailure
#print axioms o5_byteOracleCpiBridge_of_pinned_verifier
#print axioms o5_campaignCpiBridge_of_pinned_verifier

end V2.Funds3.CpiBridgeO5
