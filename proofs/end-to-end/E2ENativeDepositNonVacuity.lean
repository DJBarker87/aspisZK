import E2ENativeFaithfulJoin

/-!
# E2ENativeDepositNonVacuity — Finding 4 Counterexample & Real-Shaped 6-Account Native SOL Deposit (`AS8D`) Non-Vacuity

Round 5 (Item 1) deliverable:

1. **Finding 4 (`round4_unconstrained_readback_unsatisfiable`)**:
   Proves that Round 4's unconstrained `UnsignedCopyTwoVaultReadback` (which quantified over
   arbitrary `infos : Array AccountInfo 3#usize` without tying `infos` to
   `vault.exact_native_deposit_transfer_account_infos_v1 native_accounts`) is **PROVABLY FALSE**
   together with adopted `PoolCpiOwnerWriteRow` on any real `AS8D` native deposit whenever Solana's
   `invoke_copy_two_v1` also succeeds on the permuted slice `[vault, source, system]` (which real
   Solana `program::invoke` accepts because it matches `AccountInfo`s by pubkey, not slice index,
   causing index `1` to read back `source`'s post-state with `copied_owner = system_program::id()
   ≠ program_id`). Round 4 missed this because its withdrawal witness (`ASQ8`) discharged
   `UnsignedCopyTwoVaultReadback` vacuously via the `ASQ8 ≠ AS8D` magic mismatch.

2. **Repaired `UnsignedCopyTwoVaultReadback` (in `E2ERuntimeFaithfulVaultEffect.lean`)**:
   Pins `rent` to `env.rent` and pins `infos` to `vault.exact_native_deposit_transfer_account_infos_v1
   native_accounts` (matching the exact forward execution of `settle_deposit_transfer_v1`).

3. **Real-Shaped 6-Account Native SOL Deposit (`Entry6 a`, `AS8D`, `is_native_sol_identity_v1 = true`,
   `inputs.amount = 2#u32` = `2_000_000` lamports, `rentMin = 890_880`)**:
   - `a 0 = master`, `a 1 = lane`, `a 2 = current_page` (`ExistingSamePage`), `a 3 = depositor/source`
     (`10_005_000` pre-tx → `10_000_000` at entry → `8_000_000` post-deposit), `a 4 = native_vault`
     (`890_880` → `2_890_880`), `a 5 = system_program`;
   - `faithfulPoolVaultBundle_nonvacuous_deposit6`: discharges EVERY field of
     `FaithfulPoolVaultBundle frozenSyscalls7` — including `AspisContracts.RuntimeFaithfulPool33`
     and the repaired `UnsignedCopyTwoVaultReadback` **NON-VACUOUSLY** (with `load_deposit_inputs_v1`
     actually returning `.ok (.Ok inputs)` and EVERY premise of `UnsignedCopyTwoVaultReadback`
     actually inhabited, with concrete `uDeposit` producing `vaultAfter` at `2_890_880` lamports
     and `sourceAfter` at `8_000_000` lamports!);
   - `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6`: whole-premise
     non-vacuity of the R3-free, R4-derived headline join at `ts H = [tx_deposit]`, `k = 1`, `Q = 0`,
     with exact `VaultProjectedNativeTxClass.nativeDeposit` (`dep = 2, wit = 0`, NOT `dep = 0`),
     relative to the explicitly listed adopted SDK rows and flagged `NOT-A-ROW` opaque premises;
   - `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6`: whole-premise
     non-vacuity of the 1-to-1 single-step replacement `native_debits_backed_unaided_exhausted_faithful`
     at `ts H = [tx_deposit]`, `k = 1`, `Q = 0`, with `deltas H = [(2, 0)]`.

Zero `sorry`, zero `native_decide`, zero new axioms, zero edits outside `proofs/end-to-end/`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.DepositNonVacuity

open Aeneas Aeneas.Std Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Write6 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.MarkerFold33
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustEmb
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin
open AspisE2E.Exhaustiveness
open AspisE2E.FaithfulVaultEffect
open AspisE2E.FaithfulJoin

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private abbrev bind_ok_inv := @AspisRefine.Pool.bind_ok_inv

private theorem bind_plain30_inv {R α β : Type}
    (m : Result α) (f : α → Trace R β)
    (s : List (Entry R)) (b : β) (sOut : List (Entry R))
    (h : StateT.bind (plain m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := bind_ok_inv _ _ _ hm
  have h1 := Result.ok_injective heq
  have ha : a' = a := congrArg Prod.fst h1
  have hs : s = s' := congrArg Prod.snd h1
  subst ha; subst hs
  exact ⟨a', hm', hf⟩

private theorem bind_trace30_inv {R α β : Type}
    (t : Trace R α) (f : α → Trace R β)
    (s : List (Entry R)) (b : β) (sOut : List (Entry R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a sMid, t s = .ok (a, sMid) ∧ f a sMid = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, sMid⟩, ht, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, sMid, ht, hf⟩

private theorem write_emit_inv {R : Type}
    (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (init out : List (Entry R))
    (h : AspisRefine.Pool.Combined30.write a start stop bytes init = .ok (.Ok (), out)) :
    out = init ++ [.WRITE a start stop bytes (.Ok ())] := by
  unfold AspisRefine.Pool.Combined30.write emit at h
  obtain ⟨ans, _, h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  dsimp only at h1 h2
  subst h1
  exact h2.symm

/-! ## 1. Real-Shaped 6-Account Native SOL Deposit Layout (`ExistingSamePage`) -/

/-- Exact 6-account slice for a same-page Native SOL deposit (`is_native = true`,
`ExistingSamePage`, `FOREST_NATIVE_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT = 6#usize`):
`0 = master`, `1 = lane`, `2 = current_page`, `3 = native_source/depositor`,
`4 = native_vault`, `5 = system_program`. -/
def Entry6 (a : Fin 6 → solana_account_info.AccountInfo) :
    Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 6#usize [a 0, a 1, a 2, a 3, a 4, a 5])

/-- Native custody 3-account subslice `accounts[3..6] = [source, vault, system]`. -/
def NatSlice6 (a : Fin 6 → solana_account_info.AccountInfo) :
    Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 3#usize [a 3, a 4, a 5])

/-- Cloned 3-account array passed to `invoke_copy_two_v1` in `settle_deposit_transfer_v1`. -/
def DepositInfos6 (a : Fin 6 → solana_account_info.AccountInfo) :
    Array solana_account_info.AccountInfo 3#usize :=
  Array.make 3#usize [a 3, a 4, a 5]

/-- Permuted 3-account array `[vault, source, system]` (accepted by real Solana `program::invoke`
because Solana matches `AccountInfo`s by pubkey, not slice position). -/
def PermutedDepositInfos6 (a : Fin 6 → solana_account_info.AccountInfo) :
    Array solana_account_info.AccountInfo 3#usize :=
  Array.make 3#usize [a 4, a 3, a 5]

/-- Six account keys padded by fourteen zero keys (matching `UNIQUE_ACCOUNTS_MAX = 20`). -/
def UniqueKeys6 (a : Fin 6 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey) :
    Array solana_pubkey.Pubkey 20#usize :=
  Array.make 20#usize
    ((List.ofFn fun i : Fin 6 => (a i).key) ++
      [zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero])
    (by simp)

/-- Exact `NativeDepositTransferPlanV1` planned on `Entry6 a` for `amount = 2#u32` (`2_000_000`
lamports), `source_before = 10_000_000`, `vault_before = 890_880`. -/
def NPlan6 (a : Fin 6 → solana_account_info.AccountInfo)
    (transferIx : solana_instruction.Instruction) : vault.NativeDepositTransferPlanV1 := {
  instruction := transferIx
  source := (a 3).key
  vault := (a 4).key
  amount := 2000000#u64
  source_before := 10000000#u64
  source_after := 8000000#u64
  vault_before := 890880#u64
  vault_after := 2890880#u64
}

/-! ## 2. Helper Lemmas: `AS8D` vs `ASQ8` Magic, `Entry6` Indexing, and Forward Evaluation -/

/-- `load_deposit_inputs_v1` returning `.ok (.Ok inputs)` implies `¬ Slice.len data < 4#usize`. -/
theorem load_deposit_inputs_len_ge4
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.DepositInputsV1)
    (hLoad : pair_forest.load_deposit_inputs_v1 program_id accounts data = .ok (.Ok inputs)) :
    ¬ Slice.len data < 4#usize := by
  obtain ⟨magic, hIdx, hVal⟩ := load_deposit_inputs_magic program_id accounts data inputs hLoad
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index at hIdx
  simp only at hIdx
  by_cases hlt : Slice.len data < 4#usize
  · have h4 : ¬ 4 ≤ data.val.length := by
      have hlen : (Slice.len data).val = data.val.length := by simp [Slice.len]
      have hlt' : (Slice.len data).val < (4#usize).val := hlt
      have h4v : (4#usize).val = 4 := by decide
      omega
    simp [h4] at hIdx
  · exact hlt

/-- `load_terminal_inputs_v1` returning `.ok (.Ok inputs)` requires the `ASQ8` 4-byte magic prefix. -/
theorem load_terminal_inputs_magic
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts data = .ok (.Ok inputs)) :
    HasPoolMagic data 65#u8 83#u8 81#u8 56#u8 := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨rSplit, hSplit, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cfSplit, hcfSplit, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases rSplit with
  | Err e =>
    have : cfSplit = .Break (.Err e) := Result.ok_injective hcfSplit.symm; subst cfSplit
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
  | Ok p =>
    rcases p with ⟨body, hints⟩
    have : cfSplit = .Continue (body, hints) := Result.ok_injective hcfSplit.symm; subst cfSplit
    obtain ⟨rDec, hDec, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    obtain ⟨cfDec, hcfDec, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases rDec with
    | Err e =>
      have : cfDec = .Break (.Err e) := Result.ok_injective hcfDec.symm; subst cfDec
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
    | Ok req =>
      -- Extract `body.val = data.val.take n` with `n = body.val.length` from `split_pair_forest_terminal_bump_hints_v1`
      unfold pair_forest.split_pair_forest_terminal_bump_hints_v1 at hSplit
      obtain ⟨o, ho, hSplit⟩ := bind_ok_inv _ _ _ hSplit
      cases o with
      | none =>
        obtain ⟨_, _, hSplit⟩ := bind_ok_inv _ _ _ hSplit; cases Result.ok_injective hSplit
      | some n =>
        obtain ⟨⟨b0, h0⟩, hSplitAt, hSplit⟩ := bind_ok_inv _ _ _ hSplit
        obtain ⟨_, _, hSplit⟩ := bind_ok_inv _ _ _ hSplit
        obtain ⟨_, _, hSplit⟩ := bind_ok_inv _ _ _ hSplit
        obtain ⟨_, _, hSplit⟩ := bind_ok_inv _ _ _ hSplit
        obtain ⟨_, _, hSplit⟩ := bind_ok_inv _ _ _ hSplit
        have hBodyEq : b0 = body := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective hSplit))
        subst b0
        have hBodyTake : body.val = data.val.take n.val ∧ n.val ≤ data.val.length := by
          unfold core.slice.Slice.split_at at hSplitAt
          by_cases hle : n.val ≤ data.val.length
          · simp [hle] at hSplitAt
            exact ⟨by rw [← hSplitAt.1, Slice.from_val], hle⟩
          · simp [hle] at hSplitAt
        -- Extract `body.val.length = 388` and `body[..4] = ASQ8` from `decode_terminal_request_box_v1`
        unfold pair_forest.decode_terminal_request_box_v1 at hDec
        obtain ⟨r0, hr0, hDec⟩ := bind_ok_inv _ _ _ hDec
        obtain ⟨r1, hr1, hDec⟩ := bind_ok_inv _ _ _ hDec
        obtain ⟨cf0, hcf0, hDec⟩ := bind_ok_inv _ _ _ hDec
        cases r0 with
        | Err e =>
          unfold core.result.Result.map_err at hr1
          obtain ⟨e', _, hr1⟩ := bind_ok_inv _ _ _ hr1
          have : r1 = .Err e' := Result.ok_injective hr1.symm; subst r1
          have : cf0 = .Break (.Err e') := Result.ok_injective hcf0.symm; subst cf0
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hDec
          obtain ⟨_, _, hDec⟩ := bind_ok_inv _ _ _ hDec; cases Result.ok_injective hDec
        | Ok req0 =>
          unfold aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 at hr0
          obtain ⟨reqBytes, hReqBytes, hr0⟩ := bind_ok_inv _ _ _ hr0
          by_cases hNeLen : Slice.len body != reqBytes
          · simp only [hNeLen, ↓reduceIte] at hr0; cases Result.ok_injective hr0
          · simp only [hNeLen, ↓reduceIte] at hr0
            obtain ⟨magic, hMag, hr0⟩ := bind_ok_inv _ _ _ hr0
            obtain ⟨sArr, hsArr, hr0⟩ := bind_ok_inv _ _ _ hr0
            obtain ⟨bNe, hbNe, hr0⟩ := bind_ok_inv _ _ _ hr0
            cases bNe with
            | true => simp only [↓reduceIte] at hr0; cases Result.ok_injective hr0
            | false =>
              unfold core.cmp.PartialEq.ne.trait_default Slice.Insts.CoreCmpPartialEqSlice at hbNe
              dsimp only at hbNe
              obtain ⟨bEq, hbEq, hNot⟩ := bind_ok_inv _ _ _ hbNe
              cases bEq with
              | false => cases Result.ok_injective hNot
              | true =>
                have hDecEq : decide (magic.val = sArr.val) = true :=
                  Result.ok_injective ((slice_u8_eq_decide magic sArr).symm.trans hbEq)
                have hsVal : sArr.val = [65#u8, 83#u8, 81#u8, 56#u8] := by
                  have hs' : sArr = Array.to_slice
                      aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC :=
                    Result.ok_injective hsArr.symm
                  rw [hs']
                  unfold aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC
                  rfl
                have hMagVal : magic.val = [65#u8, 83#u8, 81#u8, 56#u8] := by
                  rw [← hsVal]; exact of_decide_eq_true hDecEq
                -- Relate `body[..4]` to `data[..4]`
                unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
                  core.slice.index.SliceIndexRangeToUsizeSlice.index at hMag
                simp only at hMag
                have hBodyGe4 : 4 ≤ body.val.length := by
                  by_contra hlt
                  simp [Slice.subslice, hlt] at hMag
                have hNGe4 : 4 ≤ n.val := by
                  rw [hBodyTake.1, List.length_take] at hBodyGe4; omega
                have hDataGe4 : 4 ≤ data.val.length := le_trans hNGe4 hBodyTake.2
                have hMagEqTake : magic.val = data.val.take 4 := by
                  have hSub : magic.val = body.val.take 4 := by
                    simp [Slice.subslice, hBodyGe4] at hMag
                    rw [← hMag, Slice.from_val]
                  rw [hSub, hBodyTake.1, List.take_take, Nat.min_eq_left hNGe4]
                have hLen4 : (data.val.take 4).length ≤ Usize.max := by
                  have h1 : (data.val.take 4).length ≤ data.val.length := by simp [List.length_take]
                  exact le_trans h1 data.property
                refine ⟨Slice.from (data.val.take 4) hLen4, ?_, ?_⟩
                · unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
                    core.slice.index.SliceIndexRangeToUsizeSlice.index
                  simp [Slice.subslice, hDataGe4]
                · rw [Slice.from_val, ← hMagEqTake, hMagVal]

/-- `process_pair_forest_terminal_with_host_v1` can never return `.ok (.Ok (), (), ())` on any
`AS8D` wire (deposit instructions have no verifier CPI). -/
theorem terminal_impossible_on_as8d
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (hMagic : HasPoolMagic wire 65#u8 83#u8 56#u8 68#u8)
    (hTerm : pair_forest.process_pair_forest_terminal_with_host_v1 solana
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id accounts wire slot rent () () = .ok (.Ok (), (), ())) :
    False := by
  obtain ⟨inputs, _, _, _, _, _, _, _, hLoadT, _⟩ :=
    terminal_entrypoint_stages_with_layout solana
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id accounts wire slot rent () () () () hTerm
  have hEq := hasPoolMagic_eq hMagic (load_terminal_inputs_magic program_id accounts wire inputs hLoadT)
  exact by revert hEq; decide

/-- Forward evaluation of `processor.require_unique_accounts (Entry6 a)`. -/
theorem unique_six (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (Entry6 a) = .ok (.Ok ()) := by
  obtain ⟨zero, ctor, _⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  have scan : processor.keys_repeat (UniqueKeys6 a zero) 6#usize = .ok false := by
    unfold processor.keys_repeat
    refine keys_repeat_loop_false20 eqRow (UniqueKeys6 a zero) 6#usize (by simp) ?_ _
      0#usize 1#usize rfl (by simp) (by simp) (by simp)
    intro i j p q hij hj hp hq
    have hi6 : i.val < 6 := by simp at hj; omega
    have hj6 : j.val < 6 := by simpa using hj
    have get : ∀ (k : Usize) (hk : k.val < 6) (r : solana_pubkey.Pubkey),
        Array.index_usize (UniqueKeys6 a zero) k = .ok r → r = (a ⟨k.val, hk⟩).key := by
      intro k hk r hr
      unfold Array.index_usize UniqueKeys6 at hr
      simp only [Array.make_val, Array.getElem?_Usize_eq] at hr
      have e : ((List.ofFn fun i : Fin 6 => (a i).key) ++
            [zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero])[k.val]? =
          some (a ⟨k.val, hk⟩).key := by
        rw [List.getElem?_append_left (by simpa using hk), List.getElem?_ofFn]
        simp [hk]
      rw [e] at hr
      exact (Result.ok_injective hr).symm
    rw [get i hi6 p hp, get j hj6 q hq]
    intro same
    have := unique same
    simp [Fin.ext_iff] at this
    omega
  have count : Slice.len (Entry6 a) = 6#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry6, Slice.len]
  unfold processor.require_unique_accounts
  rw [count]
  have eqA : UniqueKeys6 a zero = Array.make 20#usize
      [(a 0).key, (a 1).key, (a 2).key, (a 3).key, (a 4).key, (a 5).key,
       zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero] := by
    unfold UniqueKeys6; congr 1
  rw [eqA] at scan
  unfold processor.keys_repeat at scan
  simp [processor.keys_repeat, processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero, Entry6, Slice.len, Slice.index_usize, ctor, scan]

/-- Forward evaluation of `Slice.index` extracting `accounts[3..6] = NatSlice6 a`. -/
theorem entry6_nat_slice (a : Fin 6 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry6 a) { start := 3#usize, «end» := Std.Usize.wrapping_add 3#usize 3#usize } =
      .ok (NatSlice6 a) := by
  have hAdd : Std.Usize.wrapping_add 3#usize 3#usize = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  rw [hAdd]
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index Entry6 NatSlice6
  simp [List.slice]
  unfold Slice.from Array.to_slice
  simp
  rfl

/-- Forward evaluation of `vault.exact_three_native_deposit_accounts (NatSlice6 a)`. -/
theorem exact_three_native6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) :
    ∃ back, vault.exact_three_native_deposit_accounts (NatSlice6 a) =
      .ok (.Ok (DepositInfos6 a), back) := by
  have hNe34 : (a 3).key ≠ (a 4).key := fun h => by have := unique h; omega
  have hNe35 : (a 3).key ≠ (a 5).key := fun h => by have := unique h; omega
  have hNe45 : (a 4).key ≠ (a 5).key := fun h => by have := unique h; omega
  refine ⟨fun _ => (), ?_⟩
  unfold vault.exact_three_native_deposit_accounts
  have hLen : Slice.len (NatSlice6 a) = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [NatSlice6, Slice.len]
  rw [hLen]
  simp [NatSlice6, DepositInfos6, Slice.index_usize,
    pkEqDiff_of_poolPubkeyEq eqRow _ _ hNe34,
    pkEqDiff_of_poolPubkeyEq eqRow _ _ hNe35,
    pkEqDiff_of_poolPubkeyEq eqRow _ _ hNe45]

/-- Forward evaluation of `vault.exact_native_deposit_transfer_account_infos_v1 (NatSlice6 a)`
using adopted `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone`. -/
theorem exact_native_deposit_infos6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (hClone3 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c, b))
    (hClone4 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (c, b))
    (hClone5 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (c, b)) :
    ∃ back, vault.exact_native_deposit_transfer_account_infos_v1 (NatSlice6 a) =
      .ok (.Ok (DepositInfos6 a), back) := by
  obtain ⟨c3, b3, hc3⟩ := hClone3
  obtain ⟨c4, b4, hc4⟩ := hClone4
  obtain ⟨c5, b5, hc5⟩ := hClone5
  have hEq3 : c3 = a 3 := clone (a 3) c3 b3 hc3
  have hEq4 : c4 = a 4 := clone (a 4) c4 b4 hc4
  have hEq5 : c5 = a 5 := clone (a 5) c5 b5 hc5
  subst c3; subst c4; subst c5
  obtain ⟨back3, h3⟩ := exact_three_native6 eqRow a unique
  refine ⟨fun _ => (), ?_⟩
  unfold vault.exact_native_deposit_transfer_account_infos_v1
  rw [h3]
  simp [NatSlice6, DepositInfos6, Slice.index_usize, hc3, hc4, hc5]

/-- Forward evaluation of `pair_forest.select_deposit_page_mode_v1` in `ExistingSamePage` mode
(`next_leaf_index = 1#u64`, `root_sequence = 2#u64`, `is_native = true`). -/
theorem select_deposit_page_mode_same_page6
    (program_id : solana_pubkey.Pubkey)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1)
    (hLeafIdx : inputs.lane.tree.next_leaf_index = 1#u64)
    (hRootSeq : inputs.append.root_sequence = 2#u64)
    (hPage : pair_forest.validate_lane_current_page program_id (a 1) (a 2) inputs.lane true none =
      .ok (.Ok header)) :
    pair_forest.select_deposit_page_mode_v1 program_id (Entry6 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence true =
      .ok (.Ok (.ExistingSamePage header, 3#usize, 6#usize)) := by
  unfold pair_forest.select_deposit_page_mode_v1
  rw [hLeafIdx, hRootSeq, locations_one_two19.1, locations_one_two19.2]
  have h1Ne0 : (1#u64 = 0#u64) = False := by decide
  simp only [bind_ok, h1Ne0, ↓reduceIte]
  rw [hPage]
  simp [core.result.Result.Insts.CoreOpsTry.branch, pair_forest.deposit_expected_accounts_v1,
    pair_forest.FOREST_NATIVE_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT]

/-- Forward evaluation of `pair_forest.plan_deposit_transfer_v1` on `Entry6 a` for `amount = 2#u32`
(`2_000_000` lamports), producing `.Native (NPlan6 a transferIx)`. -/
theorem plan_deposit_transfer_native6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (program_id sysId : solana_pubkey.Pubkey)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (inputs : pair_forest.DepositInputsV1)
    (rent : solana_rent.Rent)
    (vaultBump : U8)
    (transferIx : solana_instruction.Instruction)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAmt : inputs.amount = 2#u32)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hSysKey : (a 5).key = sysId)
    (hSysExec : (a 5).executable = true)
    (hSysSig : (a 5).is_signer = false)
    (hSysWr : (a 5).is_writable = false)
    (hSrcOwn : (a 3).owner = sysId)
    (hSrcSig : (a 3).is_signer = true)
    (hSrcWr : (a 3).is_writable = true)
    (hSrcExec : (a 3).executable = false)
    (hVaultPda : vault.pool_v1_native_vault_address program_id (a 0).key = .ok ((a 4).key, vaultBump))
    (hVOwn : (a 4).owner = program_id)
    (hVExec : (a 4).executable = false)
    (hVSig : (a 4).is_signer = false)
    (hVWr : (a 4).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 4) = .ok true)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hSLam : solana_account_info.AccountInfo.impl.lamports (a 3) = .ok 10000000#u64)
    (hVLam : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok 890880#u64)
    (hTransferIx : solana_system_interface.instruction.transfer (a 3).key (a 4).key 2000000#u64 = .ok transferIx) :
    pair_forest.plan_deposit_transfer_v1 program_id (Entry6 a) inputs 3#usize 6#usize true rent =
      .ok (.Ok (.Native (NPlan6 a transferIx))) := by
  have hCount : pair_forest.require_exact_account_count (Entry6 a) 6#usize = .ok (.Ok ()) := by
    unfold pair_forest.require_exact_account_count
    have hLen : Slice.len (Entry6 a) = 6#usize := by
      apply UScalar.eq_of_val_eq; simp [Entry6, Slice.len]
    rw [hLen]; simp
  have hUniq := unique_six a unique eqRow bytesRow
  have hSlice := entry6_nat_slice a
  obtain ⟨_, hThree⟩ := exact_three_native6 eqRow a unique
  have hBase : vault.value_to_base_units_v1 2#u32 vault.NATIVE_SOL_DECIMALS = .ok (.Ok 2000000#u64) :=
    value_to_base_units_native_two
  have hSub : U64.checked_sub 10000000#u64 2000000#u64 = some 8000000#u64 := by decide
  have hAdd : U64.checked_add 890880#u64 2000000#u64 = some 2890880#u64 := by decide
  have hNotLt : (890880#u64 < 890880#u64) = False := by decide
  have hPlanNat : vault.plan_native_deposit_transfer_from_identity_v1 program_id (a 0).key
      inputs.master.identity (NatSlice6 a) inputs.amount rent = .ok (.Ok (NPlan6 a transferIx)) := by
    unfold vault.plan_native_deposit_transfer_from_identity_v1
    have hI0 : Array.index_usize (DepositInfos6 a) 0#usize = .ok (a 3) := by
      simp [DepositInfos6, Array.index_usize]
    have hI1 : Array.index_usize (DepositInfos6 a) 1#usize = .ok (a 4) := by
      simp [DepositInfos6, Array.index_usize]
    have hI2 : Array.index_usize (DepositInfos6 a) 2#usize = .ok (a 5) := by
      simp [DepositInfos6, Array.index_usize]
    simp [hThree, hAmt, hI0, hI1, hI2, hNat, hSysId, hSysKey, hSysExec, hSysSig, hSysWr,
      hSrcOwn, hSrcSig, hSrcWr, hSrcExec, hVaultPda, hVOwn, hVExec, hVSig, hVWr, hVEmpty,
      hVLam, hRent, hBase, hSLam, hSub, hAdd, hTransferIx, hNotLt,
      pkNeSelf_of_poolPubkeyEq eqRow, NPlan6,
      core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq]
  unfold pair_forest.plan_deposit_transfer_v1
  rw [hCount, hUniq]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ↓reduceIte, lift]
  rw [hSlice]
  have hM0 : Slice.index_usize (Entry6 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
    simp [Entry6, Slice.index_usize, pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]
  simp only [bind_ok, hM0, hPlanNat, core.result.Result.Insts.CoreOpsTry.branch]

/-- Forward evaluation of `pair_forest.settle_deposit_transfer_v1` on `Entry6 a`. -/
theorem settle_deposit_transfer_native6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program_id sysId : solana_pubkey.Pubkey)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (transferIx : solana_instruction.Instruction)
    (sourceAfter vaultAfter : account_write.AccountCopyV1)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hSysKey : (a 5).key = sysId)
    (hClone3 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c, b))
    (hClone4 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (c, b))
    (hClone5 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (c, b))
    (hInvoke : account_write.invoke_copy_two_v1 transferIx
      (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (sourceAfter, vaultAfter)))
    (hSrcAfterLam : sourceAfter.copied_lamports = 8000000#u64)
    (hVAfterLam : vaultAfter.copied_lamports = 2890880#u64)
    (hVAfterOwn : vaultAfter.copied_owner = program_id)
    (hVAfterDataEmpty : vaultAfter.copied_data.deref.val = []) :
    pair_forest.settle_deposit_transfer_v1 solana program_id () (Entry6 a) 3#usize
      (.Native (NPlan6 a transferIx)) = .ok (.Ok (), ()) := by
  have hSlice := entry6_nat_slice a
  obtain ⟨_, hExInfos⟩ := exact_native_deposit_infos6 eqRow clone a unique hClone3 hClone4 hClone5
  obtain ⟨_, hThree⟩ := exact_three_native6 eqRow a unique
  have hVecEmpty : alloc.vec.Vec.is_empty vaultAfter.copied_data = .ok true := by
    have hLen0 : vaultAfter.copied_data.val.length = 0 := by
      have hEq : vaultAfter.copied_data.deref.val = vaultAfter.copied_data.val := by
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [← hEq, hVAfterDataEmpty]; rfl
    unfold alloc.vec.Vec.is_empty alloc.vec.Vec.length
    simp [hLen0]
  have hValDelta : vault.validate_exact_native_deposit_delta_v1 program_id (NatSlice6 a)
      (NPlan6 a transferIx) sourceAfter vaultAfter = .ok (.Ok ()) := by
    unfold vault.validate_exact_native_deposit_delta_v1
    have hI0 : Array.index_usize (DepositInfos6 a) 0#usize = .ok (a 3) := by
      simp [DepositInfos6, Array.index_usize]
    have hI1 : Array.index_usize (DepositInfos6 a) 1#usize = .ok (a 4) := by
      simp [DepositInfos6, Array.index_usize]
    have hI2 : Array.index_usize (DepositInfos6 a) 2#usize = .ok (a 5) := by
      simp [DepositInfos6, Array.index_usize]
    simp [hThree, hI0, hI1, hI2, NPlan6, hSysId, hSysKey, hSrcAfterLam, hVAfterLam, hVAfterOwn,
      pkNeSelf_of_poolPubkeyEq eqRow, hVecEmpty, bind_tc_eq]
  unfold pair_forest.settle_deposit_transfer_v1
  simp only [lift, bind_ok]
  rw [hSlice]
  have hInvN : account_write.invoke_copy_two_v1 (NPlan6 a transferIx).instruction
      (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (sourceAfter, vaultAfter)) :=
    hInvoke
  simp [hExInfos,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1,
    hInvN, core.result.Result.Insts.CoreOpsTry.branch, hValDelta, lift, bind_tc_eq]

/-- Forward evaluation of `pair_forest.process_pair_forest_deposit_with_runtime_v1` on `Entry6 a`. -/
theorem process_deposit_native6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program_id sysId : solana_pubkey.Pubkey)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (rent : solana_rent.Rent)
    (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1)
    (vaultBump : U8)
    (transferIx : solana_instruction.Instruction)
    (sourceAfter vaultAfter : account_write.AccountCopyV1)
    (hLoad : pair_forest.load_deposit_inputs_v1 program_id (Entry6 a) wire = .ok (.Ok inputs))
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAmt : inputs.amount = 2#u32)
    (hLeafIdx : inputs.lane.tree.next_leaf_index = 1#u64)
    (hRootSeq : inputs.append.root_sequence = 2#u64)
    (hPage : pair_forest.validate_lane_current_page program_id (a 1) (a 2) inputs.lane true none =
      .ok (.Ok header))
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hSysKey : (a 5).key = sysId)
    (hSysExec : (a 5).executable = true)
    (hSysSig : (a 5).is_signer = false)
    (hSysWr : (a 5).is_writable = false)
    (hSrcOwn : (a 3).owner = sysId)
    (hSrcSig : (a 3).is_signer = true)
    (hSrcWr : (a 3).is_writable = true)
    (hSrcExec : (a 3).executable = false)
    (hVaultPda : vault.pool_v1_native_vault_address program_id (a 0).key = .ok ((a 4).key, vaultBump))
    (hVOwn : (a 4).owner = program_id)
    (hVExec : (a 4).executable = false)
    (hVSig : (a 4).is_signer = false)
    (hVWr : (a 4).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 4) = .ok true)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hSLam : solana_account_info.AccountInfo.impl.lamports (a 3) = .ok 10000000#u64)
    (hVLam : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok 890880#u64)
    (hTransferIx : solana_system_interface.instruction.transfer (a 3).key (a 4).key 2000000#u64 = .ok transferIx)
    (hClone3 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c, b))
    (hClone4 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (c, b))
    (hClone5 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (c, b))
    (hInvoke : account_write.invoke_copy_two_v1 transferIx
      (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (sourceAfter, vaultAfter)))
    (hSrcAfterLam : sourceAfter.copied_lamports = 8000000#u64)
    (hVAfterLam : vaultAfter.copied_lamports = 2890880#u64)
    (hVAfterOwn : vaultAfter.copied_owner = program_id)
    (hVAfterDataEmpty : vaultAfter.copied_data.deref.val = [])
    (hWriteDep : pair_forest.write_deposit_accounts_v1 (Entry6 a)
      pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none (.ExistingSamePage header) inputs =
      .ok (.Ok ())) :
    pair_forest.process_pair_forest_deposit_with_runtime_v1 solana program_id (Entry6 a) wire rent () =
      .ok (.Ok (), ()) := by
  have hMode := select_deposit_page_mode_same_page6 program_id a inputs header hLeafIdx hRootSeq hPage
  have hPlan := plan_deposit_transfer_native6 eqRow bytesRow program_id sysId a unique inputs rent
    vaultBump transferIx hNat hAmt hSysId hSysKey hSysExec hSysSig hSysWr
    hSrcOwn hSrcSig hSrcWr hSrcExec hVaultPda hVOwn hVExec hVSig hVWr hVEmpty hRent hSLam hVLam hTransferIx
  have hSettle := settle_deposit_transfer_native6 eqRow clone program_id sysId a unique transferIx
    sourceAfter vaultAfter hSysId hSysKey hClone3 hClone4 hClone5 hInvoke
    hSrcAfterLam hVAfterLam hVAfterOwn hVAfterDataEmpty
  have hL1 : Slice.index_usize (Entry6 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [Entry6, Slice.index_usize, pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have hC2 : Slice.index_usize (Entry6 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [Entry6, Slice.index_usize, pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
  simp [hLoad, hL1, hC2, hNat, hMode, hPlan,
    pair_forest.prepare_deposit_writable_page_v1,
    pair_forest.adjust_deposit_transfer_plan_v1, hSettle, hWriteDep, bind_tc_eq]

/-- Top-level `processor.process_instruction` forward evaluation on `Entry6 a` (`AS8D`). -/
theorem process_instruction_native_deposit6
    (program_id : solana_pubkey.Pubkey)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (wire : Slice U8) (stackH : Usize) (rent : solana_rent.Rent)
    (hSetRetClear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ())
    (hStackH : processor.runtime_stack_height_v1 = .ok stackH)
    (hTxLevel : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH)
    (hWireLen : ¬ Slice.len wire < 4#usize)
    (hMagic : HasPoolMagic wire 65#u8 83#u8 56#u8 68#u8)
    (hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (hDep : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana program_id (Entry6 a) wire rent () =
      .ok (.Ok (), ())) :
    processor.process_instruction program_id (Entry6 a) wire = .ok (.Ok ()) := by
  have hReqTx : processor.require_transaction_level_invocation_v1 stackH = .ok (.Ok ()) := by
    unfold processor.require_transaction_level_invocation_v1; simp [hTxLevel]
  obtain ⟨magic, hIdx, hMagicVal⟩ := hMagic
  have hArr : ∀ m0 m1 m2 m3 : U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8))
        (Array.make 4#usize [m0, m1, m2, m3]) () =
        .ok (Array.to_slice (Array.make 4#usize [m0, m1, m2, m3])) := by
    intro m0 m1 m2 m3
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  have hNe0 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8])) = .ok false := by
    rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
  have hNe1 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8])) = .ok false := by
    rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
  have hEq2 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8])) = .ok true := by
    rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
  have hDisp : processor.dispatch_pool_instruction_v1 program_id (Entry6 a) wire =
      .ok (.Ok (.Ok ())) := by
    unfold processor.dispatch_pool_instruction_v1
    simp only [hIdx, hArr, hNe0, hNe1, hEq2, hRentGet, hDep,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ↓reduceIte]
    rfl
  unfold processor.process_instruction
  simp only [lift, bind_ok, hSetRetClear, hStackH, hReqTx,
    core.result.Result.Insts.CoreOpsTry.branch, hWireLen, ↓reduceIte, hDisp]

/-! ## 3. FINDING 4: Round 4's Unconstrained `UnsignedCopyTwoVaultReadback` Is Unsatisfiable with `PoolCpiOwnerWriteRow` on Real Solana! -/

/-- Verbatim copy of Round 4's unconstrained `UnsignedCopyTwoVaultReadback` (which quantified over
arbitrary `infos : Array AccountInfo 3#usize` without tying `infos` to
`vault.exact_native_deposit_transfer_account_infos_v1 native_accounts`). -/
def UnsignedCopyTwoVaultReadback_Round4
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (root : Execution21) : Prop :=
  ∀ (rent : solana_rent.Rent)
    (inputs : pair_forest.DepositInputsV1)
    (laneAcc curPage : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1)
    (token_start expected_accounts : Usize)
    (plan plan1 : pair_forest.DepositTransferPlanV1)
    (nplan1 : vault.NativeDepositTransferPlanV1)
    (writable_page_index : Usize)
    (created_page_data_len : Option Usize)
    (updated_native_source_lamports : Option U64)
    (pre : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (infos : Array solana_account_info.AccountInfo 3#usize)
    (source_after vault_after : account_write.AccountCopyV1),
    pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
    Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok laneAcc →
    Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok curPage →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true →
    pair_forest.select_deposit_page_mode_v1 program_id accounts laneAcc curPage
      inputs.lane inputs.append.root_sequence true = .ok (.Ok (mode, token_start, expected_accounts)) →
    pair_forest.plan_deposit_transfer_v1 program_id accounts inputs
      token_start expected_accounts true rent = .ok (.Ok plan) →
    pair_forest.prepare_deposit_writable_page_v1 (logged solana) program_id accounts laneAcc curPage
      mode true token_start rent ((), []) =
      .ok (.Ok (writable_page_index, created_page_data_len, updated_native_source_lamports), ((), pre)) →
    pair_forest.adjust_deposit_transfer_plan_v1 plan updated_native_source_lamports = .ok (.Ok plan1) →
    plan1 = .Native nplan1 →
    nplan1.vault = vaultKey →
    account_write.invoke_copy_two_v1 nplan1.instruction (Array.to_slice infos) 0#usize 1#usize =
      .ok (.Ok (source_after, vault_after)) →
    u nplan1.instruction (Array.to_slice infos)
      (fold u s v w root.pre (pre.map Entry.pool)) vaultKey = vault_after

/-- **FINDING 4 COUNTEREXAMPLE THEOREM**:
On a real 6-account Native SOL deposit (`Entry6 a`, `AS8D`), if Solana's `invoke_copy_two_v1` also
succeeds on the permuted account slice `PermutedDepositInfos6 a = [vault, source, system]`
(which real Solana `program::invoke` accepts because it matches accounts by pubkey, not slice
order, causing index `1` to read back `source`'s post-state with `copied_owner = sysId ≠ program_id`),
then NO `(u, s, v, w)` can simultaneously satisfy Round 4's unconstrained
`UnsignedCopyTwoVaultReadback_Round4` and adopted `PoolCpiOwnerWriteRow`! -/
theorem round4_unconstrained_readback_unsatisfiable
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (builders : SystemBuilders12)
    (program_id sysId : solana_pubkey.Pubkey)
    (hPoolNeSys : program_id ≠ sysId)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (rent : solana_rent.Rent)
    (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1)
    (vaultBump : U8)
    (transferIx : solana_instruction.Instruction)
    (postVault postSource : account_write.AccountCopyV1)
    (hLoad : pair_forest.load_deposit_inputs_v1 program_id (Entry6 a) wire = .ok (.Ok inputs))
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAmt : inputs.amount = 2#u32)
    (hLeafIdx : inputs.lane.tree.next_leaf_index = 1#u64)
    (hRootSeq : inputs.append.root_sequence = 2#u64)
    (hPage : pair_forest.validate_lane_current_page program_id (a 1) (a 2) inputs.lane true none =
      .ok (.Ok header))
    (hSysKey : (a 5).key = sysId)
    (hSysExec : (a 5).executable = true)
    (hSysSig : (a 5).is_signer = false)
    (hSysWr : (a 5).is_writable = false)
    (hSrcOwn : (a 3).owner = sysId)
    (hSrcSig : (a 3).is_signer = true)
    (hSrcWr : (a 3).is_writable = true)
    (hSrcExec : (a 3).executable = false)
    (hVaultPda : vault.pool_v1_native_vault_address program_id (a 0).key = .ok ((a 4).key, vaultBump))
    (hVOwn : (a 4).owner = program_id)
    (hVExec : (a 4).executable = false)
    (hVSig : (a 4).is_signer = false)
    (hVWr : (a 4).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 4) = .ok true)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hSLam : solana_account_info.AccountInfo.impl.lamports (a 3) = .ok 10000000#u64)
    (hVLam : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok 890880#u64)
    (hTransferIx : solana_system_interface.instruction.transfer (a 3).key (a 4).key 2000000#u64 = .ok transferIx)
    -- Real Solana behavior on permuted `account_infos = [vault, source, system]`:
    -- `invoke` succeeds and index `1` copies `source`, whose owner is `sysId ≠ program_id`.
    (hInvokePermuted : account_write.invoke_copy_two_v1 transferIx
      (Array.to_slice (PermutedDepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (postVault, postSource)))
    (hPostSourceOwn : postSource.copied_owner = sysId)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (root : Execution21)
    (hPreOwn : (root.pre (a 4).key).copied_owner = program_id)
    (hOwnerRow : PoolCpiOwnerWriteRow program_id u s v) :
    ¬ UnsignedCopyTwoVaultReadback_Round4 u s v w program_id (a 4).key (Entry6 a) wire root := by
  intro hRB
  have hMode := select_deposit_page_mode_same_page6 program_id a inputs header hLeafIdx hRootSeq hPage
  have hPlan := plan_deposit_transfer_native6 eqRow bytesRow program_id sysId a unique inputs rent
    vaultBump transferIx hNat hAmt hSysId hSysKey hSysExec hSysSig hSysWr
    hSrcOwn hSrcSig hSrcWr hSrcExec hVaultPda hVOwn hVExec hVSig hVWr hVEmpty hRent hSLam hVLam hTransferIx
  have hL1 : Slice.index_usize (Entry6 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [Entry6, Slice.index_usize, pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have hC2 : Slice.index_usize (Entry6 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [Entry6, Slice.index_usize, pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  have hPrep : pair_forest.prepare_deposit_writable_page_v1 (logged solana) program_id (Entry6 a)
      (a 1) (a 2) (.ExistingSamePage header) true 3#usize rent ((), []) =
      .ok (.Ok (pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX, none, none), ((), [])) := rfl
  have hAdj : pair_forest.adjust_deposit_transfer_plan_v1 (.Native (NPlan6 a transferIx)) none =
      .ok (.Ok (.Native (NPlan6 a transferIx))) := rfl
  -- Round 4's unconstrained readback fires on `PermutedDepositInfos6 a` and forces `u ... = postSource`!
  have hEqPost : u transferIx (Array.to_slice (PermutedDepositInfos6 a)) root.pre (a 4).key = postSource := by
    have h := hRB rent inputs (a 1) (a 2) (.ExistingSamePage header) 3#usize 6#usize
      (.Native (NPlan6 a transferIx)) (.Native (NPlan6 a transferIx)) (NPlan6 a transferIx)
      pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none none []
      (PermutedDepositInfos6 a) postVault postSource
      hLoad hL1 hC2 hNat hMode hPlan hPrep hAdj rfl rfl hInvokePermuted
    simpa [NPlan6, fold] using h
  -- Meanwhile `builders.2.1` (`poolTransfer`) gives `transferIx.program_id = sysId ≠ program_id`, so
  -- `PoolCpiOwnerWriteRow` forces `(u transferIx ... root.pre (a 4).key).copied_owner = program_id`!
  obtain ⟨sys', hSys', hProgEq⟩ := builders.2.1 (a 3).key (a 4).key 2000000#u64 transferIx hTransferIx
  have hSysEq : sys' = sysId := Result.ok_injective (hSys'.symm.trans hSysId)
  have hIxNePool : transferIx.program_id ≠ program_id := by
    rw [hProgEq, hSysEq]; exact Ne.symm hPoolNeSys
  have hOwnPool : (u transferIx (Array.to_slice (PermutedDepositInfos6 a)) root.pre (a 4).key).copied_owner =
      program_id :=
    ((hOwnerRow transferIx root.pre (a 4).key hPreOwn hIxNePool).1 _).2.1.trans hPreOwn
  rw [hEqPost, hPostSourceOwn] at hOwnPool
  exact hPoolNeSys hOwnPool.symm

/-! ## 4. Non-Vacuous Real Native Deposit (`AS8D`) Witness for `FaithfulPoolVaultBundle` -/

/-- Exact index classification of `Entry6 a`. -/
private theorem entry6_index_mem (a : Fin 6 → solana_account_info.AccountInfo)
    (i : Usize) (acc : solana_account_info.AccountInfo)
    (hi : Slice.index_usize (Entry6 a) i = .ok acc) :
    ∃ j : Fin 6, acc = a j := by
  have hlt : i.val < 6 := by
    unfold Entry6 Slice.index_usize at hi
    by_cases h : i.val < 6
    · exact h
    · simp [Array.to_slice, Array.make, h] at hi
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases hv with h | h | h | h | h | h
  · have hEq : i = 0#usize := UScalar.eq_of_val_eq h; subst hEq
    exact ⟨0, Result.ok_injective (hi.symm.trans (by simp [Entry6, Slice.index_usize]))⟩
  · have hEq : i = 1#usize := UScalar.eq_of_val_eq h; subst hEq
    exact ⟨1, Result.ok_injective (hi.symm.trans (by simp [Entry6, Slice.index_usize]))⟩
  · have hEq : i = 2#usize := UScalar.eq_of_val_eq h; subst hEq
    exact ⟨2, Result.ok_injective (hi.symm.trans (by simp [Entry6, Slice.index_usize]))⟩
  · have hEq : i = 3#usize := UScalar.eq_of_val_eq h; subst hEq
    exact ⟨3, Result.ok_injective (hi.symm.trans (by simp [Entry6, Slice.index_usize]))⟩
  · have hEq : i = 4#usize := UScalar.eq_of_val_eq h; subst hEq
    exact ⟨4, Result.ok_injective (hi.symm.trans (by simp [Entry6, Slice.index_usize]))⟩
  · have hEq : i = 5#usize := UScalar.eq_of_val_eq h; subst hEq
    exact ⟨5, Result.ok_injective (hi.symm.trans (by simp [Entry6, Slice.index_usize]))⟩

/-- **NON-VACUOUS `FaithfulPoolVaultBundle` WITNESS ON A REAL NATIVE DEPOSIT (`AS8D`)**:
Exhibits a concrete Pool execution `eDeposit` and complete `FaithfulPoolVaultBundle frozenSyscalls7`
for a real 6-account `AS8D` native SOL deposit (`inputs.amount = 2#u32` = `2_000_000` lamports,
`vault: 890_880 → 2_890_880`, `source: 10_000_000 → 8_000_000`), in which:
- `pair_forest.load_deposit_inputs_v1 program_id (Entry6 a) wire = .ok (.Ok inputs)` ACTUALLY HOLDS;
- `vault.is_native_sol_identity_v1 inputs.master.identity = .ok true` ACTUALLY HOLDS;
- EVERY premise of the repaired `UnsignedCopyTwoVaultReadback` ACTUALLY HOLDS (no vacuous magic
  contradiction!), discharged genuinely by `uDeposit` producing `vaultAfter` (`2_890_880` lamports);
- `VaultProjectedNativeTxClass.nativeDeposit` holds with exact `dep = 2, wit = 0`. -/
theorem faithfulPoolVaultBundle_nonvacuous_deposit6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (program_id sysId tokId : solana_pubkey.Pubkey)
    (hPoolNeSys : program_id ≠ sysId) (hPoolNeTok : program_id ≠ tokId)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokId)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (stackH : Usize) (rent : solana_rent.Rent)
    (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1)
    (vaultBump : U8)
    (transferIx : solana_instruction.Instruction)
    (emptyVec : alloc.vec.Vec U8)
    (lam0 : Fin 6 → U64)
    (hLamAll : ∀ i : Fin 6, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lam0 i))
    (hLam3 : lam0 3 = 10000000#u64)
    (hLam4 : lam0 4 = 890880#u64)
    (cellBytes : PoolCellBytes)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports)
    (hCellBytes4 : (cellBytes (a 4).data).val = [])
    (hDataVec : ∀ i : Fin 6, ∃ v : alloc.vec.Vec U8, v.deref = cellBytes (a i).data)
    (hSetRetClear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ())
    (hStackH : processor.runtime_stack_height_v1 = .ok stackH)
    (hTxLevel : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH)
    (hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (hLoad : pair_forest.load_deposit_inputs_v1 program_id (Entry6 a) wire = .ok (.Ok inputs))
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAmt : inputs.amount = 2#u32)
    (hLeafIdx : inputs.lane.tree.next_leaf_index = 1#u64)
    (hRootSeq : inputs.append.root_sequence = 2#u64)
    (hPage : pair_forest.validate_lane_current_page program_id (a 1) (a 2) inputs.lane true none =
      .ok (.Ok header))
    (hSysKey : (a 5).key = sysId)
    (hSysExec : (a 5).executable = true)
    (hSysSig : (a 5).is_signer = false)
    (hSysWr : (a 5).is_writable = false)
    (hSrcOwn : (a 3).owner = sysId)
    (hSrcSig : (a 3).is_signer = true)
    (hSrcWr : (a 3).is_writable = true)
    (hSrcExec : (a 3).executable = false)
    (hVaultPda : vault.pool_v1_native_vault_address program_id (a 0).key = .ok ((a 4).key, vaultBump))
    (hVOwn : (a 4).owner = program_id)
    (hVExec : (a 4).executable = false)
    (hVSig : (a 4).is_signer = false)
    (hVWr : (a 4).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 4) = .ok true)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hTransferIx : solana_system_interface.instruction.transfer (a 3).key (a 4).key 2000000#u64 = .ok transferIx)
    (hTransferWritableFrom : instructionWritable transferIx (a 3).key)
    (hTransferWritableTo : instructionWritable transferIx (a 4).key)
    (hClone3 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c, b))
    (hClone4 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (c, b))
    (hClone5 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (c, b))
    (sourceAfter vaultAfter : account_write.AccountCopyV1)
    (hInvoke : account_write.invoke_copy_two_v1 transferIx
      (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (sourceAfter, vaultAfter)))
    (hSrcAfterLam : sourceAfter.copied_lamports = 8000000#u64)
    (hVAfterLam : vaultAfter.copied_lamports = 2890880#u64)
    (hVAfterOwn : vaultAfter.copied_owner = program_id)
    (hVAfterDataEq : vaultAfter.copied_data = Classical.choose (hDataVec 4))
    (hWriteDep : pair_forest.write_deposit_accounts_v1 (Entry6 a)
      pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none (.ExistingSamePage header) inputs =
      .ok (.Ok ())) :
    ∃ (eDeposit : Execution21)
      (b : FaithfulPoolVaultBundle frozenSyscalls7 program_id (a 4).key 890880 (Entry6 a) wire eDeposit),
      eDeposit.RootSuccess ∧
      ¬ executionNoCallTo program_id eDeposit ∧
      processor.process_instruction program_id (Entry6 a) wire = .ok (.Ok ()) ∧
      pair_forest.load_deposit_inputs_v1 program_id (Entry6 a) wire = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧
      NativeVaultShape program_id (eDeposit.pre (a 4).key) ∧
      NativeVaultShape program_id (eDeposit.post (a 4).key) ∧
      (eDeposit.pre (a 4).key).copied_lamports.val = 890880 ∧
      (eDeposit.post (a 4).key).copied_lamports.val = 2890880 ∧
      (eDeposit.pre (a 3).key).copied_lamports.val = 10000000 ∧
      (eDeposit.post (a 3).key).copied_lamports.val = 8000000 ∧
      -- Explicit proof that `b.hDepositReadback` is genuinely inhabited (non-vacuous!):
      b.u transferIx (Array.to_slice (DepositInfos6 a)) eDeposit.pre (a 4).key = vaultAfter ∧
      VaultProjectedNativeTxClass program_id (a 4).key 890880 (ixAsObservedTx eDeposit) 2 0 := by
  have hMagic := load_deposit_inputs_magic program_id (Entry6 a) wire inputs hLoad
  have hWireLen := load_deposit_inputs_len_ge4 program_id (Entry6 a) wire inputs hLoad
  have hSLam : solana_account_info.AccountInfo.impl.lamports (a 3) = .ok 10000000#u64 := by
    rw [hLamAll 3, hLam3]
  have hVLam : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok 890880#u64 := by
    rw [hLamAll 4, hLam4]
  let dataVecOf : Fin 6 → alloc.vec.Vec U8 := fun i => Classical.choose (hDataVec i)
  have hDataVecSpec : ∀ i : Fin 6, (dataVecOf i).deref = cellBytes (a i).data :=
    fun i => Classical.choose_spec (hDataVec i)
  have hVAfterDataEmpty : vaultAfter.copied_data.deref.val = [] := by
    rw [hVAfterDataEq]; change (dataVecOf 4).deref.val = []
    rw [hDataVecSpec 4, hCellBytes4]
  have hMode := select_deposit_page_mode_same_page6 program_id a inputs header hLeafIdx hRootSeq hPage
  have hPlan := plan_deposit_transfer_native6 eqRow bytesRow program_id sysId a unique inputs rent
    vaultBump transferIx hNat hAmt hSysId hSysKey hSysExec hSysSig hSysWr
    hSrcOwn hSrcSig hSrcWr hSrcExec hVaultPda hVOwn hVExec hVSig hVWr hVEmpty hRent hSLam hVLam hTransferIx
  have hSlice := entry6_nat_slice a
  obtain ⟨backInfos, hExInfos⟩ := exact_native_deposit_infos6 eqRow clone a unique hClone3 hClone4 hClone5
  have hDepOk := process_deposit_native6 eqRow bytesRow clone program_id sysId a unique wire rent
    inputs header vaultBump transferIx sourceAfter vaultAfter hLoad hNat hAmt hLeafIdx hRootSeq hPage
    hSysId hSysKey hSysExec hSysSig hSysWr hSrcOwn hSrcSig hSrcWr hSrcExec hVaultPda
    hVOwn hVExec hVSig hVWr hVEmpty hRent hSLam hVLam hTransferIx
    hClone3 hClone4 hClone5 hInvoke hSrcAfterLam hVAfterLam hVAfterOwn hVAfterDataEmpty hWriteDep
  have hProcOk := process_instruction_native_deposit6 program_id a wire stackH rent
    hSetRetClear hStackH hTxLevel hWireLen hMagic hRentGet hDepOk
  obtain ⟨log6, hLog6⟩ :=
    processAt7_success_logged frozenSyscalls7 program_id (Entry6 a) wire hProcOk
  -- Concrete pre-state `stEntry` matching `EntryOwner8`, `EntryData`, `EntryLamports`
  let stEntry : PhysicalAccountState := fun k =>
    if h : ∃ i : Fin 6, (a i).key = k then
      let i := Classical.choose h
      { copied_owner := (a i).owner
        copied_lamports := lam0 i
        copied_data := dataVecOf i }
    else
      { copied_owner := sysId, copied_lamports := 0#u64, copied_data := emptyVec }
  have hEntryAt : ∀ i : Fin 6,
      stEntry (a i).key = { copied_owner := (a i).owner, copied_lamports := lam0 i, copied_data := dataVecOf i } := by
    intro i
    have hex : ∃ j : Fin 6, (a j).key = (a i).key := ⟨i, rfl⟩
    simp only [stEntry, dif_pos hex]
    have hEq : Classical.choose hex = i := unique (Classical.choose_spec hex)
    rw [hEq]
  have hNe34 : (a 3).key ≠ (a 4).key := fun h => by have := unique h; omega
  have hNe43 : (a 4).key ≠ (a 3).key := Ne.symm hNe34
  -- Concrete unsigned CPI post-state `uDeposit`: genuinely applies the System deposit transfer
  -- `(a 3) → (a 4)` on `(transferIx, DepositInfos6 a)`, while obeying `poolInvokeUnsignedFrame`
  -- and `PoolCpiOwnerWriteRow` everywhere!
  let uDeposit : InvocationPostState := fun ix infos st key =>
    if ix = transferIx ∧ infos = Array.to_slice (DepositInfos6 a) ∧ instructionWritable ix key then
      if key = (a 4).key ∧ (st key).copied_owner = program_id ∧
         (st key).copied_data = dataVecOf 4 ∧ (st key).copied_lamports.val ≤ 2890880 then
        vaultAfter
      else if key = (a 3).key ∧ (st key).copied_owner = sysId then
        sourceAfter
      else
        st key
    else
      st key
  let s0 : SignedInvocationPostState := fun _ _ _ st => st
  let v0 : InvocationPostState := fun _ _ st => st
  let w0 : WriteDataPostState := fun _ _ _ _ st => st
  let stPost : PhysicalAccountState :=
    fold32 uDeposit s0 v0 w0 concreteNativePost stEntry log6
  let poolIx : solana_instruction.Instruction :=
    { program_id := program_id, accounts := alloc.vec.Vec.new _, data := alloc.vec.Vec.new _ }
  let eDeposit : Execution21 :=
    Execution21.call poolIx (Entry6 a) [] stEntry stPost true (.atom stEntry stPost)
  have hRootSucc : eDeposit.RootSuccess := rfl
  have hNotNo : ¬ executionNoCallTo program_id eDeposit := fun hNo => hNo.1 rfl
  -- Prove `uDeposit` obeys `poolInvokeUnsignedFrame`, `PoolCpiOwnerWriteRow`, and repaired `UnsignedCopyTwoVaultReadback`
  have hUFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame uDeposit := by
    intro ix infos st _ key hNotWr
    change (if ix = transferIx ∧ infos = Array.to_slice (DepositInfos6 a) ∧ instructionWritable ix key then _ else st key) = st key
    simp [hNotWr]
  have hOwnerRow : PoolCpiOwnerWriteRow program_id uDeposit s0 v0 := by
    intro ix st key hOwn _
    refine ⟨fun infos => ?_, fun _ _ => ⟨rfl, rfl, le_refl _⟩, fun _ => ⟨rfl, rfl, le_refl _⟩⟩
    dsimp only [uDeposit]
    by_cases hOut : ix = transferIx ∧ infos = Array.to_slice (DepositInfos6 a) ∧ instructionWritable ix key
    · rw [if_pos hOut]
      by_cases hV : key = (a 4).key ∧ (st key).copied_owner = program_id ∧
          (st key).copied_data = dataVecOf 4 ∧ (st key).copied_lamports.val ≤ 2890880
      · rw [if_pos hV]
        refine ⟨by rw [hVAfterDataEq, hV.2.2.1], by rw [hVAfterOwn, hOwn], ?_⟩
        rw [hVAfterLam]; exact hV.2.2.2
      · rw [if_neg hV]
        have hNotS : ¬ (key = (a 3).key ∧ (st key).copied_owner = sysId) := fun hS =>
          hPoolNeSys (hOwn.symm.trans hS.2)
        rw [if_neg hNotS]
        exact ⟨rfl, rfl, le_refl _⟩
    · rw [if_neg hOut]
      exact ⟨rfl, rfl, le_refl _⟩
  have hUDepositOnVault :
      uDeposit transferIx (Array.to_slice (DepositInfos6 a)) stEntry (a 4).key = vaultAfter := by
    dsimp only [uDeposit]
    have h1 : transferIx = transferIx ∧
        Array.to_slice (DepositInfos6 a) = Array.to_slice (DepositInfos6 a) ∧
        instructionWritable transferIx (a 4).key := ⟨rfl, rfl, hTransferWritableTo⟩
    have h2 : (a 4).key = (a 4).key ∧ (stEntry (a 4).key).copied_owner = program_id ∧
        (stEntry (a 4).key).copied_data = dataVecOf 4 ∧
        (stEntry (a 4).key).copied_lamports.val ≤ 2890880 := by
      rw [hEntryAt 4, hVOwn, hLam4]
      refine ⟨rfl, rfl, rfl, ?_⟩
      dsimp only; decide
    rw [if_pos h1, if_pos h2]
  have hUDepositOnSource :
      uDeposit transferIx (Array.to_slice (DepositInfos6 a)) stEntry (a 3).key = sourceAfter := by
    dsimp only [uDeposit]
    have h1 : transferIx = transferIx ∧
        Array.to_slice (DepositInfos6 a) = Array.to_slice (DepositInfos6 a) ∧
        instructionWritable transferIx (a 3).key := ⟨rfl, rfl, hTransferWritableFrom⟩
    have hNotV : ¬ ((a 3).key = (a 4).key ∧ (stEntry (a 3).key).copied_owner = program_id ∧
        (stEntry (a 3).key).copied_data = dataVecOf 4 ∧
        (stEntry (a 3).key).copied_lamports.val ≤ 2890880) := fun h => hNe34 h.1
    have hS : (a 3).key = (a 3).key ∧ (stEntry (a 3).key).copied_owner = sysId := by
      rw [hEntryAt 3, hSrcOwn]; exact ⟨rfl, rfl⟩
    rw [if_pos h1, if_neg hNotV, if_pos hS]
  have hL1 : Slice.index_usize (Entry6 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [Entry6, Slice.index_usize, pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have hC2 : Slice.index_usize (Entry6 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [Entry6, Slice.index_usize, pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  -- NON-VACUOUS proof of repaired `UnsignedCopyTwoVaultReadback`:
  -- Every single premise IS satisfied on `(rent, inputs, a 1, a 2, .ExistingSamePage header, ...)`,
  -- and uniqueness of the forward run reduces the goal to `hUDepositOnVault`!
  have hReadback : UnsignedCopyTwoVaultReadback frozenSyscalls7 uDeposit s0 v0 w0
      program_id (a 4).key (Entry6 a) wire eDeposit := by
    intro rent' inputs' laneAcc' curPage' mode' ts' exp' plan' plan1' nplan1' wi' cr' upd' pre'
      natAccs' infos' back' sa' va'
      hRent' hLoad' hLane' hCur' _ hMode' hPlan' hPrep' hAdj' hPlan1Eq _ hSlice' hExact' hInv'
    have hREq : rent' = rent := core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRentGet))
    subst rent'
    have hIEq : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
    subst inputs'
    have hLEq : laneAcc' = a 1 := Result.ok_injective (hLane'.symm.trans hL1); subst laneAcc'
    have hCEq : curPage' = a 2 := Result.ok_injective (hCur'.symm.trans hC2); subst curPage'
    have hMEq := core.result.Result.Ok.inj (Result.ok_injective (hMode'.symm.trans hMode))
    rcases Prod.mk.inj hMEq with ⟨rfl, hMEq'⟩
    rcases Prod.mk.inj hMEq' with ⟨rfl, rfl⟩
    have hPEq : plan' = .Native (NPlan6 a transferIx) :=
      core.result.Result.Ok.inj (Result.ok_injective (hPlan'.symm.trans hPlan))
    subst plan'
    have hPrepExact : pair_forest.prepare_deposit_writable_page_v1 (logged solana) program_id (Entry6 a)
        (a 1) (a 2) (.ExistingSamePage header) true 3#usize rent ((), []) =
        .ok (.Ok (pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX, none, none), ((), [])) := rfl
    have hPrPair := Result.ok_injective (hPrep'.symm.trans hPrepExact)
    have hPreNil : pre' = [] := congrArg (fun x => x.2.2) hPrPair
    have hUpdNone : upd' = none := congrArg (fun x => x.2.2) (core.result.Result.Ok.inj (congrArg Prod.fst hPrPair))
    subst hPreNil; subst hUpdNone
    have hAdjExact : pair_forest.adjust_deposit_transfer_plan_v1 (.Native (NPlan6 a transferIx)) none =
        .ok (.Ok (.Native (NPlan6 a transferIx))) := rfl
    have hP1Eq : plan1' = .Native (NPlan6 a transferIx) :=
      core.result.Result.Ok.inj (Result.ok_injective (hAdj'.symm.trans hAdjExact))
    rw [hPlan1Eq] at hP1Eq
    have hNP : nplan1' = NPlan6 a transferIx := pair_forest.DepositTransferPlanV1.Native.inj hP1Eq
    subst hNP
    have hNaEq : natAccs' = NatSlice6 a := Result.ok_injective (hSlice'.symm.trans hSlice)
    subst hNaEq
    have hInfEq : infos' = DepositInfos6 a :=
      core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (hExact'.symm.trans hExInfos)))
    subst hInfEq
    have hInvPair := core.result.Result.Ok.inj (Result.ok_injective (hInv'.symm.trans hInvoke))
    have hVaEq : va' = vaultAfter := congrArg Prod.snd hInvPair
    subst hVaEq
    simpa [NPlan6, fold, eDeposit, Execution21.pre] using hUDepositOnVault
  -- Build `EntryOwner8`, `EntryData`, `EntryLamports`, and `FaithfulPoolVaultBundle`
  have hFaith33 : AspisContracts.RuntimeFaithfulPool33 frozenSyscalls7 program_id (Entry6 a) wire
      uDeposit s0 v0 w0 concreteNativePost eDeposit := by
    intro _ log' hLog'
    have hEq : log' = log6 := congrArg Prod.snd (Result.ok_injective (hLog'.symm.trans hLog6))
    subst hEq; rfl
  have hEntryOwn : EntryOwner8 (Entry6 a) eDeposit.pre := by
    intro i acc hi
    obtain ⟨j, rfl⟩ := entry6_index_mem a i acc hi
    change (a j).owner = (stEntry (a j).key).copied_owner
    rw [hEntryAt]
  have hEntryData : AspisContracts.EntryData cellBytes (Entry6 a) eDeposit := by
    intro i acc hi
    obtain ⟨j, rfl⟩ := entry6_index_mem a i acc hi
    change cellBytes (a j).data = (stEntry (a j).key).copied_data.deref
    rw [hEntryAt, hDataVecSpec]
  have hEntryLam : AspisContracts.EntryLamports cellLamports (Entry6 a) eDeposit := by
    intro i acc hi
    obtain ⟨j, rfl⟩ := entry6_index_mem a i acc hi
    change cellLamports (a j).lamports = (stEntry (a j).key).copied_lamports
    rw [hEntryAt, ← lamportsCarried (a j) (lam0 j) (hLamAll j)]
  let b : FaithfulPoolVaultBundle frozenSyscalls7 program_id (a 4).key 890880
      (Entry6 a) wire eDeposit :=
    { u := uDeposit, s := s0, v := v0, w := w0, lamportPost := concreteNativePost
      faithful33 := hFaith33
      lamportBoundary := concreteNativePost_satisfies_transferLamportsPoolFnV2
      writeFrame := fun _ _ _ _ _ _ _ => rfl
      ownerRow := hOwnerRow
      eqRow := eqRow
      clone := clone
      metas := metas
      builders := builders
      createExecute := createExecute
      createBoundary := createBoundary
      createMeta := createMeta
      allocateMeta := allocateMeta
      assignMeta := assignMeta
      transferMeta := transferMeta
      unsignedFrame := hUFrame
      signedFrame := fun _ _ _ _ _ _ _ => rfl
      createFrame := fun _ _ _ _ _ _ _ _ _ => rfl
      invoke := invoke
      verifierBoundary := verifierBoundary
      verifierFrame := fun _ _ _ _ _ _ _ _ => rfl
      system := sysId, token := tokId, systemId := hSysId, tokenId := hTokId
      hPoolNeSys := hPoolNeSys, hPoolNeTok := hPoolNeTok
      entryOwner := hEntryOwn
      cellBytes := cellBytes, borrowCarried := borrowCarried, entryData := hEntryData
      cellLamports := cellLamports, entryLamports := hEntryLam
      lamportsCarried := lamportsCarried
      hRentEq := fun r' hr' => by
        have : r' = rent := core.result.Result.Ok.inj (Result.ok_injective (hr'.symm.trans hRentGet))
        subst this; exact ⟨890880#u64, hRent, le_refl _⟩
      hDepositReadback := hReadback }
  have hShapeEntry : NativeVaultShape program_id (stEntry (a 4).key) := by
    simp [hEntryAt, NativeVaultShape, hVOwn, hDataVecSpec, hCellBytes4]
  have hFwd6 : NativeDepositForwardRun solana program_id (Entry6 a) wire rent ()
      inputs (NPlan6 a transferIx) (DepositInfos6 a) sourceAfter vaultAfter () := by
    refine ⟨a 1, a 2, .ExistingSamePage header, 3#usize, 6#usize, NPlan6 a transferIx,
      pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX, none, none, (), NatSlice6 a,
      hLoad, hL1, hC2, hNat, hMode, hPlan, rfl, rfl, hSlice, ⟨backInfos, hExInfos⟩, ?_⟩
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1
    simp [NPlan6, hInvoke]
  -- Exact post-state on `a 4` (`vault`) via `faithful33_deposit_sync` (genuinely exercising `b.hDepositReadback`!)
  obtain ⟨hPreVLamEq, hPostVEq⟩ :=
    faithful33_deposit_sync frozenSyscalls7 program_id (a 4).key 890880 (Entry6 a) wire eDeposit
      hRootSucc hProcOk b hShapeEntry rent inputs (NPlan6 a transferIx) (DepositInfos6 a)
      sourceAfter vaultAfter hMagic hRentGet hFwd6 rfl
  have hPostVShape : NativeVaultShape program_id (eDeposit.post (a 4).key) := by
    rw [hPostVEq]; exact ⟨hVAfterOwn, hVAfterDataEmpty⟩
  have hPostVLam : (eDeposit.post (a 4).key).copied_lamports.val = 2890880 := by
    rw [hPostVEq, hVAfterLam]; decide
  -- Exact post-state on `a 3` (`source/depositor`) directly from `log6`: `10_000_000 → 8_000_000`
  have hPostSLam : (eDeposit.post (a 3).key).copied_lamports.val = 8000000 := by
    have hReqTx : processor.require_transaction_level_invocation_v1 stackH = .ok (.Ok ()) := by
      unfold processor.require_transaction_level_invocation_v1; simp [hTxLevel]
    obtain ⟨magic, hIdx, hMagicVal⟩ := hMagic
    have hArr : ∀ m0 m1 m2 m3 : U8,
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8))
          (Array.make 4#usize [m0, m1, m2, m3]) () =
          .ok (Array.to_slice (Array.make 4#usize [m0, m1, m2, m3])) := by
      intro m0 m1 m2 m3
      simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
    have hNe0 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
        (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8])) = .ok false := by
      rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
    have hNe1 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
        (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8])) = .ok false := by
      rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
    have hEq2 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
        (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8])) = .ok true := by
      rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
    have hBindOk : ∀ {α β : Type} (x : α) (f : α → Result β), (Result.ok x >>= f) = f x :=
      fun _ _ => by simp
    have hDepTr30 : ∃ log30,
        depositTrace solana program_id (Entry6 a) wire rent () [] = .ok ((.Ok (), ()), log30) ∧
        log6 = log30.map liftEntry30 := by
      unfold processTraceAt7 dispatchTraceAt7 frozenSyscalls7 at hLog6
      dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
        SeqRight.seqRight, StateT.bind, StateT.pure, StateT.lift, Pure.pure] at hLog6
      simp only [StateT.bind, StateT.pure, plain32, lift, hBindOk, hSetRetClear, hStackH, hReqTx,
        core.result.Result.Insts.CoreOpsTry.branch,
        hWireLen, ↓reduceIte, hIdx, hArr, hNe0, hNe1, hEq2, hRentGet,
        Bool.false_eq_true, bind_ok] at hLog6
      cases hD : depositTrace32 solana program_id (Entry6 a) wire rent () [] with
      | div => rw [hD] at hLog6; simp at hLog6
      | vis e k => rw [hD] at hLog6; simp at hLog6
      | ret pair =>
        rcases pair with ⟨⟨res, u⟩, log'⟩
        rw [hD] at hLog6
        cases res with
        | Err err => simp [StateT.bind, plain32, hBindOk, hSetRetClear] at hLog6
        | Ok _ =>
          simp [plain32] at hLog6
          subst hLog6
          obtain ⟨log30, hD30, hMap⟩ := liftTrace30_inv _ [] log' _ hD
          rw [List.nil_append] at hMap
          exact ⟨log30, hD30, hMap⟩
    obtain ⟨log30, hDepTr, hLogMap⟩ := hDepTr30
    -- Compute `log30` directly: `[.pool (.invoke_copy_two_v1 ...)] ++ wTail` where `wTail` only has `.WRITE`
    -- Since `w0` is identity, `fold` ignores every `.WRITE`!
    unfold depositTrace at hDepTr
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDepTr
    obtain ⟨r0, hr0, hDepTr⟩ := bind_plain30_inv _ _ _ _ _ hDepTr
    have : r0 = .Ok inputs := Result.ok_injective (hr0.symm.trans hLoad); subst r0
    obtain ⟨la, hla, hDepTr⟩ := bind_plain30_inv _ _ _ _ _ hDepTr
    have : la = a 1 := Result.ok_injective (hla.symm.trans hL1); subst la
    obtain ⟨cp, hcp, hDepTr⟩ := bind_plain30_inv _ _ _ _ _ hDepTr
    have : cp = a 2 := Result.ok_injective (hcp.symm.trans hC2); subst cp
    obtain ⟨isNat, hnat, hDepTr⟩ := bind_plain30_inv _ _ _ _ _ hDepTr
    have : isNat = true := Result.ok_injective (hnat.symm.trans hNat); subst isNat
    obtain ⟨r1, hr1, hDepTr⟩ := bind_plain30_inv _ _ _ _ _ hDepTr
    have : r1 = .Ok (.ExistingSamePage header, 3#usize, 6#usize) :=
      Result.ok_injective (hr1.symm.trans hMode); subst r1
    obtain ⟨r2, hr2, hDepTr⟩ := bind_plain30_inv _ _ _ _ _ hDepTr
    have : r2 = .Ok (.Native (NPlan6 a transferIx)) :=
      Result.ok_injective (hr2.symm.trans hPlan); subst r2
    obtain ⟨⟨r3, rt1'⟩, l1, hPrepTr, hDepTr⟩ := bind_trace30_inv _ _ _ _ _ hDepTr
    unfold prepare_deposit_writable_page_v1Trace at hPrepTr
    obtain ⟨pre, hPrepLog, hL1Eq⟩ := collect_inv _ Entry.pool [] l1 _ rt1' hPrepTr
    have hPrepExact : pair_forest.prepare_deposit_writable_page_v1 (logged solana) program_id (Entry6 a)
        (a 1) (a 2) (.ExistingSamePage header) true 3#usize rent ((), []) =
        .ok (.Ok (pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX, none, none), ((), [])) := rfl
    have hPrPair := Result.ok_injective (hPrepLog.symm.trans hPrepExact)
    have hr3 : r3 = .Ok (pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX, none, none) :=
      congrArg Prod.fst hPrPair
    have hPreNil : pre = [] := congrArg (fun x => x.2.2) hPrPair
    subst hr3; subst hPreNil; cases rt1'
    simp only [List.map_nil, List.append_nil] at hL1Eq; subst hL1Eq
    obtain ⟨r4, hr4, hDepTr⟩ := bind_plain30_inv _ _ _ _ _ hDepTr
    have : r4 = .Ok (.Native (NPlan6 a transferIx)) := Result.ok_injective hr4.symm; subst r4
    obtain ⟨⟨r5, rt2'⟩, l2, hSettleTr, hDepTr⟩ := bind_trace30_inv _ _ _ _ _ hDepTr
    cases r5 with
    | Err _ =>
      simp only [plain, StateT.pure, pure, bind_ok] at hDepTr
      cases congrArg (fun x => x.1.1) (Result.ok_injective hDepTr)
    | Ok u5 =>
      cases u5; cases rt2'
      obtain ⟨r6, l3, hDW, hDepTr⟩ := bind_trace30_inv _ _ _ _ _ hDepTr
      simp only [plain, StateT.pure, pure, bind_ok] at hDepTr
      have hFin := Result.ok_injective hDepTr
      have hr6 : r6 = .Ok () := congrArg (fun x => x.1.1) hFin
      have hl3 : l3 = log30 := congrArg Prod.snd hFin
      subst r6; subst l3
      unfold settle_deposit_transfer_v1Trace at hSettleTr
      obtain ⟨postCalls, hSettleLog, hL2Eq⟩ := collect_inv _ Entry.pool [] l2 _ () hSettleTr
      have hPostCalls : postCalls = [CallRecord.invoke_copy_two_v1 () () transferIx
          (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize (.Ok (sourceAfter, vaultAfter))] := by
        unfold pair_forest.settle_deposit_transfer_v1 at hSettleLog
        obtain ⟨end3, hEnd3, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
        have : end3 = Std.Usize.wrapping_add 3#usize 3#usize := Result.ok_injective hEnd3.symm; subst end3
        obtain ⟨na, hna, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
        have : na = NatSlice6 a := Result.ok_injective (hna.symm.trans hSlice); subst na
        obtain ⟨⟨rEx, _⟩, hrEx, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
        have : rEx = .Ok (DepositInfos6 a) :=
          congrArg Prod.fst (Result.ok_injective (hrEx.symm.trans hExInfos)); subst rEx
        obtain ⟨sInf, hsInf, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
        have : sInf = Array.to_slice (DepositInfos6 a) := Result.ok_injective hsInf.symm; subst sInf
        obtain ⟨⟨rInv, ⟨_, cs⟩⟩, hInvLog, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
        dsimp only [logged] at hInvLog
        unfold appendCall at hInvLog
        have hInvCall : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1
            () transferIx (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize =
            .ok (.Ok (sourceAfter, vaultAfter), ()) := by
          unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1
          simp [hInvoke]
        simp only [NPlan6, processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1] at hInvLog
        rw [hInvCall] at hInvLog
        simp only [bind_ok] at hInvLog
        have hInvPair := Result.ok_injective hInvLog
        have hrInv : rInv = .Ok (sourceAfter, vaultAfter) := (congrArg Prod.fst hInvPair).symm
        have hcs : cs = [CallRecord.invoke_copy_two_v1 () () transferIx
            (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize (.Ok (sourceAfter, vaultAfter))] :=
          (congrArg (fun x => x.2.2) hInvPair).symm
        rw [hrInv] at hSettleLog
        obtain ⟨cf, hcf, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
        have hcfEq : cf = .Continue (sourceAfter, vaultAfter) := Result.ok_injective hcf.symm
        rw [hcfEq] at hSettleLog
        obtain ⟨_, _, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
        exact ((congrArg (fun x => x.2.2) (Result.ok_injective hSettleLog)).symm).trans hcs
      -- All entries appended by `depositWrites` are `.WRITE`, which `w0` ignores!
      have hDWId : ∀ st, fold uDeposit s0 v0 w0 st log30 = fold uDeposit s0 v0 w0 st l2 := by
        intro st
        have hOnlyW : ∃ wTail, log30 = l2 ++ wTail ∧
            ∀ e ∈ wTail, ∃ acc lo hi bytes ans, e = .WRITE acc lo hi bytes ans := by
          unfold depositWrites at hDW
          dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
          obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
          obtain ⟨⟨_, pageWr, _⟩, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
          obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
          obtain ⟨rll, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
          cases rll with
          | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
          | Ok _ =>
            obtain ⟨rpl, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
            cases rpl with
            | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
            | Ok _ =>
              obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              obtain ⟨bL, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              cases bL with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
              | true =>
                simp only [↓reduceIte] at hDW
                obtain ⟨bP, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                cases bP with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                  obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                  simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
                | true =>
                  simp only [↓reduceIte] at hDW
                  obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                  obtain ⟨rW1, lM, hW1, hDW⟩ := bind_trace30_inv _ _ _ _ _ hDW
                  cases rW1 with
                  | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
                  | Ok uW1 =>
                    cases uW1
                    have hLM := write_emit_inv _ _ _ _ _ _ hW1
                    cases pageWr with
                    | TwoRootPrefix pfx =>
                      unfold rootWrites at hDW
                      dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
                      obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                      obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                      have hEnd2 := write_emit_inv _ _ _ _ _ _ hDW
                      refine ⟨[_, _], by rw [hEnd2, hLM, List.append_assoc]; rfl, ?_⟩
                      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
                    | OneRootPrefix pfx =>
                      unfold rootWrites at hDW
                      dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
                      obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                      obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                      have hEnd2 := write_emit_inv _ _ _ _ _ _ hDW
                      refine ⟨[_, _], by rw [hEnd2, hLM, List.append_assoc]; rfl, ?_⟩
                      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
                    | AppendOne app =>
                      unfold rootWrites at hDW
                      dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
                      obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                      obtain ⟨rA, lA, hWA, hDW⟩ := bind_trace30_inv _ _ _ _ _ hDW
                      cases rA with
                      | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
                      | Ok uA =>
                        cases uA
                        have hLA := write_emit_inv _ _ _ _ _ _ hWA
                        obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                        have hEnd2 := write_emit_inv _ _ _ _ _ _ hDW
                        refine ⟨[_, _, _], by rw [hEnd2, hLA, hLM, List.append_assoc, List.append_assoc]; rfl, ?_⟩
                        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                        rcases he with rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
        obtain ⟨wTail, hEqT, hW⟩ := hOnlyW
        rw [hEqT, fold_append]
        generalize fold uDeposit s0 v0 w0 st l2 = stMid
        clear hEqT
        induction wTail generalizing stMid with
        | nil => rfl
        | cons e rs ih =>
          obtain ⟨acc, lo, hi, bytes, ans, rfl⟩ := hW e List.mem_cons_self
          have hStep : @effect processor.SolanaPoolCpiRuntimeV1 uDeposit s0 v0 w0 stMid
              (.WRITE acc lo hi bytes ans) = stMid := rfl
          simpa only [fold, List.foldl_cons, hStep] using ih (fun x hx => hW x (List.mem_cons_of_mem _ hx)) stMid
      change (fold32 uDeposit s0 v0 w0 concreteNativePost stEntry log6 (a 3).key).copied_lamports.val = 8000000
      rw [hLogMap, fold32_map_liftEntry30, hDWId, hL2Eq, List.nil_append, hPostCalls]
      simp only [List.map_cons, List.map_nil, fold, List.foldl_cons, List.foldl_nil, effect, poolEffect]
      rw [hUDepositOnSource, hSrcAfterLam]
      decide
  -- Exact `VaultProjectedNativeTxClass.nativeDeposit` at `dep = 2, wit = 0`!
  have hClsDep : VaultProjectedNativeTxClass program_id (a 4).key 890880 (ixAsObservedTx eDeposit) 2 0 :=
    .nativeDeposit solana (pkNe_of_poolPubkeyEq eqRow) vecEmpty_of_stdlib
      (Entry6 a) wire rent () () inputs (NPlan6 a transferIx) (DepositInfos6 a)
      sourceAfter vaultAfter rfl hDepOk hFwd6 rfl (by rw [hAmt]; rfl) rfl hPreVLamEq hPostVEq
  exact ⟨eDeposit, b, hRootSucc, hNotNo, hProcOk, hLoad, hNat, hShapeEntry, hPostVShape,
    by change (stEntry (a 4).key).copied_lamports.val = 890880; rw [hEntryAt 4, hLam4]; dsimp only; decide,
    hPostVLam,
    by change (stEntry (a 3).key).copied_lamports.val = 10000000; rw [hEntryAt 3, hLam3]; dsimp only; decide,
    hPostSLam,
    hUDepositOnVault,
    hClsDep⟩

/-! ## 5. Whole-Premise Non-Vacuity of the Join Corollaries on a Real Native Deposit (`AS8D`, `ts = [t]`) -/

/-- **WHOLE-PREMISE NON-VACUITY OF THE R3-FREE, R4-DERIVED HEADLINE JOIN ON A REAL NATIVE DEPOSIT
(`AS8D`, `is_native_sol_identity_v1 = true`, `ts H = [tx_deposit]`, `k = 1`, `Q = 0`)**:

Relative to the explicitly listed adopted SDK rows (and flagged `NOT-A-ROW` opaque premises),
exhibits ONE concrete 6-account real native SOL deposit transaction `tx_deposit` (`Entry6 a`,
`AS8D` magic, `dep = 2` = `2_000_000` lamports, `vault: 890_880 → 2_890_880`,
`source: 10_005_000 → 10_000_000 → 8_000_000`) meeting EVERY SINGLE PREMISE of
`native_debits_backed_unaided_exhausted_faithful_multiIx` (for ALL oracles `H : Bytes → State`,
with ZERO accepting verifier proof needed!), where:
- `UnsignedCopyTwoVaultReadback` is discharged **NON-VACUOUSLY** (`load_deposit_inputs_v1` returns
  `.ok (.Ok inputs)` and `is_native_sol_identity_v1 = .ok true`);
- `VaultProjectedMultiIxOracleTxClass33` holds at exact `ixDeltas = [(2, 0)]` (via `.base (.nativeDeposit ...)`,
  NOT vacuous `(0, 0)`);
- `e2eNativeMultiIxDebitsFailureMass ... ≤ ((0 : ℚ) + (1 : ℚ)) / (2 : ℚ) ^ 100`. -/
theorem native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (program_id sysId tokId : solana_pubkey.Pubkey)
    (hPoolNeSys : program_id ≠ sysId) (hPoolNeTok : program_id ≠ tokId)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokId)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (stackH : Usize) (rent : solana_rent.Rent)
    (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1)
    (vaultBump : U8)
    (transferIx : solana_instruction.Instruction)
    (emptyVec : alloc.vec.Vec U8)
    (lam0 : Fin 6 → U64)
    (hLamAll : ∀ i : Fin 6, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lam0 i))
    (hLam3 : lam0 3 = 10000000#u64)
    (hLam4 : lam0 4 = 890880#u64)
    (cellBytes : PoolCellBytes)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports)
    (hCellBytes4 : (cellBytes (a 4).data).val = [])
    (hDataVec : ∀ i : Fin 6, ∃ v : alloc.vec.Vec U8, v.deref = cellBytes (a i).data)
    (hSetRetClear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ())
    (hStackH : processor.runtime_stack_height_v1 = .ok stackH)
    (hTxLevel : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH)
    (hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (hLoad : pair_forest.load_deposit_inputs_v1 program_id (Entry6 a) wire = .ok (.Ok inputs))
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAmt : inputs.amount = 2#u32)
    (hLeafIdx : inputs.lane.tree.next_leaf_index = 1#u64)
    (hRootSeq : inputs.append.root_sequence = 2#u64)
    (hPage : pair_forest.validate_lane_current_page program_id (a 1) (a 2) inputs.lane true none =
      .ok (.Ok header))
    (hSysKey : (a 5).key = sysId)
    (hSysExec : (a 5).executable = true)
    (hSysSig : (a 5).is_signer = false)
    (hSysWr : (a 5).is_writable = false)
    (hSrcOwn : (a 3).owner = sysId)
    (hSrcSig : (a 3).is_signer = true)
    (hSrcWr : (a 3).is_writable = true)
    (hSrcExec : (a 3).executable = false)
    (hVaultPda : vault.pool_v1_native_vault_address program_id (a 0).key = .ok ((a 4).key, vaultBump))
    (hVOwn : (a 4).owner = program_id)
    (hVExec : (a 4).executable = false)
    (hVSig : (a 4).is_signer = false)
    (hVWr : (a 4).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 4) = .ok true)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hTransferIx : solana_system_interface.instruction.transfer (a 3).key (a 4).key 2000000#u64 = .ok transferIx)
    (hTransferWritableFrom : instructionWritable transferIx (a 3).key)
    (hTransferWritableTo : instructionWritable transferIx (a 4).key)
    (hClone3 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c, b))
    (hClone4 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (c, b))
    (hClone5 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (c, b))
    (sourceAfter vaultAfter : account_write.AccountCopyV1)
    (hInvoke : account_write.invoke_copy_two_v1 transferIx
      (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (sourceAfter, vaultAfter)))
    (hSrcAfterLam : sourceAfter.copied_lamports = 8000000#u64)
    (hVAfterLam : vaultAfter.copied_lamports = 2890880#u64)
    (hVAfterOwn : vaultAfter.copied_owner = program_id)
    (hVAfterDataEq : vaultAfter.copied_data = Classical.choose (hDataVec 4))
    (hWriteDep : pair_forest.write_deposit_accounts_v1 (Entry6 a)
      pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none (.ExistingSamePage header) inputs =
      .ok (.Ok ()))
    (c0 : AspisRefine.Stage2.EntryContext)
    (g : Bytes → State) :
    ∃ (adv : Adversary Bytes State EntryContext)
      (t : ObservedTransaction13)
      (beforeFn afterFn : (Bytes → State) → PhysicalAccountState)
      (txIxDeltas : (Bytes → State) → List (List (Nat × Nat))),
      -- Whole premise set of `native_debits_backed_unaided_exhausted_faithful_multiIx` at `ts = fun _ => [t]`:
      (∀ H V, ownReads V id adv H 1 [] [] ≤ 0) ∧
      (∀ H, NativeVaultShape program_id (beforeFn H (a 4).key)) ∧
      (∀ H, 890880 ≤ (beforeFn H (a 4).key).copied_lamports.val) ∧
      (∀ H, Transactions13 [t] (beforeFn H) (afterFn H)) ∧
      (∀ H, RuntimeMultiIxFaithfulTxModel H program_id (a 4).key 890880 t (campaignRuns D d adv 1 H)) ∧
      -- Non-vacuity of `AS8D` deposit readback & exact `(dep = 2, wit = 0)` class + balances:
      pair_forest.load_deposit_inputs_v1 program_id (Entry6 a) wire = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧
      (∀ H, VaultProjectedMultiIxOracleTxClass33 H program_id (a 4).key 890880 t [(2, 0)]
        (campaignRuns D d adv 1 H)) ∧
      (∀ H, (beforeFn H (a 4).key).copied_lamports.val = 890880 ∧
            (afterFn H (a 4).key).copied_lamports.val = 2890880) ∧
      (∀ H, (beforeFn H (a 3).key).copied_lamports.val = 10005000 ∧
            (afterFn H (a 3).key).copied_lamports.val = 8000000) ∧
      -- Conclusion of `native_debits_backed_unaided_exhausted_faithful_multiIx`:
      (∀ H, List.Forall₂ (fun tx ixDs =>
        VaultProjectedMultiIxOracleTxClass33 H program_id (a 4).key 890880
          tx ixDs (campaignRuns D d adv 1 H)) [t] (txIxDeltas H)) ∧
      e2eNativeMultiIxDebitsFailureMass D d program_id (a 4).key 890880 adv 1
        txIxDeltas beforeFn afterFn g ≤ ((0 : ℚ) + (1 : ℚ)) / (2 : ℚ) ^ 100 := by
  obtain ⟨eDeposit, b, hRootSucc, hNotNo, hProcOk, _, _, hShapeEntry, _,
    hPreVLam, hPostVLam, _, hPostSLam, _, hClsDep⟩ :=
    faithfulPoolVaultBundle_nonvacuous_deposit6 eqRow bytesRow clone metas builders
      createExecute createBoundary createMeta allocateMeta assignMeta transferMeta
      invoke verifierBoundary program_id sysId tokId hPoolNeSys hPoolNeTok hSysId hTokId
      a unique wire stackH rent inputs header vaultBump transferIx emptyVec lam0
      hLamAll hLam3 hLam4 cellBytes borrowCarried cellLamports lamportsCarried
      hCellBytes4 hDataVec hSetRetClear hStackH hTxLevel hRentGet hLoad hNat hAmt
      hLeafIdx hRootSeq hPage hSysKey hSysExec hSysSig hSysWr hSrcOwn hSrcSig hSrcWr hSrcExec
      hVaultPda hVOwn hVExec hVSig hVWr hVEmpty hRent hTransferIx
      hTransferWritableFrom hTransferWritableTo hClone3 hClone4 hClone5
      sourceAfter vaultAfter hInvoke hSrcAfterLam hVAfterLam hVAfterOwn hVAfterDataEq hWriteDep
  have hMagic := load_deposit_inputs_magic program_id (Entry6 a) wire inputs hLoad
  have hNe43 : (a 4).key ≠ (a 3).key := fun h => by have := unique h; omega
  -- Pre-tx state `stBefore`: identical to `eDeposit.pre` except depositor `a 3` pays 5,000 lamport tx fee
  let stBefore : PhysicalAccountState := fun k =>
    if k = (a 3).key then
      { eDeposit.pre k with copied_lamports := 10005000#u64 }
    else eDeposit.pre k
  let tx_deposit : ObservedTransaction13 :=
    ({ before := stBefore, entry := eDeposit.pre, tentative := eDeposit.post, rolledBack := stBefore,
       committed := true, instructions := [eDeposit] }, [])
  let adv : Adversary Bytes State EntryContext := fun _ _ => .done c0
  let ts : (Bytes → State) → List ObservedTransaction13 := fun _ => [tx_deposit]
  let beforeFn : (Bytes → State) → PhysicalAccountState := fun _ => stBefore
  let afterFn : (Bytes → State) → PhysicalAccountState := fun _ => eDeposit.post
  have hBudget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H 1 [] [] ≤ 0 := by
    intro H V; simp [adv, ownReads, AspisV8R19.MemoizedProgramLaw.eval]
  have hPreVBefore : stBefore (a 4).key = eDeposit.pre (a 4).key := by
    simp [stBefore, hNe43]
  have hInitShapeAll : ∀ H, NativeVaultShape program_id (beforeFn H (a 4).key) := fun _ => by
    change NativeVaultShape program_id (stBefore (a 4).key)
    rw [hPreVBefore]; exact hShapeEntry
  have hInitRentAll : ∀ H, 890880 ≤ (beforeFn H (a 4).key).copied_lamports.val := fun _ => by
    change 890880 ≤ (stBefore (a 4).key).copied_lamports.val
    rw [hPreVBefore, hPreVLam]
  have hThreadAll : ∀ H, Transactions13 (ts H) (beforeFn H) (afterFn H) := fun _ => by
    simp [ts, beforeFn, afterFn, tx_deposit, Transactions13, Transaction21.after]
  have hRuntimeOne : ∀ H,
      RuntimeMultiIxFaithfulTxModel H program_id (a 4).key 890880 tx_deposit (campaignRuns D d adv 1 H) := by
    intro H
    refine
      { hRollback := fun hF => by simp [tx_deposit] at hF
        hPreprocess := fun _ => by simp [tx_deposit, hPreVBefore]
        hThread := fun _ => Thread21.cons eDeposit [] eDeposit.pre eDeposit.post rfl (Thread21.nil eDeposit.post)
        hIxs := fun _ e he => ?_ }
    simp only [tx_deposit, List.mem_singleton] at he
    subst he
    refine
      { hOutside := fun _ hNo => False.elim (hNotNo hNo)
        hPoolCall := fun _ => ⟨Entry6 a, wire, hRootSucc, hProcOk, ⟨b⟩, fun slot rent' hTerm =>
          False.elim (terminal_impossible_on_as8d program_id (Entry6 a) wire slot rent' hMagic hTerm)⟩ }
  have hRuntimeAll : ∀ H, ∀ tx ∈ ts H,
      RuntimeMultiIxFaithfulTxModel H program_id (a 4).key 890880 tx (campaignRuns D d adv 1 H) := by
    intro H tx htx
    simp only [ts, List.mem_singleton] at htx; subst htx; exact hRuntimeOne H
  obtain ⟨txIxDeltas, hClsAll, _, hMass⟩ :=
    native_debits_backed_unaided_exhausted_faithful_multiIx D d ContractAny ContractReserve
      program_id (a 4).key 890880 (by decide) adv 1 0 (le_refl 1) hBudget
      ts beforeFn afterFn hInitShapeAll hInitRentAll hThreadAll hRuntimeAll g
  have hExact20 : ∀ H, VaultProjectedMultiIxOracleTxClass33 H program_id (a 4).key 890880
      tx_deposit [(2, 0)] (campaignRuns D d adv 1 H) := fun H =>
    .committed rfl (by simp [tx_deposit, hPreVBefore])
      (Thread21.cons eDeposit [] eDeposit.pre eDeposit.post rfl (Thread21.nil eDeposit.post))
      (List.Forall₂.cons ⟨.base hClsDep, fun hPos => by omega⟩ List.Forall₂.nil)
  exact ⟨adv, tx_deposit, beforeFn, afterFn, txIxDeltas,
    hBudget, hInitShapeAll, hInitRentAll, hThreadAll, hRuntimeOne,
    hLoad, hNat, hExact20,
    fun _ => ⟨by change (stBefore (a 4).key).copied_lamports.val = 890880; rw [hPreVBefore, hPreVLam], hPostVLam⟩,
    fun _ => ⟨by change (stBefore (a 3).key).copied_lamports.val = 10005000; simp [stBefore], hPostSLam⟩,
    hClsAll, hMass⟩

/-- **WHOLE-PREMISE NON-VACUITY OF THE 1-TO-1 SINGLE-STEP FAITHFUL JOIN ON A REAL NATIVE DEPOSIT
(`AS8D`, `is_native_sol_identity_v1 = true`, `ts H = [tx_deposit]`, `k = 1`, `Q = 0`)**:
Shows that `native_debits_backed_unaided_exhausted_faithful` is ALSO non-vacuous on the exact same
real 6-account `AS8D` native deposit, with `deltas H = [(2, 0)]`! -/
theorem native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (program_id sysId tokId : solana_pubkey.Pubkey)
    (hPoolNeSys : program_id ≠ sysId) (hPoolNeTok : program_id ≠ tokId)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokId)
    (a : Fin 6 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (stackH : Usize) (rent : solana_rent.Rent)
    (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1)
    (vaultBump : U8)
    (transferIx : solana_instruction.Instruction)
    (emptyVec : alloc.vec.Vec U8)
    (lam0 : Fin 6 → U64)
    (hLamAll : ∀ i : Fin 6, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lam0 i))
    (hLam3 : lam0 3 = 10000000#u64)
    (hLam4 : lam0 4 = 890880#u64)
    (cellBytes : PoolCellBytes)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports)
    (hCellBytes4 : (cellBytes (a 4).data).val = [])
    (hDataVec : ∀ i : Fin 6, ∃ v : alloc.vec.Vec U8, v.deref = cellBytes (a i).data)
    (hSetRetClear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ())
    (hStackH : processor.runtime_stack_height_v1 = .ok stackH)
    (hTxLevel : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH)
    (hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (hLoad : pair_forest.load_deposit_inputs_v1 program_id (Entry6 a) wire = .ok (.Ok inputs))
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAmt : inputs.amount = 2#u32)
    (hLeafIdx : inputs.lane.tree.next_leaf_index = 1#u64)
    (hRootSeq : inputs.append.root_sequence = 2#u64)
    (hPage : pair_forest.validate_lane_current_page program_id (a 1) (a 2) inputs.lane true none =
      .ok (.Ok header))
    (hSysKey : (a 5).key = sysId)
    (hSysExec : (a 5).executable = true)
    (hSysSig : (a 5).is_signer = false)
    (hSysWr : (a 5).is_writable = false)
    (hSrcOwn : (a 3).owner = sysId)
    (hSrcSig : (a 3).is_signer = true)
    (hSrcWr : (a 3).is_writable = true)
    (hSrcExec : (a 3).executable = false)
    (hVaultPda : vault.pool_v1_native_vault_address program_id (a 0).key = .ok ((a 4).key, vaultBump))
    (hVOwn : (a 4).owner = program_id)
    (hVExec : (a 4).executable = false)
    (hVSig : (a 4).is_signer = false)
    (hVWr : (a 4).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 4) = .ok true)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hTransferIx : solana_system_interface.instruction.transfer (a 3).key (a 4).key 2000000#u64 = .ok transferIx)
    (hTransferWritableFrom : instructionWritable transferIx (a 3).key)
    (hTransferWritableTo : instructionWritable transferIx (a 4).key)
    (hClone3 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c, b))
    (hClone4 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (c, b))
    (hClone5 : ∃ c b, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (c, b))
    (sourceAfter vaultAfter : account_write.AccountCopyV1)
    (hInvoke : account_write.invoke_copy_two_v1 transferIx
      (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (sourceAfter, vaultAfter)))
    (hSrcAfterLam : sourceAfter.copied_lamports = 8000000#u64)
    (hVAfterLam : vaultAfter.copied_lamports = 2890880#u64)
    (hVAfterOwn : vaultAfter.copied_owner = program_id)
    (hVAfterDataEq : vaultAfter.copied_data = Classical.choose (hDataVec 4))
    (hWriteDep : pair_forest.write_deposit_accounts_v1 (Entry6 a)
      pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none (.ExistingSamePage header) inputs =
      .ok (.Ok ()))
    (c0 : AspisRefine.Stage2.EntryContext)
    (g : Bytes → State) :
    ∃ (adv : Adversary Bytes State EntryContext)
      (t : ObservedTransaction13)
      (beforeFn afterFn : (Bytes → State) → PhysicalAccountState)
      (deltas : (Bytes → State) → List (Nat × Nat)),
      (∀ H V, ownReads V id adv H 1 [] [] ≤ 0) ∧
      (∀ H, NativeVaultShape program_id (beforeFn H (a 4).key)) ∧
      (∀ H, 890880 ≤ (beforeFn H (a 4).key).copied_lamports.val) ∧
      (∀ H, Transactions13 [t] (beforeFn H) (afterFn H)) ∧
      (∀ H, RuntimeFaithfulCampaignModel H program_id (a 4).key 890880 [t] (campaignRuns D d adv 1 H)) ∧
      (∀ H, (beforeFn H (a 4).key).copied_lamports.val = 890880 ∧
            (afterFn H (a 4).key).copied_lamports.val = 2890880) ∧
      e2eNativeDebitsFailureMass D d program_id (a 4).key 890880 adv 1
        deltas beforeFn afterFn g ≤ ((0 : ℚ) + (1 : ℚ)) / (2 : ℚ) ^ 100 := by
  obtain ⟨eDeposit, b, hRootSucc, hNotNo, hProcOk, _, _, hShapeEntry, _,
    hPreVLam, hPostVLam, _, _, _, _⟩ :=
    faithfulPoolVaultBundle_nonvacuous_deposit6 eqRow bytesRow clone metas builders
      createExecute createBoundary createMeta allocateMeta assignMeta transferMeta
      invoke verifierBoundary program_id sysId tokId hPoolNeSys hPoolNeTok hSysId hTokId
      a unique wire stackH rent inputs header vaultBump transferIx emptyVec lam0
      hLamAll hLam3 hLam4 cellBytes borrowCarried cellLamports lamportsCarried
      hCellBytes4 hDataVec hSetRetClear hStackH hTxLevel hRentGet hLoad hNat hAmt
      hLeafIdx hRootSeq hPage hSysKey hSysExec hSysSig hSysWr hSrcOwn hSrcSig hSrcWr hSrcExec
      hVaultPda hVOwn hVExec hVSig hVWr hVEmpty hRent hTransferIx
      hTransferWritableFrom hTransferWritableTo hClone3 hClone4 hClone5
      sourceAfter vaultAfter hInvoke hSrcAfterLam hVAfterLam hVAfterOwn hVAfterDataEq hWriteDep
  have hMagic := load_deposit_inputs_magic program_id (Entry6 a) wire inputs hLoad
  let tx_deposit : ObservedTransaction13 :=
    ({ before := eDeposit.pre, entry := eDeposit.pre, tentative := eDeposit.post,
       rolledBack := eDeposit.pre, committed := true, instructions := [eDeposit] }, [])
  let adv : Adversary Bytes State EntryContext := fun _ _ => .done c0
  let ts : (Bytes → State) → List ObservedTransaction13 := fun _ => [tx_deposit]
  let beforeFn : (Bytes → State) → PhysicalAccountState := fun _ => eDeposit.pre
  let afterFn : (Bytes → State) → PhysicalAccountState := fun _ => eDeposit.post
  have hBudget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H 1 [] [] ≤ 0 := by
    intro H V; simp [adv, ownReads, AspisV8R19.MemoizedProgramLaw.eval]
  have hInitShapeAll : ∀ H, NativeVaultShape program_id (beforeFn H (a 4).key) := fun _ => hShapeEntry
  have hInitRentAll : ∀ H, 890880 ≤ (beforeFn H (a 4).key).copied_lamports.val := fun _ => by
    change 890880 ≤ (eDeposit.pre (a 4).key).copied_lamports.val
    rw [hPreVLam]
  have hThreadAll : ∀ H, Transactions13 (ts H) (beforeFn H) (afterFn H) := fun _ => by
    simp [ts, beforeFn, afterFn, tx_deposit, Transactions13, Transaction21.after]
  have hNotTxNo : ¬ txNoCallTo program_id tx_deposit.1 := by
    intro hNo
    exact hNotNo (hNo eDeposit (by simp [tx_deposit]))
  have hCampAll : ∀ H, RuntimeFaithfulCampaignModel H program_id (a 4).key 890880
      (ts H) (campaignRuns D d adv 1 H) := by
    intro H
    unfold RuntimeFaithfulCampaignModel campaignRuns shadow
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    refine
      { hRollback := fun hF => by simp [tx_deposit] at hF
        hOutside := fun _ hNo => False.elim (hNotTxNo hNo)
        hPoolCall := fun _ _ => ⟨Entry6 a, wire, eDeposit, hRootSucc, rfl, rfl, hProcOk, ⟨b⟩,
          fun slot rent' hTerm =>
            False.elim (terminal_impossible_on_as8d program_id (Entry6 a) wire slot rent' hMagic hTerm)⟩ }
  obtain ⟨deltas, _, _, hMass⟩ :=
    native_debits_backed_unaided_exhausted_faithful D d ContractAny ContractReserve
      program_id (a 4).key 890880 (by decide) adv 1 0 (le_refl 1) hBudget
      ts beforeFn afterFn hInitShapeAll hInitRentAll hThreadAll hCampAll g
  exact ⟨adv, tx_deposit, beforeFn, afterFn, deltas,
    hBudget, hInitShapeAll, hInitRentAll, hThreadAll, hCampAll,
    fun _ => ⟨hPreVLam, hPostVLam⟩,
    hMass⟩

end AspisE2E.DepositNonVacuity
end
