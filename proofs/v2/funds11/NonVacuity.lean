import funds11.ComposedSoundness
import compose5.Concrete
import compose5.Frozen

/-!
# Non-Vacuity Witnesses for `V2-PIN-5` (`processAtPhysicalW24`, `PhysicalHistoryW24`, `v2_theoremA5_pin5`, `v2_theoremB6_pin5`)

Closes parity row **D10** and repairs every non-vacuity finding of `REFEREE-FUNDS11.md` on
`V2-PIN-5` under the owner's 16 Dec 2026 rule: witness-only completeness/liveness rows
(`stackHeightLivenessRow`, `clearReturnDataLivenessRow`, `sysvarLivenessRow`, and `compose6`
witness bundles) are used EXCLUSIVELY here to inhabit execution witnesses and NEVER enter
`RuntimeLinks`, `OrderedHistory`, or `ComposedSoundness` (verified mechanically by
`funds11/Isolation.lean`).

Proves:
1. **Witness-only Pool dispatch helpers (`process_instruction_as2d`, `process_instruction_as2c`,
   `process_instruction_asq2`)**: reconstruct `processor.process_instruction p a ix = .ok (.Ok ())`
   directly from `stackHeightLivenessRow`, `clearReturnDataLivenessRow`, `sysvarLivenessRow`,
   and the translated `AS2D`, `AS2C`, and `ASQ2` handlers.
2. **Derived legacy SPL `processAtPhysicalW24` on real PIN-5 Step 3
   (`inhabited_spl_processAtPhysicalW24_step3`)**: proves `CustodyConfigBytes24` equality and
   `LiveTokenState24` on `before_vault`, `midVault`, and `after_vault` (`rfl`), proves `SPL-R2`,
   `UnseededWritableFrameRow24`, and `SPL-R3` on `initial s → prepared s → middle s → paidOut s → t`
   with ZERO assumed `hPres`, and inhabits `processAtPhysicalW24` and `PhysicalHistoryW24`.
3. **Necessity of witness-only liveness rows (`no_poolRoot_of_stack_diverges`)**.
4. **Symbolic `charge24` upper bounds, unconditional 3-event `OrderedLedgerBridge`, and
   unconditional concrete native SOL 3-event state chain (`inhabited_native_sol_3event_states`)**:
   standard axioms only (`890,880 → 1,000,890,880 → 1,000,890,880 → 713,890,880`, recipient
   receives `+250,000,000` nonzero lamports, fee `+37,000,000`, `¬ Spent s0`, `Spent s3`).
5. **Non-degenerate native SOL `v2_theoremA5_pin5` witness
   (`nonvacuity_theoremA5_V2_nondegenerate_native`)**: executes a nonempty 3-event native SOL
   history (`AS2D` deposit `+1,000,000,000` lamports -> `AS2C` checkpoint -> `ASQ2` payout of
   `250,000,000` nonzero lamports to `recipientKey` + `37,000,000` fee) through
   `processor.process_instruction` and `processAtPhysicalW24`, proves duplicate-nullifier
   (double-spend) replay rejection directly on `processor.process_instruction` and `processAtW24`,
   constructs `E`, `rt`, `AuthenticatedHistoryW24`, and `ctx` (with proved `chargeLe` and derived
   `OrderedLedgerBridge`), and invokes `v2_theoremA5_pin5` directly.
6. **Non-vacuous, constructed `v2_theoremB6_pin5` witness on PIN-5 Step 3
   (`nonvacuity_theoremB6_V2_step3_pin5`)**: eliminates the vacuous universally quantified `hExec`
   (fixes the ONE concrete Step 3 post-state `t` constructed by `jointWithdrawalClosed`),
   eliminates `hPres` (deriving `SplVaultShape24` from `SPL-R2`/`SPL-R3`/`UnseededWritableFrameRow24`),
   and CONSTRUCTS `F` (the `Experiment`), `CF` (`Coupling`), `A` (`SerialReduction 384`),
   `crypto` (`GamesFor A` from `Poseidon2W24Pair`), `rt` (`PhysicalRuntime`), `ctx`
   (`OrderedNoteContext` with proved `chargeLe`), and the Step 3 witnesses, invoking
   `v2_theoremB6_pin5` directly alongside duplicate-nullifier replay rejection at `t`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace V2.Funds11.NonVacuity

open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds3.WholeDispatch24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open V2.Compose V2.Compose.Step3 V2.Compose.Step3.Linked.Withdrawal V2.Compose.Step3.Pool
open V2.Compose.Step3.Capture
open V2.Campaign V2Model V2Model.Bridge V2.SimSound3 V2.ZK V2.ZK3 V2.Redirect V2.Redirect2 V2.Cost2
open V2.Refine.Fwd8 V2.Refine.Iff.Fixture V2.Refine.Iff.Accepting V2.Refine.OnlineProof
open V2.Funds11

/-! ## 1. Witness-Only Pool Entrypoint Dispatch Helpers (`AS2D`, `AS2C`, `ASQ2`) -/

private theorem slice_index_to4 {ix : Bytes} (hlen : 4 ≤ ix.val.length) :
    ∃ m : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) ix
        { «end» := 4#usize } = .ok m ∧
      m.val = ix.val.take 4 := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index
  dsimp only
  have hL : (4#usize).val ≤ ix.length := hlen
  rw [ite_eq_left hL]
  exact ⟨_, rfl, Slice.from_val _ _⟩

private theorem array_full_slice4 (a : Array U8 4#usize) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) a () = .ok a.to_slice := rfl

private theorem magic_bytes_of_classify {ix : Bytes} {tag : PoolMagic24}
    (h : classifyPoolMagic ix = tag) (hNe : tag ≠ .other) :
    ix.val.take 4 = tag.bytes := by
  unfold classifyPoolMagic at h
  cases hT : ix.val.take 4 with
  | nil => rw [hT] at h; simp [PoolMagic24.bytes] at h; exact False.elim (hNe h.symm)
  | cons b0 r0 =>
    cases r0 with
    | nil => rw [hT] at h; simp [PoolMagic24.bytes] at h; exact False.elim (hNe h.symm)
    | cons b1 r1 =>
      cases r1 with
      | nil => rw [hT] at h; simp [PoolMagic24.bytes] at h; exact False.elim (hNe h.symm)
      | cons b2 r2 =>
        cases r2 with
        | nil => rw [hT] at h; simp [PoolMagic24.bytes] at h; exact False.elim (hNe h.symm)
        | cons b3 r3 =>
          cases r3 with
          | cons _ _ => rw [hT] at h; simp [PoolMagic24.bytes] at h; exact False.elim (hNe h.symm)
          | nil =>
            rw [hT] at h
            by_cases h0 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 50#u8 ∧ b3 = 73#u8
            · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
              have : tag = .as2i := by simpa [PoolMagic24.bytes] using h.symm
              subst this; rfl
            · by_cases h1 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 50#u8 ∧ b3 = 68#u8
              · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
                have : tag = .as2d := by simpa [PoolMagic24.bytes] using h.symm
                subst this; rfl
              · by_cases h2 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 50#u8 ∧ b3 = 67#u8
                · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
                  have : tag = .as2c := by simpa [PoolMagic24.bytes] using h.symm
                  subst this; rfl
                · by_cases h3 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 81#u8 ∧ b3 = 50#u8
                  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
                    have : tag = .asq2 := by simpa [PoolMagic24.bytes] using h.symm
                    subst this; rfl
                  · by_cases h4 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 56#u8 ∧ b3 = 73#u8
                    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
                      have : tag = .as8i := by simpa [PoolMagic24.bytes] using h.symm
                      subst this; rfl
                    · by_cases h5 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 56#u8 ∧ b3 = 67#u8
                      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h5
                        have : tag = .as8c := by simpa [PoolMagic24.bytes] using h.symm
                        subst this; rfl
                      · by_cases h6 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 56#u8 ∧ b3 = 68#u8
                        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h6
                          have : tag = .as8d := by simpa [PoolMagic24.bytes] using h.symm
                          subst this; rfl
                        · by_cases h7 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 81#u8 ∧ b3 = 56#u8
                          · obtain ⟨rfl, rfl, rfl, rfl⟩ := h7
                            have : tag = .asq8 := by simpa [PoolMagic24.bytes] using h.symm
                            subst this; rfl
                          · simp [PoolMagic24.bytes, h0, h1, h2, h3, h4, h5, h6, h7] at h
                            exact False.elim (hNe h.symm)

/-- Reconstruct `processor.process_instruction` from `dispatch_pool_instruction_v1` using
the witness-only stack-height and return-data clear liveness rows. -/
theorem process_instruction_of_dispatch
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    {p : PK} {a : Slice AI} {ix : Bytes}
    (hlen : 4 ≤ ix.val.length)
    (hDisp : processor.dispatch_pool_instruction_v1 p a ix = .ok (.Ok (.Ok ()))) :
    processor.process_instruction p a ix = .ok (.Ok ()) := by
  have hEnough : ¬ Slice.len ix < 4#usize := by
    intro h
    have h' := (UScalar.lt_equiv _ _).mp h
    rw [Slice.len_val] at h'
    exact (Nat.not_lt_of_le hlen) h'
  have hGate : processor.require_transaction_level_invocation_v1 1#usize = .ok (.Ok ()) := by
    unfold processor.require_transaction_level_invocation_v1
    rw [height.2, bind_ok, ite_eq_right (by decide)]
  unfold processor.process_instruction
  rw [lift, bind_ok, clear, bind_ok, height.1, bind_ok, hGate, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_eq_right hEnough, hDisp]

/-- Witness-only `AS2D` dispatch through `processor.process_instruction`. -/
theorem process_instruction_as2d
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    {clk rent} (sys : sysvarLivenessRow clk rent)
    {p : PK} {a : Slice AI} {ix : Bytes}
    (hlen : 4 ≤ ix.val.length)
    (hMagic : classifyPoolMagic ix = .as2d)
    (hRun : pair_forest_w24.process_pair_forest_deposit_w24
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      p a ix rent () = .ok (.Ok (), ())) :
    processor.process_instruction p a ix = .ok (.Ok ()) := by
  apply process_instruction_of_dispatch height clear hlen
  obtain ⟨m, hIdx, hMVal⟩ := slice_index_to4 hlen
  have hBytes : m.val = PoolMagic24.as2d.bytes :=
    hMVal.trans (magic_bytes_of_classify hMagic (by decide))
  unfold processor.dispatch_pool_instruction_v1
  rw [hIdx, bind_ok]
  iterate 1
    rw [array_full_slice4, bind_ok, V2.Compose.Linked.Withdrawal.slice_eq_u8_iff_val_eq,
      bind_ok, hBytes, Array.to_slice, Slice.from_val, Array.make_val, ite_eq_right (by decide)]
  rw [array_full_slice4, bind_ok, V2.Compose.Linked.Withdrawal.slice_eq_u8_iff_val_eq,
    bind_ok, hBytes, Array.to_slice, Slice.from_val, Array.make_val, ite_eq_left (by decide)]
  simp only [sys.2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hRun]
  rfl

/-- Witness-only `AS2C` dispatch through `processor.process_instruction`. -/
theorem process_instruction_as2c
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    {clk rent} (sys : sysvarLivenessRow clk rent)
    {p : PK} {a : Slice AI} {ix : Bytes}
    (hlen : 4 ≤ ix.val.length)
    (hMagic : classifyPoolMagic ix = .as2c)
    (hRun : pair_forest_w24.process_pair_forest_checkpoint_w24
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      p a ix rent () = .ok (.Ok (), ())) :
    processor.process_instruction p a ix = .ok (.Ok ()) := by
  apply process_instruction_of_dispatch height clear hlen
  obtain ⟨m, hIdx, hMVal⟩ := slice_index_to4 hlen
  have hBytes : m.val = PoolMagic24.as2c.bytes :=
    hMVal.trans (magic_bytes_of_classify hMagic (by decide))
  unfold processor.dispatch_pool_instruction_v1
  rw [hIdx, bind_ok]
  iterate 2
    rw [array_full_slice4, bind_ok, V2.Compose.Linked.Withdrawal.slice_eq_u8_iff_val_eq,
      bind_ok, hBytes, Array.to_slice, Slice.from_val, Array.make_val, ite_eq_right (by decide)]
  rw [array_full_slice4, bind_ok, V2.Compose.Linked.Withdrawal.slice_eq_u8_iff_val_eq,
    bind_ok, hBytes, Array.to_slice, Slice.from_val, Array.make_val, ite_eq_left (by decide)]
  simp only [sys.2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hRun]
  rfl

/-- Witness-only `ASQ2` dispatch through `processor.process_instruction`. -/
theorem process_instruction_asq2
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    {clk rent} (sys : sysvarLivenessRow clk rent)
    {p : PK} {a : Slice AI} {ix : Bytes}
    (hlen : 4 ≤ ix.val.length)
    (hMagic : classifyPoolMagic ix = .asq2)
    (hRun : pair_forest_w24.process_pair_forest_terminal_w24
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      p a ix clk.slot rent () = .ok (.Ok (), ())) :
    processor.process_instruction p a ix = .ok (.Ok ()) := by
  apply process_instruction_of_dispatch height clear hlen
  obtain ⟨m, hIdx, hMVal⟩ := slice_index_to4 hlen
  have hBytes : m.val = PoolMagic24.asq2.bytes :=
    hMVal.trans (magic_bytes_of_classify hMagic (by decide))
  unfold processor.dispatch_pool_instruction_v1
  rw [hIdx, bind_ok]
  iterate 3
    rw [array_full_slice4, bind_ok, V2.Compose.Linked.Withdrawal.slice_eq_u8_iff_val_eq,
      bind_ok, hBytes, Array.to_slice, Slice.from_val, Array.make_val, ite_eq_right (by decide)]
  rw [array_full_slice4, bind_ok, V2.Compose.Linked.Withdrawal.slice_eq_u8_iff_val_eq,
    bind_ok, hBytes, Array.to_slice, Slice.from_val, Array.make_val, ite_eq_left (by decide)]
  simp only [sys.1, sys.2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hRun]
  rfl

/-! ## 2. Derived Legacy SPL `processAtPhysicalW24` on Real PIN-5 Step 3 (ZERO `hPres`) -/

/-- Pure byte check: `before_vault`, `midVault`, and `after_vault` share identical SPL Token
custody metadata (`mint`, `authority`, `delegate`, `is_native`, `delegated_amount`, `close_authority`)
and all three satisfy `LiveTokenState24` (`length = 165`, `state = Initialized = 1`). -/
theorem step3_vault_custody_bytes_match :
    (before_vault.val.take 64 ++ (before_vault.val.drop 72).take 36 ++ before_vault.val.drop 109 =
      Step3.midVault.val.take 64 ++ (Step3.midVault.val.drop 72).take 36 ++ Step3.midVault.val.drop 109) ∧
    (before_vault.val.take 64 ++ (before_vault.val.drop 72).take 36 ++ before_vault.val.drop 109 =
      after_vault.val.take 64 ++ (after_vault.val.drop 72).take 36 ++ after_vault.val.drop 109) ∧
    before_vault.val.length = 165 ∧ before_vault.val[108]? = some 1#u8 ∧
    Step3.midVault.val.length = 165 ∧ Step3.midVault.val[108]? = some 1#u8 ∧
    after_vault.val.length = 165 ∧ after_vault.val[108]? = some 1#u8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete Step 3 SPL vault specification (`sv.vaultKey = keyAt s 12`, `sv.authorityKey = keyAt s 14`). -/
def step3SplSpec (s : PoolPubkeyBytesRow) : SplVaultSpec24 where
  masterKey := keyAt s 0
  vaultKey := keyAt s 12
  authorityKey := keyAt s 14
  mintKey := keyAt s 11
  decimals := 6#u8
  hDecHi := by decide

/-- Concrete Step 3 `VaultCustodySpec` (parametrized by an incinerator key distinct from `keyAt s 14`). -/
def step3CustodySpec (s : PoolPubkeyBytesRow) (incinerator : PK) :
    VaultCustodySpec (pk s program) :=
  .spl (pk s pk_token) (keyAt s 6) incinerator (step3SplSpec s) (copyAt s 12)

/-- Static validity `SplVaultSpecValid24` of `step3SplSpec s` for any `incinerator ≠ keyAt s 14`. -/
theorem step3SplSpec_valid (s : PoolPubkeyBytesRow) {incinerator : PK}
    (hInc : keyAt s 14 ≠ incinerator) :
    (step3CustodySpec s incinerator).valid :=
  ⟨unique s (by decide), unique s (by decide), (injective s).ne (by decide), hInc⟩

/-- Initial Step 3 physical state `initial s` satisfies `SplMintDecimalsAt24` unconditionally. -/
theorem step3_initial_mint_decimals (s : PoolPubkeyBytesRow) :
    SplMintDecimalsAt24 (pk s pk_token) (step3SplSpec s) (copyAt s 12) (initial s) := by
  have h11 : initial s (keyAt s 11) = copyAt s 11 := lookup s 11
  refine ⟨⟨pk_mint, rfl, mk s pk_mint⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [step3SplSpec]; rw [h11]; rfl
  · dsimp only [step3SplSpec]; rw [h11]; rfl
  · dsimp only [step3SplSpec]; rw [h11]; rfl
  · dsimp only [step3SplSpec]; rw [h11]; rfl

/-- Initial Step 3 physical state `initial s` satisfies `SplVaultShape24 ∧ SplMintDecimalsAt24`
unconditionally. -/
theorem step3_initial_shape (s : PoolPubkeyBytesRow) (incinerator : PK) :
    (step3CustodySpec s incinerator).invariant (initial s) := by
  dsimp only [step3CustodySpec, VaultCustodySpec.invariant]
  refine ⟨?_, step3_initial_mint_decimals s⟩
  dsimp only [SplVaultShape24, step3SplSpec]
  have h12 : initial s (keyAt s 12) = copyAt s 12 := lookup s 12
  have h14 : initial s (keyAt s 14) = copyAt s 14 := lookup s 14
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h12]; rfl
  · rw [h12]
  · rw [h12]
    exact ⟨step3_vault_custody_bytes_match.2.2.1, Or.inl step3_vault_custody_bytes_match.2.2.2.1⟩
  · rw [h14]
    exact ⟨Or.inl rfl, fun hTok => False.elim ((unique s (by decide)) hTok)⟩

/-- Concrete Step 3 witness satisfies the 23 Dec adopted `NonPoolNoPoolOwnedForgeRow24` across
marker preparation (`initial s → prepared s`): only slots `4` (48 zero bytes) and `5` (system-owned
payer) change. -/
theorem step3_noForge_prep (s : PoolPubkeyBytesRow) :
    NonPoolNoPoolOwnedForgeRow24 (pk s program) (initial s) (physical s (prepared s)) := by
  intro k hPre hPost
  by_cases hIn : ∃ i : Slot, keyAt s i = k
  · obtain ⟨i, rfl⟩ := hIn
    rw [lookup s i] at hPre
    rw [onSlot s (prepared s) i] at hPost ⊢
    by_cases h4 : i = 4
    · subst h4
      intro b hb
      unfold prepared at hb
      simp only [↓reduceIte] at hb
      change b ∈ (alloc.slice.Slice.into_vec (zeroData 48#usize)).val at hb
      have hV : (alloc.slice.Slice.into_vec (zeroData 48#usize)).val = (zeroData 48#usize).val := rfl
      rw [hV] at hb
      simpa [zeroData, Array.repeat] using hb
    · by_cases h5 : i = 5
      · subst h5
        unfold prepared at hPost
        simp only [h4, ↓reduceIte] at hPost
        exact False.elim (hPre hPost)
      · unfold prepared at hPost
        simp only [h4, h5, ↓reduceIte] at hPost
        exact False.elim (hPre hPost)
  · have hEq : physical s (prepared s) k = initial s k := by
      simp [initial, physical, Function.extend, hIn]
    rw [hEq] at hPost
    exact False.elim (hPre hPost)

/-- Concrete Step 3 witness satisfies `NonPoolNoPoolOwnedForgeRow24` across the withdrawal SPL leg
(`prepared s → middle s`): only slots `12` and `13` (SPL Token owned, `≠ program`) change. -/
theorem step3_noForge_mid (s : PoolPubkeyBytesRow) :
    NonPoolNoPoolOwnedForgeRow24 (pk s program)
      (physical s (prepared s)) (physical s (middle s)) := by
  intro k hPre hPost
  by_cases hIn : ∃ i : Slot, keyAt s i = k
  · obtain ⟨i, rfl⟩ := hIn
    rw [onSlot s (prepared s) i] at hPre
    rw [onSlot s (middle s) i] at hPost
    by_cases h12 : i = 12
    · subst h12
      unfold middle at hPost; simp only [↓reduceIte] at hPost
      exact False.elim ((unique s (by decide)) hPost)
    · by_cases h13 : i = 13
      · subst h13
        unfold middle at hPost; simp only [h12, ↓reduceIte] at hPost
        exact False.elim ((unique s (by decide)) hPost)
      · unfold middle at hPost; simp only [h12, h13, ↓reduceIte] at hPost
        exact False.elim (hPre hPost)
  · have hEq : physical s (middle s) k = physical s (prepared s) k := by
      simp [physical, Function.extend, hIn]
    rw [hEq] at hPost
    exact False.elim (hPre hPost)

/-- Concrete Step 3 witness satisfies `NonPoolNoPoolOwnedForgeRow24` across the fee SPL leg
(`middle s → paidOut s`): only slots `12` and `16` (SPL Token owned, `≠ program`) change. -/
theorem step3_noForge_paidOut (s : PoolPubkeyBytesRow) :
    NonPoolNoPoolOwnedForgeRow24 (pk s program)
      (physical s (middle s)) (physical s (paidOut s)) := by
  intro k hPre hPost
  by_cases hIn : ∃ i : Slot, keyAt s i = k
  · obtain ⟨i, rfl⟩ := hIn
    rw [onSlot s (middle s) i] at hPre
    rw [onSlot s (paidOut s) i] at hPost
    by_cases h12 : i = 12
    · subst h12
      unfold paidOut at hPost; simp only [↓reduceIte] at hPost
      exact False.elim ((unique s (by decide)) hPost)
    · by_cases h16 : i = 16
      · subst h16
        unfold paidOut at hPost; simp only [h12, ↓reduceIte] at hPost
        exact False.elim ((unique s (by decide)) hPost)
      · unfold paidOut at hPost; simp only [h12, h16, ↓reduceIte] at hPost
        exact False.elim (hPre hPost)
  · have hEq : physical s (paidOut s) k = physical s (middle s) k := by
      simp [physical, Function.extend, hIn]
    rw [hEq] at hPost
    exact False.elim (hPre hPost)

/-- Concrete Step 3 witness satisfies `NonPoolSplMintDecimalsRow24` across `prepared s → middle s`
(mint slot `11` is untouched). -/
theorem step3_mintDec_mid (s : PoolPubkeyBytesRow) :
    NonPoolSplMintDecimalsRow24 (pk s pk_token) (step3SplSpec s)
      (physical s (prepared s)) (physical s (middle s)) := by
  intro hO hL hI hD
  have h11 : physical s (middle s) (step3SplSpec s).mintKey =
      physical s (prepared s) (step3SplSpec s).mintKey := by
    dsimp only [step3SplSpec]
    rw [onSlot s (middle s) 11, onSlot s (prepared s) 11]
    rfl
  rw [h11]; exact ⟨hO, hL, hI, hD⟩

/-- Concrete Step 3 witness satisfies `NonPoolSplMintDecimalsRow24` across `middle s → paidOut s`
(mint slot `11` is untouched). -/
theorem step3_mintDec_paidOut (s : PoolPubkeyBytesRow) :
    NonPoolSplMintDecimalsRow24 (pk s pk_token) (step3SplSpec s)
      (physical s (middle s)) (physical s (paidOut s)) := by
  intro hO hL hI hD
  have h11 : physical s (paidOut s) (step3SplSpec s).mintKey =
      physical s (middle s) (step3SplSpec s).mintKey := by
    dsimp only [step3SplSpec]
    rw [onSlot s (paidOut s) 11, onSlot s (middle s) 11]
    rfl
  rw [h11]; exact ⟨hO, hL, hI, hD⟩

private theorem step3_spl_r2_prep (s : PoolPubkeyBytesRow) :
    SplR2_TokenCpiOwnerWrite24 (pk s program) (pk s pk_token) (keyAt s 6)
      (initial s) (physical s (prepared s)) := by
  intro _ _
  refine ⟨?_, ?_⟩
  · intro k hOwn
    by_cases hIn : ∃ i : Slot, keyAt s i = k
    · obtain ⟨i, rfl⟩ := hIn
      rw [lookup s i] at hOwn
      rw [onSlot s (prepared s) i, lookup s i]
      have hNe4 : i ≠ 4 := fun h => by subst h; exact (unique s (by decide)) hOwn
      have hNe5 : i ≠ 5 := fun h => by subst h; exact (unique s (by decide)) hOwn
      unfold prepared
      simp [hNe4, hNe5, hOwn]
    · have hEq : physical s (prepared s) k = initial s k := by
        simp [initial, physical, Function.extend, hIn]
      rw [hEq]; exact ⟨hOwn, rfl⟩
  · intro k hSafe
    by_cases hIn : ∃ i : Slot, keyAt s i = k
    · obtain ⟨i, rfl⟩ := hIn
      rw [lookup s i] at hSafe
      rw [onSlot s (prepared s) i]
      by_cases h4 : i = 4
      · subst h4
        refine ⟨Or.inr (Or.inl rfl), fun hTok => False.elim ((unique s (by decide)) hTok)⟩
      · by_cases h5 : i = 5
        · subst h5
          refine ⟨Or.inl rfl, fun hTok => False.elim ((unique s (by decide)) hTok)⟩
        · unfold prepared
          simp [h4, h5, hSafe]
    · have hEq : physical s (prepared s) k = initial s k := by
        simp [initial, physical, Function.extend, hIn]
      rw [hEq]; exact hSafe

private theorem step3_spl_r3_first (s : PoolPubkeyBytesRow) (a : Slice AI) :
    SplR3_TokenProgramPoolCpi24 (pk s program) (pk s pk_token) (keyAt s 6)
      (step3SplSpec s) (copyAt s 12) true a (physical s (prepared s)) (physical s (middle s)) where
  preservesShape := fun _ => by
    dsimp only [SplVaultShape24, step3SplSpec]
    have h12 : physical s (middle s) (keyAt s 12) = tokenCopy s 2039280#u64 Step3.midVault :=
      onSlot s (middle s) 12
    have h14 : physical s (middle s) (keyAt s 14) = copyAt s 14 := by
      rw [onSlot s (middle s) 14]; rfl
    refine ⟨by rw [h12]; rfl, by rw [h12]; exact step3_vault_custody_bytes_match.1.symm, ?_, ?_⟩
    · rw [h12]
      exact ⟨step3_vault_custody_bytes_match.2.2.2.2.1,
        Or.inl step3_vault_custody_bytes_match.2.2.2.2.2.1⟩
    · rw [h14]
      exact ⟨Or.inl rfl, fun hTok => False.elim ((unique s (by decide)) hTok)⟩
  unsignedNonDebiting := fun h => Bool.noConfusion h

private theorem step3_spl_r3_second (s : PoolPubkeyBytesRow) (a : Slice AI) :
    SplR3_TokenProgramPoolCpi24 (pk s program) (pk s pk_token) (keyAt s 6)
      (step3SplSpec s) (copyAt s 12) true a (physical s (middle s)) (physical s (paidOut s)) where
  preservesShape := fun _ => by
    dsimp only [SplVaultShape24, step3SplSpec]
    have h12 : physical s (paidOut s) (keyAt s 12) = tokenCopy s 2039280#u64 after_vault :=
      onSlot s (paidOut s) 12
    have h14 : physical s (paidOut s) (keyAt s 14) = copyAt s 14 := by
      rw [onSlot s (paidOut s) 14]; rfl
    refine ⟨by rw [h12]; rfl, by rw [h12]; exact step3_vault_custody_bytes_match.2.1.symm, ?_, ?_⟩
    · rw [h12]
      exact ⟨step3_vault_custody_bytes_match.2.2.2.2.2.2.1,
        Or.inl step3_vault_custody_bytes_match.2.2.2.2.2.2.2⟩
    · rw [h14]
      exact ⟨Or.inl rfl, fun hTok => False.elim ((unique s (by decide)) hTok)⟩
  unsignedNonDebiting := fun h => Bool.noConfusion h

/-- Construct `TerminalVerifierCpiInfos24` on Step 3 directly from `CpiWitness s h`, binding
`verInfos` to the actual 8-element slice `passed s h` (`slots 10, 0, 1, 2, 7, 8, 17, 9`). -/
private theorem step3_verifier_cpi_infos {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    (s : PoolPubkeyBytesRow) (h : Handles cb cl) (w : CpiWitness s h) :
    TerminalVerifierCpiInfos24 (inputs s h) request.to_slice (layout s) response.to_slice
      (passed s h) := by
  obtain ⟨b10, c10⟩ := w.clone 10 (by decide)
  obtain ⟨b0, c0⟩ := w.clone 0 (by decide)
  obtain ⟨b1, c1⟩ := w.clone 1 (by decide)
  obtain ⟨b2, c2⟩ := w.clone 2 (by decide)
  obtain ⟨b7, c7⟩ := w.clone 7 (by decide)
  obtain ⟨b8, c8⟩ := w.clone 8 (by decide)
  obtain ⟨b17, c17⟩ := w.clone 17 (by decide)
  obtain ⟨b9, c9⟩ := w.clone 9 (by decide)
  refine ⟨info s h 0, info s h 1, info s h 2, info s h 7, info s h 8, info s h 9, info s h 10,
    info s h 17, readMeta s 10, readMeta s 0, readMeta s 1, readMeta s 2, readMeta s 7,
    readMeta s 8, readMeta s 17, _,
    (info s h 10, b10), (info s h 0, b0), (info s h 1, b1), (info s h 2, b2),
    (info s h 7, b7), (info s h 8, b8), (info s h 17, b17), (info s h 9, b9),
    keyAt s 9, responseVec,
    position s h 0 _ rfl, position s h 1 _ rfl, position s h 2 _ rfl, position s h 7 _ rfl,
    position s h 8 _ (by
      change (Usize.wrapping_add 7#usize 1#usize).val = 8
      exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)),
    position s h 9 _ rfl, position s h 10 _ rfl, position s h 17 _ rfl,
    w.readonly 10 (by decide), w.readonly 0 (by decide), w.readonly 1 (by decide),
    w.readonly 2 (by decide), w.readonly 7 (by decide), w.readonly 8 (by decide),
    w.readonly 17 (by decide),
    vector _, c10, c0, c1, c2, c7, c8, c17, c9, rfl, w.call, deref _⟩

/-- **Step 3 Non-Vacuity Witness Satisfies Adopted `Asq2VerifierCpiRow24` (23 Dec 2026)**:
proves that the real `V2-PIN-5` Step 3 withdrawal capture (`48502802` / `72256713`) satisfies
the 23 Dec 2026 adopted `Asq2VerifierCpiRow24`, including `Forwarded`, return-data program-ID
attribution (`verifier.key = vpk = keyAt s 9`), and cross-crate lane-borrow agreement
`ForwardedLaneBorrowAgree24` between Pool `a[2]` (`o.lane`) and Verifier `accounts[3]` (`vLane`). -/
theorem step3_asq2_verifier_cpi {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    (s : PoolPubkeyBytesRow) (h : Handles cb cl)
    (hBorrow : PoolBorrowCarried24 cb rb)
    (o : Operations s h) (run : adapter s h)
    (vLane : ∃ r back, _root_.solana_account_info.AccountInfo.try_borrow_data (readonlyInfo s h 2) =
      .ok (.Ok r, back) ∧ core.cell.Ref.Insts.CoreOpsDerefDeref.deref r = .ok data2.to_slice) :
    Asq2VerifierCpiRow24 (inputs s h) (layout s) request.to_slice response.to_slice := by
  intro ix infos vpk retVec hCall hInv _
  obtain ⟨b10, c10⟩ := o.cpi.clone 10 (by decide)
  obtain ⟨b0, c0⟩ := o.cpi.clone 0 (by decide)
  obtain ⟨b1, c1⟩ := o.cpi.clone 1 (by decide)
  obtain ⟨b2, c2⟩ := o.cpi.clone 2 (by decide)
  obtain ⟨b7, c7⟩ := o.cpi.clone 7 (by decide)
  obtain ⟨b8, c8⟩ := o.cpi.clone 8 (by decide)
  obtain ⟨b17, c17⟩ := o.cpi.clone 17 (by decide)
  obtain ⟨b9, c9⟩ := o.cpi.clone 9 (by decide)
  have hCall0 : TerminalVerifierCpiCall24 (inputs s h) request.to_slice (layout s)
      { program_id := (info s h 9).key
        accounts := alloc.slice.Slice.into_vec
          (Array.to_slice (Array.make 7#usize
            [readMeta s 10, readMeta s 0, readMeta s 1, readMeta s 2,
             readMeta s 7, readMeta s 8, readMeta s 17]))
        data := alloc.slice.Slice.into_vec request.to_slice }
      (passed s h) :=
    ⟨info s h 0, info s h 1, info s h 2, info s h 7, info s h 8, info s h 9, info s h 10,
      info s h 17, readMeta s 10, readMeta s 0, readMeta s 1, readMeta s 2, readMeta s 7,
      readMeta s 8, readMeta s 17, _,
      (info s h 10, b10), (info s h 0, b0), (info s h 1, b1), (info s h 2, b2),
      (info s h 7, b7), (info s h 8, b8), (info s h 17, b17), (info s h 9, b9),
      position s h 0 _ rfl, position s h 1 _ rfl, position s h 2 _ rfl, position s h 7 _ rfl,
      position s h 8 _ (by
        change (Usize.wrapping_add 7#usize 1#usize).val = 8
        exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)),
      position s h 9 _ rfl, position s h 10 _ rfl, position s h 17 _ rfl,
      o.cpi.readonly 10 (by decide), o.cpi.readonly 0 (by decide), o.cpi.readonly 1 (by decide),
      o.cpi.readonly 2 (by decide), o.cpi.readonly 7 (by decide), o.cpi.readonly 8 (by decide),
      o.cpi.readonly 17 (by decide),
      vector _, c10, c0, c1, c2, c7, c8, c17, c9, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := terminalVerifierCpiCall24_unique hCall hCall0
  have hInvEq := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective (o.cpi.call.symm.trans hInv)))
  have hVpk : (info s h 9).key = vpk := (Prod.mk.inj hInvEq).1
  have hLaneAgree : ForwardedLaneBorrowAgree24 (inputs s h) (forwarded s h) := by
    intro l2 ai3 vV bV sV vP bP sP hl2 hai3 hBorV hDerV hBorP hDerP
    cases Result.ok_injective ((position s h 2 _ rfl).symm.trans hl2)
    cases Result.ok_injective
      ((show Slice.index_usize (forwarded s h) 3#usize = .ok (readonlyInfo s h 2) from rfl).symm.trans hai3)
    obtain ⟨rV, backV, hBV, hDV⟩ := vLane
    cases Prod.mk.inj (Result.ok_injective (hBV.symm.trans hBorV)) with
    | intro hOkV _ =>
      cases core.result.Result.Ok.inj hOkV
      have hsV : sV = data2.to_slice := Result.ok_injective (hDerV.symm.trans hDV)
      have hsP : sP = data2.to_slice := by
        have sameBytes := (hBorrow.2.1 vP sP hDerP).trans (hBorrow.1 (info s h 2) vP bP hBorP)
        change sP = cb (h.data 2) at sameBytes
        rw [h.bytesAt] at sameBytes
        exact sameBytes
      exact hsV.trans hsP.symm
  refine ⟨info s h 9, forwarded s h, responseVec,
    position s h 9 _ rfl, hVpk, projection s h, hLaneAgree, run, ?_, deref _⟩
  rw [responseVec, deref]
  exact o.verifier

/-- Construct `SplTerminalW24Link24` on Step 3 directly from `Checks`, `SPL-R2`,
`UnseededWritableFrameRow24` on `markerInfos` and actual `verInfos = passed s h`, `SPL-R3`,
the 23 Dec adopted `Asq2VerifierCpiRow24`, and `TerminalWritesAt` (zero assumed `hPres`,
zero bare vault-equality conjunct). -/
private theorem step3_spl_link {cb : PoolCellBytes24} {cl : PoolCellLamports24} {clk rent t}
    (s : PoolPubkeyBytesRow) (h : Handles cb cl)
    (x : Checks (pk s program) (inputs s h) clk rent (keys s))
    (lay : x.layout = layout s)
    (oCpi : CpiWitness s h)
    (tag : TaggedReturn (inputs s h) request.to_slice x.layout response.to_slice)
    (forward : Asq2VerifierCpiRow24 (inputs s h) x.layout request.to_slice response.to_slice)
    (first : Leg (pk s program) x.m ⟨(keys s).vault, false⟩
      (physical s (prepared s)) (physical s (middle s)) (withdrawal (keys s)).withdrawal)
    (second : Leg (pk s program) x.m ⟨(keys s).vault, false⟩
      (physical s (middle s)) (physical s (paidOut s)) (withdrawal (keys s)).fee)
    (final : TerminalWritesAt (pk s program) ⟨(keys s).vault, false⟩ (inputs s h) x.layout
      x.lane.tree.root V2.Compose.Step3.Pool.next_root 2#u64 laneImage serialBytes (physical s (paidOut s)) t) :
    SplTerminalW24Link24 (pk s program) (pk s pk_token) (keyAt s 6) (step3SplSpec s)
      (copyAt s 12) (initial s) t (inputs s h) instruction rent (.spend (withdrawal (keys s))) := by
  rintro n req hints b0 b1 b2 b3 payment master lane native wd amount hasFee layout' m mark'
    payer system main fee serial encoded len ret image root idx
    ⟨hn, hreq, hh, h0, h1, h2, h3, hpay, hin, hw, ha, hf, hnat, hl', hm, hmark, hpayer, hsys,
      hp, hs, he, hprep, cpi, verified, _, _⟩
  cases Result.ok_injective (terminal_request_24_bytes_eq.symm.trans hn)
  cases Result.ok_injective (prefix429.symm.trans hreq)
  cases Result.ok_injective (suffix4.symm.trans hh)
  cases Result.ok_injective ((show Slice.index_usize bumps 0#usize = .ok 255#u8 from by
    simp [bumps, Slice.index_usize]).symm.trans h0)
  cases Result.ok_injective ((show Slice.index_usize bumps 1#usize = .ok 0#u8 from by
    simp [bumps, Slice.index_usize]).symm.trans h1)
  cases Result.ok_injective ((show Slice.index_usize bumps 2#usize = .ok 254#u8 from by
    simp [bumps, Slice.index_usize]).symm.trans h2)
  cases Result.ok_injective ((show Slice.index_usize bumps 3#usize = .ok 253#u8 from by
    simp [bumps, Slice.index_usize]).symm.trans h3)
  cases core.result.Result.Ok.inj (Result.ok_injective (x.decoded.symm.trans hpay))
  cases core.result.Result.Ok.inj (Result.ok_injective (x.inputs.symm.trans hin))
  cases Result.ok_injective (x.wd.symm.trans hw)
  cases Result.ok_injective (x.fee.symm.trans ha)
  cases core.result.Result.Ok.inj (Result.ok_injective (fee_hints.symm.trans hf))
  cases Result.ok_injective (x.splOnly.symm.trans hnat)
  cases core.result.Result.Ok.inj (Result.ok_injective (x.layoutOk.symm.trans hl'))
  cases Result.ok_injective (x.masterAt.symm.trans hm)
  cases core.result.Result.Ok.inj (Result.ok_injective (x.planned.symm.trans hp))
  cases Result.ok_injective (x.serial.symm.trans hs)
  cases Result.ok_injective (serial_encoding.symm.trans he)
  cases terminalVerifierCpiReturn24_unique tag.cpi cpi
  cases core.result.Result.Ok.inj (Result.ok_injective (x.verified.symm.trans verified))
  have hM0 : x.m = info s h 0 := Result.ok_injective (x.masterAt.symm.trans (position s h 0 _ rfl))
  have hMk4 : mark' = info s h 4 := by
    rw [lay] at hmark; exact Result.ok_injective (hmark.symm.trans (position s h 4 _ rfl))
  have hPy5 : payer = info s h 5 := by
    rw [lay] at hpayer; exact Result.ok_injective (hpayer.symm.trans (position s h 5 _ rfl))
  have hSy6 : system = info s h 6 := by
    rw [lay] at hsys; exact Result.ok_injective (hsys.symm.trans (position s h 6 _ rfl))
  let markerInfos := Array.to_slice (Array.make 4#usize [payer, mark', x.m, system])
  have hMarkerFrame : UnseededWritableFrameRow24 markerInfos (initial s) (physical s (prepared s)) := by
    intro k hNotWr
    have hNe4 : k ≠ keyAt s 4 := by
      intro hk4
      have hMem4 : info s h 4 ∈ markerInfos.val := by
        simp [markerInfos, hMk4, Array.val_to_slice, Array.make_val]
      have hF : (info s h 4).is_writable = false := hNotWr (info s h 4) hMem4 hk4.symm
      change writable 4 = false at hF
      exact Bool.noConfusion hF
    have hNe5 : k ≠ keyAt s 5 := by
      intro hk5
      have hMem5 : info s h 5 ∈ markerInfos.val := by
        simp [markerInfos, hPy5, Array.val_to_slice, Array.make_val]
      have hF : (info s h 5).is_writable = false := hNotWr (info s h 5) hMem5 hk5.symm
      change writable 5 = false at hF
      exact Bool.noConfusion hF
    by_cases hIn : ∃ i : Slot, keyAt s i = k
    · obtain ⟨i, rfl⟩ := hIn
      have hi4 : i ≠ 4 := fun h => hNe4 (congrArg (keyAt s) h)
      have hi5 : i ≠ 5 := fun h => hNe5 (congrArg (keyAt s) h)
      rw [onSlot s (prepared s) i, lookup s i]
      unfold prepared; simp [hi4, hi5]
    · simp [initial, physical, Function.extend, hIn]
  have hMarkerNoVault : ∀ ai ∈ markerInfos.val, ai.key = (step3SplSpec s).vaultKey → ai.is_writable = false := by
    intro ai hMem hKey
    simp only [markerInfos, hPy5, hMk4, hM0, hSy6, Array.val_to_slice, Array.make_val,
      List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact False.elim ((injective s).ne (by decide : (5 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (4 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (0 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (6 : Slot) ≠ 12) hKey)
  have hVerInfos : TerminalVerifierCpiInfos24 (inputs s h) request.to_slice x.layout
      response.to_slice (passed s h) := by
    rw [lay]; exact step3_verifier_cpi_infos s h oCpi
  have hVerFrame : UnseededWritableFrameRow24 (passed s h)
      (physical s (prepared s)) (physical s (prepared s)) := fun _ _ => rfl
  have hVerNoVault : ∀ ai ∈ (passed s h).val, ai.key = (step3SplSpec s).vaultKey → ai.is_writable = false := by
    intro ai hMem hKey
    simp only [passed, Array.val_to_slice, Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((injective s).ne (by decide : (10 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (0 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (1 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (2 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (7 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (8 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (17 : Slot) ≠ 12) hKey)
    · exact False.elim ((injective s).ne (by decide : (9 : Slot) ≠ 12) hKey)
  have hVerNoAuth : ∀ ai ∈ (passed s h).val, ai.key = (step3SplSpec s).authorityKey → ai.is_writable = false := by
    intro ai hMem hKey
    simp only [passed, Array.val_to_slice, Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((injective s).ne (by decide : (10 : Slot) ≠ 14) hKey)
    · exact False.elim ((injective s).ne (by decide : (0 : Slot) ≠ 14) hKey)
    · exact False.elim ((injective s).ne (by decide : (1 : Slot) ≠ 14) hKey)
    · exact False.elim ((injective s).ne (by decide : (2 : Slot) ≠ 14) hKey)
    · exact False.elim ((injective s).ne (by decide : (7 : Slot) ≠ 14) hKey)
    · exact False.elim ((injective s).ne (by decide : (8 : Slot) ≠ 14) hKey)
    · exact False.elim ((injective s).ne (by decide : (17 : Slot) ≠ 14) hKey)
    · exact False.elim ((injective s).ne (by decide : (9 : Slot) ≠ 14) hKey)
  exact ⟨by rw [x.masterKey]; rfl, forward,
    physical s (prepared s), passed s h, physical s (prepared s), physical s (middle s),
    physical s (paidOut s), (frames s).1, step3_noForge_prep s, step3_spl_r2_prep s,
    hMarkerFrame, hMarkerNoVault, hVerInfos, hVerFrame, hVerNoVault, hVerNoAuth,
    (fun hO hL hI hD => ⟨hO, hL, hI, hD⟩),
    ⟨first, step3_spl_r3_first s (inputs s h), step3_noForge_mid s, step3_mintDec_mid s⟩,
    ⟨second, step3_spl_r3_second s (inputs s h), step3_noForge_paidOut s, step3_mintDec_paidOut s⟩,
    final⟩

/-- **Inhabited legacy SPL `processAtPhysicalW24` and `PhysicalHistoryW24` on PIN-5 Step 3
with ZERO assumed `hPres`**: derives `SplVaultShape24` preservation directly from `SPL-R2`,
`UnseededWritableFrameRow24`, and `SPL-R3` on `before_vault → midVault → after_vault`, and
constructs the single concrete post-state `t` from the real PIN-5 Step 3 capture. -/
theorem inhabited_spl_processAtPhysicalW24_step3
    {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb clk rent}
    (s : PoolPubkeyBytesRow) (h : Handles cb cl)
    {incinerator : PK} (hInc : keyAt s 14 ≠ incinerator)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (x : Checks (pk s program) (inputs s h) clk rent (keys s))
    (lay : x.layout = layout s) (len : x.len = some 48#usize)
    (run : adapter s h) (o : Operations s h)
    (vLane : ∃ r back, _root_.solana_account_info.AccountInfo.try_borrow_data (readonlyInfo s h 2) =
      .ok (.Ok r, back) ∧ core.cell.Ref.Insts.CoreOpsDerefDeref.deref r = .ok data2.to_slice) :
    ∃ t,
      Asq2VerifierCpiRow24 (inputs s h) (layout s) request.to_slice response.to_slice ∧
      processor.process_instruction (pk s program) (inputs s h) instruction = .ok (.Ok ()) ∧
      processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
        cb cl (initial s) t (.spend (withdrawal (keys s))) ∧
      PhysicalHistoryW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
        cb cl (initial s) t [.spend (withdrawal (keys s))] ∧
      (step3CustodySpec s incinerator).invariant t ∧
      AcceptedW24 (pk s program) (withdrawal (keys s)) ∧
      cash ⟨(keys s).vault, false⟩ (initial s) = 970000 ∧
      cash ⟨(keys s).vault, false⟩ (physical s (middle s)) = 720000 ∧
      cash ⟨(keys s).vault, false⟩ t = 683000 := by
  have tag := tagged s h o.cpi
  have hCpiRow0 := step3_asq2_verifier_cpi s h sdk.borrowCarried o run vLane
  have fwd : Asq2VerifierCpiRow24 (inputs s h) x.layout request.to_slice response.to_slice := by
    rw [lay]; exact hCpiRow0
  have pp := parts s h o.spl.copies
  rw [← lay] at tag
  have mm := Result.ok_injective (x.masterAt.symm.trans (position s h 0 _ rfl))
  have marker := x.markerAt
  rw [lay] at marker
  have mk4 := Result.ok_injective (marker.symm.trans (position s h 4 _ rfl))
  have tr := transfers s h sdk.pubkeyEq o.spl
  rw [← mm] at tr
  have start : x.layout.token_start = 11#usize := by rw [lay]; rfl
  rw [← start] at pp
  have lLen := lengthAt s h sdk.borrowCarried 2 o.lane
  have pLen := lengthAt s h sdk.borrowCarried 3 o.page
  have size {n : Usize} (b : Array U8 n) : b.to_slice.len = n := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val]
    change b.to_slice.val.length = _
    rw [Array.val_to_slice, b.property]
  rw [show contents 2 = data2.to_slice from rfl, size] at lLen
  rw [show contents 3 = data3.to_slice from rfl, size] at pLen
  have keep : physical s (prepared s) (keys s).vault = initial s (keys s).vault :=
    (onSlot s (prepared s) 12).trans (lookup s 12).symm
  obtain ⟨atom, left, right⟩ := frames s
  have lane : physical s (paidOut s) (info s h 2).key = copyAt s 2 := onSlot s (paidOut s) 2
  have page : physical s (paidOut s) (info s h 3).key = copyAt s 3 := onSlot s (paidOut s) 3
  have mark : physical s (paidOut s) (info s h 4).key = prepared s 4 := onSlot s (paidOut s) 4
  have ls : (physical s (paidOut s) (info s h 2).key).copied_data.val.length = 928 := by
    rw [lane]; change data2.to_slice.val.length = _; rw [Array.val_to_slice, data2.property]; rfl
  have ps : (physical s (paidOut s) (info s h 3).key).copied_data.val.length = 5184 := by
    rw [page]; change data3.to_slice.val.length = _; rw [Array.val_to_slice, data3.property]; rfl
  have neq (i j : Slot) (ne : i ≠ j) := (injective s).ne ne
  have hStart : cash ⟨(keys s).vault, false⟩ (initial s) = 970000 := by
    change balance (initial s (keys s).vault) = _
    rw [vault_start s, as_balance, observed_deltas.1]
  have hPre : cash ⟨(keys s).vault, false⟩ (physical s (prepared s)) = 970000 := by
    change balance (physical s (prepared s) (keys s).vault) = _
    rw [keep]; exact hStart
  obtain ⟨wdLeg, feeLeg, hMid, hAmount⟩ :=
    legs sdk.pubkeyEq sdk.accountClone o.recipient o.payout tr.1 tr.2 left right hPre
  have pick : terminal_page_write_24 x.layout.page (info s h 2).key x.lane.tree.root
      V2.Compose.Step3.Pool.next_root 2#u64 =
      .ok (.Ok (3#usize, appendRoot, error.PoolV1ProgramError.InvalidAccountType)) := by
    rw [show x.layout.page = .SamePage (pageHeader s) from by rw [lay]; rfl]
    exact select_append (info s h 2).key x.lane.tree.root (pageHeader s) rfl root_encoding
  have hLaneAt : Slice.index_usize (inputs s h) 2#usize = .ok (info s h 2) :=
    position s h 2 2#usize rfl
  have hPageAt : Slice.index_usize (inputs s h) 3#usize = .ok (info s h 3) :=
    position s h 3 3#usize rfl
  have calls := write_calls (layout := x.layout) (created := x.len) hLaneAt hPageAt x.markerAt pick
    lLen pLen (by rw [len]; rfl) o.lw o.rw1 o.rw2 (by rw [mk4]; exact o.mw)
  obtain ⟨t, writes, hVaultEq, _, _, _⟩ :=
    finish (v := ⟨(keys s).vault, false⟩) hLaneAt hPageAt x.markerAt pick
      (neq 12 2 (by decide)) (neq 12 3 (by decide)) (by rw [mk4]; exact neq 12 4 (by decide))
      (neq 3 2 (by decide)) (by rw [mk4]; exact neq 4 2 (by decide))
      (by rw [mk4]; exact neq 4 3 (by decide)) ls ps (by rw [mk4, mark]; rfl) (by rw [mk4, mark])
  have hTerminal := handler x sdk.pubkeyEq tag (settlement pp tr.1 tr.2) calls o.publish
  have hTop := V2.Compose.Step3.Linked.Withdrawal.dispatch clock hTerminal
  have hProc : processor.process_instruction (pk s program) (inputs s h) instruction = .ok (.Ok ()) :=
    withdrawal_entry o.height o.clear instruction_prefix.1 hTop
  have hSplLink := step3_spl_link s h x lay o.cpi tag fwd wdLeg feeLeg writes
  have hPhysStep : processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
      cb cl (initial s) t (.spend (withdrawal (keys s))) := by
    refine ⟨rfl, inputs s h, instruction, hProc, entry s h, ?_⟩
    rw [instruction_prefix.2.1]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (clock.2.symm.trans hr))
    exact hSplLink
  have hHist : PhysicalHistoryW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
      cb cl (initial s) t [.spend (withdrawal (keys s))] :=
    .poolRoot hPhysStep (.nil t)
  have hPhysCust := physical_custody_w24 sdk (step3SplSpec_valid s hInc)
    (step3_initial_shape s incinerator) hHist
  have hAcc : AcceptedW24 (pk s program) (withdrawal (keys s)) :=
    hPhysCust.authorisation _ (List.mem_singleton_self _)
  have hAfter : cash ⟨(keys s).vault, false⟩ t = 683000 := by
    change balance (t (keys s).vault) = _
    rw [hVaultEq]; exact hAmount
  exact ⟨t, hCpiRow0, hProc, hPhysStep, hHist, hPhysCust.invariant, hAcc, hStart, hMid, hAfter⟩

/-! ## 3. Necessity of Witness-Only Liveness Rows (`no_poolRoot_of_stack_diverges`) -/

/-- If `processor.runtime_stack_height_v1 = .div`, no `PhysicalHistoryW24` containing any
Pool root (`es ≠ []`) can exist. This explains why `stackHeightLivenessRow` is required
to inhabit a `processAtPhysicalW24` witness while never appearing as a soundness premise. -/
theorem no_poolRoot_of_stack_diverges {p sys cb cl s t es} {spec : VaultCustodySpec p}
    (hDiv : processor.runtime_stack_height_v1 = .div)
    (run : PhysicalHistoryW24 p sys spec cb cl s t es) : es = [] := by
  induction run with
  | nil _ => rfl
  | @poolRoot _ _ _ _ _ hStep _ _ =>
    have hW24 := processAtPhysicalW24_to_processAtW24 hStep
    obtain ⟨a, ix, hCall, _⟩ := hW24
    obtain ⟨sh, hEq, _⟩ := (process_instruction_complete_dispatch _ _ _ hCall).1
    rw [hDiv] at hEq
    exact False.elim (ok_not_div hEq.symm)
  | nonPool _ _ _ _ ih => exact ih
  | fees _ _ _ ih => exact ih
  | rollback _ _ _ ih => exact ih

/-! ## 4. Symbolic `charge24` Bounds, 3-Event `OrderedLedgerBridge`, and Native SOL State Chain -/

private theorem pathCompressPairs_length {D : Type} (compress : D → D → D) (leaf : D) :
    ∀ (d : Nat) (path : Fin d → Bool × D), (pathCompressPairs compress leaf d path).length = d
  | 0, _ => rfl
  | d + 1, path => by
    unfold pathCompressPairs
    simp [pathCompressPairs_length compress leaf d]

private theorem subtreeCompressPairs_empty_length {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    ∀ (d start : Nat), (subtreeCompressPairs compress emptyLeaf d start []).length = d
  | 0, _ => rfl
  | d + 1, start => by
    unfold subtreeCompressPairs
    simp [subtreeCompressPairs_empty_length compress emptyLeaf d]

private theorem subtreeCompressPairs_ge_length {D : Type} (compress : D → D → D) (emptyLeaf : D)
    {leaves : List D} :
    ∀ (d start : Nat), leaves.length ≤ start →
      (subtreeCompressPairs compress emptyLeaf d start leaves).length = d
  | 0, _, _ => rfl
  | d + 1, start, hGe => by
    unfold subtreeCompressPairs
    rw [ite_eq_left hGe]
    simp [subtreeCompressPairs_empty_length compress emptyLeaf d]

private theorem subtreeCompressPairs_singleton_length {D : Type} (compress : D → D → D)
    (emptyLeaf leaf : D) :
    ∀ (d : Nat), (subtreeCompressPairs compress emptyLeaf d 0 [leaf]).length ≤ d * (d + 1)
  | 0 => by simp [subtreeCompressPairs]
  | d + 1 => by
    unfold subtreeCompressPairs
    have hNotLe : ¬ ([leaf].length ≤ 0) := by simp
    rw [ite_eq_right hNotLe]
    have hRight := subtreeCompressPairs_ge_length compress emptyLeaf (leaves := [leaf]) d (0 + 2 ^ d)
      (by simp)
    have hLeft := subtreeCompressPairs_singleton_length compress emptyLeaf leaf d
    simp only [List.length_cons, List.length_append, hRight]
    nlinarith

private theorem forestCompressPairs_le_of_le_one {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (laneLeaves : Fin 8 → List D)
    (hSmall : ∀ l, laneLeaves l = [] ∨ ∃ leaf, laneLeaves l = [leaf]) :
    (forestCompressPairs compress emptyLeaf laneLeaves).length ≤ 3400 := by
  have hLane (l : Fin 8) :
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves l)).length ≤ 420 := by
    rcases hSmall l with hNil | ⟨lf, hOne⟩
    · rw [hNil, subtreeCompressPairs_empty_length]; omega
    · rw [hOne]; exact (subtreeCompressPairs_singleton_length compress emptyLeaf lf 20).trans (by decide)
  unfold forestCompressPairs
  have h0 := hLane ⟨0, by decide⟩; have h1 := hLane ⟨1, by decide⟩
  have h2 := hLane ⟨2, by decide⟩; have h3 := hLane ⟨3, by decide⟩
  have h4 := hLane ⟨4, by decide⟩; have h5 := hLane ⟨5, by decide⟩
  have h6 := hLane ⟨6, by decide⟩; have h7 := hLane ⟨7, by decide⟩
  have hFlat : ((List.finRange 8).flatMap (fun l => subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves l))).length =
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves ⟨0, by decide⟩)).length +
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves ⟨1, by decide⟩)).length +
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves ⟨2, by decide⟩)).length +
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves ⟨3, by decide⟩)).length +
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves ⟨4, by decide⟩)).length +
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves ⟨5, by decide⟩)).length +
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves ⟨6, by decide⟩)).length +
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves ⟨7, by decide⟩)).length := by
    simp [List.finRange, List.ofFn, Fin.foldr_succ, Fin.foldr_zero, Nat.add_assoc]
  rw [List.length_append, hFlat]
  simp only [List.length_cons, List.length_nil]
  omega

theorem charge24_empty (ops : HashOps24) (extW : Nat → Option SpendWitness24) :
    charge24 (ledgerQueries24 ops [] extW) = 0 := by
  unfold charge24 ledgerQueries24 seqSpendSks24 seqNotePreimages24 seqCompressInputs24
    seqPairLeafInputs24 eventLeafPairs24
  simp

theorem charge24_le_of_3event (ops : HashOps24)
    (laneId : Fin 8) (owner : Digest24) (val : Fin (2 ^ 30)) (assetId : M24) (salt : Digest24)
    (laneLeaves : Fin 8 → List Digest24)
    (hSmall : ∀ l, laneLeaves l = [] ∨ ∃ leaf, laneLeaves l = [leaf])
    (tLane : Fin 8) (pub : PublicPayment24) (extW : Nat → Option SpendWitness24) :
    charge24 (ledgerQueries24 ops
      [.deposit laneId owner val assetId salt, .checkpoint laneLeaves, .terminal tLane pub] extW) ≤
      4096 := by
  let evs : List LedgerEvent24 :=
    [.deposit laneId owner val assetId salt, .checkpoint laneLeaves, .terminal tLane pub]
  have hRange3 : List.range evs.length = [0, 1, 2] := rfl
  have hOwn : (seqSpendSks24 evs extW).length ≤ 1 := by
    unfold seqSpendSks24
    rw [hRange3]
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_append, List.length_nil, Nat.add_zero]
    cases extW 2 <;> simp
  have hNotes : (seqNotePreimages24 ops evs extW).length ≤ 4 := by
    unfold seqNotePreimages24
    rw [hRange3]
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    cases extW 2 with
    | none => simp
    | some w => cases pub.kind <;> simp
  have hNodes : (seqCompressInputs24 ops evs extW).length ≤ 3500 := by
    unfold seqCompressInputs24 eventLeafPairs24
    rw [hRange3]
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_append, List.length_nil, Nat.add_zero, Nat.zero_add]
    have hCk := forestCompressPairs_le_of_le_one ops.nodeCompress zeroDigest24 laneLeaves hSmall
    cases extW 2 with
    | none => simp only [List.length_nil, Nat.add_zero]; omega
    | some w =>
      have hP := pathCompressPairs_length ops.nodeCompress
        (pairLeafCompress24 ops w.pair.firstCommitment w.pair.secondCommitment w.pair.secondOccupied) 23
        (fun j => w.path ⟨j.val + 1, by omega⟩)
      rw [hP]; omega
  have hPairs : (seqPairLeafInputs24 ops evs extW).length ≤ 4 := by
    unfold seqPairLeafInputs24
    rw [hRange3]
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    cases extW 2 <;> cases pub.kind <;> cases pub.recipientCommitment <;> simp
  change charge24 (ledgerQueries24 ops evs extW) ≤ 4096
  unfold charge24 ledgerQueries24
  simp only [List.length_map]
  omega

theorem charge24_le_of_5event (ops : HashOps24)
    (laneId : Fin 8) (owner : Digest24) (val : Fin (2 ^ 30)) (assetId : M24) (salt : Digest24)
    (ck0 ck1 : Fin 8 → List Digest24)
    (hSmall0 : ∀ l, ck0 l = [] ∨ ∃ leaf, ck0 l = [leaf])
    (hSmall1 : ∀ l, ck1 l = [] ∨ ∃ leaf, ck1 l = [leaf])
    (tLane0 tLane1 : Fin 8) (pub0 pub1 : PublicPayment24) (extW : Nat → Option SpendWitness24) :
    charge24 (ledgerQueries24 ops
      [.deposit laneId owner val assetId salt, .checkpoint ck0,
       .terminal tLane0 pub0, .checkpoint ck1, .terminal tLane1 pub1] extW) ≤ 8192 := by
  let evs : List LedgerEvent24 :=
    [.deposit laneId owner val assetId salt, .checkpoint ck0,
     .terminal tLane0 pub0, .checkpoint ck1, .terminal tLane1 pub1]
  have hRange5 : List.range evs.length = [0, 1, 2, 3, 4] := rfl
  have hOwn : (seqSpendSks24 evs extW).length ≤ 2 := by
    unfold seqSpendSks24
    rw [hRange5]
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_append, List.length_nil, Nat.add_zero]
    cases extW 2 <;> cases extW 4 <;> simp
  have hNotes : (seqNotePreimages24 ops evs extW).length ≤ 8 := by
    unfold seqNotePreimages24
    rw [hRange5]
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    cases extW 2 <;> cases extW 4 <;> cases pub0.kind <;> cases pub1.kind <;> simp
  have hNodes : (seqCompressInputs24 ops evs extW).length ≤ 7000 := by
    unfold seqCompressInputs24 eventLeafPairs24
    rw [hRange5]
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_append, List.length_nil, Nat.add_zero, Nat.zero_add]
    have hCk0 := forestCompressPairs_le_of_le_one ops.nodeCompress zeroDigest24 ck0 hSmall0
    have hCk1 := forestCompressPairs_le_of_le_one ops.nodeCompress zeroDigest24 ck1 hSmall1
    cases extW 2 with
    | none =>
      cases extW 4 with
      | none => simp only [List.length_nil, Nat.add_zero]; omega
      | some w1 =>
        have hP1 := pathCompressPairs_length ops.nodeCompress
          (pairLeafCompress24 ops w1.pair.firstCommitment w1.pair.secondCommitment w1.pair.secondOccupied) 23
          (fun j => w1.path ⟨j.val + 1, by omega⟩)
        simp only [List.length_nil, Nat.zero_add, hP1]; omega
    | some w0 =>
      have hP0 := pathCompressPairs_length ops.nodeCompress
        (pairLeafCompress24 ops w0.pair.firstCommitment w0.pair.secondCommitment w0.pair.secondOccupied) 23
        (fun j => w0.path ⟨j.val + 1, by omega⟩)
      cases extW 4 with
      | none =>
        simp only [List.length_nil, Nat.add_zero, hP0]; omega
      | some w1 =>
        have hP1 := pathCompressPairs_length ops.nodeCompress
          (pairLeafCompress24 ops w1.pair.firstCommitment w1.pair.secondCommitment w1.pair.secondOccupied) 23
          (fun j => w1.path ⟨j.val + 1, by omega⟩)
        simp only [hP0, hP1]; omega
  have hPairs : (seqPairLeafInputs24 ops evs extW).length ≤ 8 := by
    unfold seqPairLeafInputs24
    rw [hRange5]
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    cases extW 2 <;> cases extW 4 <;> cases pub0.kind <;> cases pub0.recipientCommitment <;>
      cases pub1.kind <;> cases pub1.recipientCommitment <;> simp
  change charge24 (ledgerQueries24 ops evs extW) ≤ 8192
  unfold charge24 ledgerQueries24
  simp only [List.length_map]
  omega

private theorem subtreeAt_singleton_empty (compress : Digest24 → Digest24 → Digest24)
    (leaf : Digest24) :
    ∀ (d start : Nat), 1 ≤ start →
      subtreeAt compress zeroDigest24 d start [leaf] = emptyNode compress zeroDigest24 d
  | 0, start, hStart => by
    cases start with
    | zero => omega
    | succ n => rfl
  | d + 1, start, hStart => by
    unfold subtreeAt
    have hLen : [leaf].length ≤ start := by simpa using hStart
    exact ite_eq_left hLen

private theorem merklePathFold_left_eq_subtreeAt (compress : Digest24 → Digest24 → Digest24)
    (leaf : Digest24) :
    ∀ (d : Nat),
      merklePathFold compress leaf d (fun i => (false, emptyNode compress zeroDigest24 i.val)) =
        subtreeAt compress zeroDigest24 d 0 [leaf]
  | 0 => rfl
  | d + 1 => by
    unfold merklePathFold subtreeAt
    simp only [List.length_singleton, Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, merkleStep]
    have hPrev := merklePathFold_left_eq_subtreeAt compress leaf d
    have hRight := subtreeAt_singleton_empty compress leaf d (0 + 2 ^ d) (by simp)
    rw [hRight]
    exact congrArg (fun x => compress x (emptyNode compress zeroDigest24 d)) hPrev

private theorem empty_lane_root (compress : Digest24 → Digest24 → Digest24) (d : Nat) :
    subtreeAt compress zeroDigest24 d 0 [] = emptyNode compress zeroDigest24 d := by
  cases d with
  | zero => rfl
  | succ d => unfold subtreeAt; simp

private def singleDepositPath (ops : HashOps24) : Fin 24 → Bool × Digest24 :=
  fun i =>
    if i.val = 0 then (false, zeroDigest24)
    else (false, emptyNode ops.nodeCompress zeroDigest24 (i.val - 1))

private theorem singleDepositPath_reaches_globalRoot (ops : HashOps24) (comm : Digest24) :
    let leaf := pairLeafCompress24 ops comm zeroDigest24 false
    let laneLeaves : Fin 8 → List Digest24 := fun l => if l = 0 then [leaf] else []
    pairLeafFold24 ops false comm 24 (singleDepositPath ops) =
      forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves := by
  intro leaf laneLeaves
  rw [pairLeafFold24_succ_eq_merklePathFold]
  have hStep0 : merkleStep (fun a b => pairLeafCompress24 ops a b false) comm
      (singleDepositPath ops 0).1 (singleDepositPath ops 0).2 = leaf := by
    simp [singleDepositPath, merkleStep, leaf]
  rw [hStep0]
  have h20 :
      merklePathFold ops.nodeCompress leaf 20
        (fun i => singleDepositPath ops ⟨i.val + 1, by omega⟩) =
      subtreeAt ops.nodeCompress zeroDigest24 20 0 [leaf] := by
    have hEq : (fun i : Fin 20 => singleDepositPath ops ⟨i.val + 1, by omega⟩) =
        (fun i : Fin 20 => (false, emptyNode ops.nodeCompress zeroDigest24 i.val)) := by
      funext i; simp [singleDepositPath]
    rw [hEq]
    exact merklePathFold_left_eq_subtreeAt ops.nodeCompress leaf 20
  change merkleStep ops.nodeCompress
      (merkleStep ops.nodeCompress
        (merkleStep ops.nodeCompress
          (merklePathFold ops.nodeCompress leaf 20
            (fun i => singleDepositPath ops ⟨i.val + 1, by omega⟩))
          (singleDepositPath ops ⟨21, by decide⟩).1 (singleDepositPath ops ⟨21, by decide⟩).2)
        (singleDepositPath ops ⟨22, by decide⟩).1 (singleDepositPath ops ⟨22, by decide⟩).2)
      (singleDepositPath ops ⟨23, by decide⟩).1 (singleDepositPath ops ⟨23, by decide⟩).2 =
    forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves
  rw [h20]
  have hL0 : laneLeaves 0 = [leaf] := rfl
  have hEmpty (l : Fin 8) (hl : l ≠ 0) :
      subtreeAt ops.nodeCompress zeroDigest24 20 0 (laneLeaves l) =
        emptyNode ops.nodeCompress zeroDigest24 20 := by
    simp [laneLeaves, hl, empty_lane_root]
  unfold forestGlobalRoot forestSuperRoot
  simp only [hL0, hEmpty 1 (by decide), hEmpty 2 (by decide), hEmpty 3 (by decide),
    hEmpty 4 (by decide), hEmpty 5 (by decide), hEmpty 6 (by decide), hEmpty 7 (by decide),
    singleDepositPath, merkleStep]
  rfl

/-- **Unconditional 3-Event Chronological `OrderedLedgerBridge` Witness**:
for ANY width-24 `HashOps24`, any base-unit scale `scale`, and any `ASQ2` query `q` matching
`250` units withdrawn and `37` units fee, `[.deposit (1000 * scale), .checkpoint, .spend q]`
admits an authentic `OrderedLedgerBridge` (`1000 = 250 + 37 + 713`). -/
theorem inhabited_orderedLedgerBridge_3event (ops : HashOps24) (scale : ℕ) (q : Query)
    (hWd : paid q.withdrawal = 250 * scale) (hFee : paid q.fee = 37 * scale) :
    ∃ (events : List LedgerEvent24) (extW : Nat → Option SpendWitness24),
      OrderedLedgerBridge ops scale [.deposit (1000 * scale), .checkpoint, .spend q] events extW ∧
      totalDeposited24 events = 1000 ∧
      totalWithdrawn24 events = 250 ∧
      totalFees24 events = 37 ∧
      (¬ SeqPoseidon2Break24 ops events extW →
        spentNotes24 ops events extW ≤ createdNotes24 ops events extW ∧
        unspentValue24 ops events extW = 713) := by
  let sk : Digest24 := zeroDigest24
  let salt : Digest24 := zeroDigest24
  let assetId : M24 := 0
  let owner : Digest24 := ops.ownerKey sk
  let amt1000 : Fin (2 ^ 30) := ⟨1000, by decide⟩
  let amt250 : Fin (2 ^ 30) := ⟨250, by decide⟩
  let amt713 : Fin (2 ^ 30) := ⟨713, by decide⟩
  let amt37 : Fin (2 ^ 30) := ⟨37, by decide⟩
  let comm : Digest24 := ops.noteCommitment owner (amt1000.val : M24) assetId salt
  let leaf : Digest24 := pairLeafCompress24 ops comm zeroDigest24 false
  let laneLeaves : Fin 8 → List Digest24 := fun l => if l = 0 then [leaf] else []
  let root : Digest24 := forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves
  let changeComm : Digest24 := ops.noteCommitment owner (amt713.val : M24) assetId salt
  let pub : PublicPayment24 :=
    { kind := .withdrawal
      assetId := assetId
      anchorRoot := root
      nullifier := ops.nullifierHash sk salt
      recipientCommitment := none
      changeCommitment := changeComm
      withdrawnAmount := amt250
      feeAmount := amt37
      kindShape := ⟨rfl, by decide⟩ }
  let w : SpendWitness24 :=
    { sk := sk
      salt := salt
      inputValue := amt1000
      outputValue := amt250
      changeValue := amt713
      recipientOwner := owner
      recipientSalt := salt
      changeOwner := owner
      changeSalt := salt
      pair := ⟨comm, zeroDigest24, false, trivial⟩
      path := singleDepositPath ops }
  let events : List LedgerEvent24 :=
    [.deposit 0 owner amt1000 assetId salt, .checkpoint laneLeaves, .terminal 0 pub]
  let extW : Nat → Option SpendWitness24 := fun i => if i = 2 then some w else none
  have hRel : SpendRelation24 ops pub w :=
    { nullifierEq := rfl
      balanceEq := by show (1000 : ℕ) = 250 + 713 + 37; decide
      changeEq := rfl
      variantEq := rfl
      pairSelectedEq := rfl
      pairSiblingEq := rfl
      slotSpendable := fun h => Bool.noConfusion h
      anchorEq := singleDepositPath_reaches_globalRoot ops comm }
  have hNfList : ledgerNullifiers24 events = [pub.nullifier] := rfl
  have hDep : totalDeposited24 events = 1000 := by simp [totalDeposited24, events, amt1000]
  have hW : totalWithdrawn24 events = 250 := by simp [totalWithdrawn24, pubWithdrawnAmount24, events, pub, amt250]
  have hF : totalFees24 events = 37 := by simp [totalFees24, pubFeeAmount24, events, pub, amt37]
  have hBridge : OrderedLedgerBridge ops scale
      [.deposit (1000 * scale), .checkpoint, .spend q] events extW :=
    { incomingEq := by simp [incoming, reserve, hDep]
      outgoingEq := by
        rw [hW, hF]
        simp only [outgoing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hWd, hFee]
        ring
      nullifierInjective := fun _ => by rw [hNfList]; exact List.nodup_singleton _
      authenticAnchors := by
        intro i hi laneId pub' hEq
        have hi2 : i = 2 := by
          rcases i with _ | _ | _ | i'
          · simp [events] at hEq
          · simp [events] at hEq
          · rfl
          · simp [events] at hi; omega
        subst hi2
        have hPair : (0 : Fin 8) = laneId ∧ pub = pub' := by simpa [events] using hEq
        obtain ⟨_, rfl⟩ := hPair
        refine ⟨1, by decide, laneLeaves, rfl, rfl, ?_⟩
        intro l lf hMem
        have hLf : lf = leaf := by
          by_cases hl : l = 0
          · simpa [laneLeaves, hl] using hMem
          · simp [laneLeaves, hl] at hMem
        subst hLf
        exact ⟨0, by decide, rfl⟩
      spendValid := by
        intro i hi laneId pub' hEq
        have hi2 : i = 2 := by
          rcases i with _ | _ | _ | i'
          · simp [events] at hEq
          · simp [events] at hEq
          · rfl
          · simp [events] at hi; omega
        subst hi2
        have hPair : (0 : Fin 8) = laneId ∧ pub = pub' := by simpa [events] using hEq
        obtain ⟨_, rfl⟩ := hPair
        exact ⟨w, rfl, hRel⟩ }
  refine ⟨events, extW, hBridge, hDep, hW, hF, ?_⟩
  intro hNoBreak
  have hHyp : LedgerHypotheses24 ops events extW :=
    ⟨hBridge.spendValid, by rw [hNfList]; exact List.nodup_singleton _, hBridge.authenticAnchors⟩
  have hSub := spentNotes_le_createdNotes_24 ops hHyp hNoBreak
  have hExact := utxo_conservation_exact_24 ops hHyp hNoBreak
  rw [hDep, hW, hF] at hExact
  exact ⟨hSub, by omega⟩

/-- **Unconditional concrete native SOL 3-event state chain** (standard axioms only):
constructs four concrete physical states `s0 → s1 → s2 → s3` on pairwise-distinct keys
exhibiting initial rent reserve `890,880` lamports, `+1,000,000,000`-lamport deposit,
checkpoint, `+250,000,000`-lamport nonzero payout to `recipientKey`, `+37,000,000`-lamport
fee to `feeKey`, post-spend vault balance `713,890,880` lamports, fresh initial marker
(`¬ Spent p s0 (masterKey, ser)`), and occupied post-spend marker (`Spent p s3 (masterKey, ser)`). -/
theorem inhabited_native_sol_3event_states
    (p sys vaultKey recipientKey feeKey markerKey masterKey : PK)
    (hPNeS : p ≠ sys)
    (hVR : vaultKey ≠ recipientKey) (hVF : vaultKey ≠ feeKey) (hVM : vaultKey ≠ markerKey)
    (hRF : recipientKey ≠ feeKey) (hRM : recipientKey ≠ markerKey) (hFM : feeKey ≠ markerKey)
    (ser : Array U8 40#usize)
    (hDer : IsDerivedMarker24 p masterKey ser markerKey) :
    ∃ s0 s1 s2 s3 : State,
      (s0 vaultKey).copied_owner = p ∧
      cash ⟨vaultKey, true⟩ s0 = 890880 ∧
      cash ⟨vaultKey, true⟩ s1 = 1000890880 ∧
      cash ⟨vaultKey, true⟩ s2 = 1000890880 ∧
      cash ⟨vaultKey, true⟩ s3 = 713890880 ∧
      (s3 recipientKey).copied_lamports.val = (s2 recipientKey).copied_lamports.val + 250000000 ∧
      (s3 feeKey).copied_lamports.val = (s2 feeKey).copied_lamports.val + 37000000 ∧
      ¬ Spent p s0 (masterKey, ser) ∧
      Spent p s3 (masterKey, ser) := by
  let emptyCopy (own : PK) (lamp : U64) : account_write.AccountCopyV1 :=
    ⟨own, lamp, alloc.vec.Vec.new U8⟩
  let s0 : State := fun k =>
    if k = vaultKey then emptyCopy p 890880#u64
    else if k = recipientKey then emptyCopy sys 1000000#u64
    else if k = feeKey then emptyCopy sys 1000000#u64
    else emptyCopy sys 0#u64
  let s1 : State := Function.update s0 vaultKey (emptyCopy p 1000890880#u64)
  let s2 : State := s1
  have hMarkerLen : (markerImage24Bytes ser).length = 48 := by
    simp [markerImage24Bytes, ser.property]
  let markerVec : alloc.vec.Vec U8 :=
    alloc.vec.Vec.from (markerImage24Bytes ser) (by rw [hMarkerLen]; scalar_tac)
  let s3 : State :=
    Function.update
      (Function.update
        (Function.update
          (Function.update s2 vaultKey (emptyCopy p 713890880#u64))
          recipientKey (emptyCopy sys 251000000#u64))
        feeKey (emptyCopy sys 38000000#u64))
      markerKey ⟨p, 1224960#u64, markerVec⟩
  refine ⟨s0, s1, s2, s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s0, emptyCopy]
  · change (s0 vaultKey).copied_lamports.val = 890880; simp [s0, emptyCopy]
  · change (s1 vaultKey).copied_lamports.val = 1000890880; simp [s1, emptyCopy]
  · change (s2 vaultKey).copied_lamports.val = 1000890880; simp [s2, s1, emptyCopy]
  · change (s3 vaultKey).copied_lamports.val = 713890880
    simp [s3, hVM, hVF, hVR, emptyCopy]
  · simp [s3, s2, s1, s0, hRM, hRF, hVR.symm, emptyCopy]
  · simp [s3, s2, s1, s0, hFM, hRF.symm, hVF.symm, emptyCopy]
  · rintro ⟨k, hDerK, hOccK⟩
    have hEqK : k = markerKey := isDerivedMarker24_unique hDerK hDer
    subst hEqK
    have hOwn : (s0 k).copied_owner = sys := by
      simp [s0, hVM.symm, hRM.symm, hFM.symm, emptyCopy]
    exact hPNeS (hOccK.1.symm.trans hOwn)
  · have hS3M : s3 markerKey = ⟨p, 1224960#u64, markerVec⟩ := by simp [s3]
    have hDataEq : (s3 markerKey).copied_data.val = markerImage24Bytes ser := by
      rw [hS3M]; exact alloc.vec.Vec.from_val _ _
    refine ⟨markerKey, hDer, by rw [hS3M], by rw [hDataEq, hMarkerLen], 0,
      by rw [hDataEq, hMarkerLen]; decide, ?_⟩
    have hAt0 : (s3 markerKey).copied_data.val[0]'(by rw [hDataEq, hMarkerLen]; decide) = 65#u8 := by
      simp [hDataEq, markerImage24Bytes, NULLIFIER_MARKER_24_MAGIC]
    rw [hAt0]; decide

/-! ## 4b. Symbolic Zero-Premise `Poseidon2OptionB3Bound` Discharge & False-Freeness (Zero Poseidon2 Evaluation) -/

private theorem list_mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (a', b') :: t, h => by
    simp only [List.lookup] at h
    cases heq : (a == a') with
    | true =>
      simp only [heq, Option.some.injEq] at h
      have ha : a = a' := eq_of_beq heq
      subst ha h
      exact List.mem_cons_self
    | false =>
      simp only [heq] at h
      exact List.mem_cons_of_mem _ (list_mem_of_lookup_eq_some h)

/-- Every `(k, y)` recorded by `byteRun user n l w` either came from the prior log `l`
or equals `w i` for some fresh oracle word index `i : Fin n` (purely symbolic for any `n`). -/
theorem mem_byteRun_imp_exists_word (user : V2.Sound.RO.Exchange.User) :
    ∀ (n : ℕ) (l : V2.Sound.RO.Exchange.Trace) (w : V2.Sound.RO.Exchange.Words n)
      {k : V2.Sound.RO.Exchange.Bytes} {y : V2.Sound.RO.Digest},
      (k, y) ∈ V2.Sound.RO.Exchange.byteRun user n l w →
      (∃ k', (k', y) ∈ l) ∨ (∃ i : Fin n, w i = y)
  | 0, l, _, _, _, hMem => Or.inl ⟨_, hMem⟩
  | n + 1, l, w, k, y, hMem => by
    unfold V2.Sound.RO.Exchange.byteRun at hMem
    rcases mem_byteRun_imp_exists_word user n _ (Fin.tail w) hMem with ⟨k', hIn⟩ | ⟨i, hWi⟩
    · simp only [List.mem_cons] at hIn
      rcases hIn with hHead | hOld
      · have hyEq : y = (l.lookup (user n l)).getD (w 0) := (Prod.mk.inj hHead).2
        cases hL : l.lookup (user n l) with
        | none =>
          rw [hL, Option.getD_none] at hyEq
          exact Or.inr ⟨0, hyEq.symm⟩
        | some d =>
          rw [hL, Option.getD_some] at hyEq
          exact Or.inl ⟨user n l, hyEq ▸ list_mem_of_lookup_eq_some hL⟩
      · exact Or.inl ⟨k', hOld⟩
    · exact Or.inr ⟨i.succ, hWi⟩

/-- Union bound over `Fin Q`: a uniform `Q`-word 256-bit oracle tape hits a fixed digest `y0`
with probability at most `Q / 2^256` (purely symbolic, zero numeral expansion). -/
theorem mass_exists_word_eq_le (Q : ℕ) (y0 : V2.Sound.RO.Digest) :
    mass (V2.ZK.uniformOfFintype (V2.Sound.RO.Exchange.Words Q))
      (fun w => ∃ i : Fin Q, w i = y0) ≤ (Q : ℝ) / (2 : ℝ) ^ 256 := by
  let F : Finset (V2.Sound.RO.Exchange.Words Q) :=
    Finset.univ.filter (fun w => ∃ i : Fin Q, w i = y0)
  let S : Fin Q → Finset (V2.Sound.RO.Exchange.Words Q) :=
    fun i => Finset.univ.filter (fun w => w i = y0)
  have hSub : F ⊆ Finset.univ.biUnion S := by
    intro w hw
    simp only [F, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hw ⊢
    exact hw
  have hCardLe : F.card ≤ ∑ i : Fin Q, (S i).card :=
    (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  have hSliceCard (i : Fin Q) :
      (S i).card * Fintype.card V2.Sound.RO.Digest = Fintype.card (V2.Sound.RO.Exchange.Words Q) := by
    let e : {w : V2.Sound.RO.Exchange.Words Q // w ∈ S i} × V2.Sound.RO.Digest ≃
        V2.Sound.RO.Exchange.Words Q :=
      { toFun := fun p => Function.update p.1.1 i p.2
        invFun := fun w => (⟨Function.update w i y0, by simp [S]⟩, w i)
        left_inv := fun ⟨⟨w, hw⟩, d⟩ => by
          have hwi : w i = y0 := (Finset.mem_filter.mp hw).2
          apply Prod.ext
          · apply Subtype.ext
            funext j
            by_cases hj : j = i
            · subst hj; simp [hwi]
            · simp [hj]
          · simp
        right_inv := fun w => by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj] }
    have hEq := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_coe] at hEq
    exact hEq
  have hNatLe : F.card * Fintype.card V2.Sound.RO.Digest ≤
      Q * Fintype.card (V2.Sound.RO.Exchange.Words Q) := by
    calc F.card * Fintype.card V2.Sound.RO.Digest
        ≤ (∑ i : Fin Q, (S i).card) * Fintype.card V2.Sound.RO.Digest :=
          Nat.mul_le_mul_right _ hCardLe
      _ = ∑ i : Fin Q, (S i).card * Fintype.card V2.Sound.RO.Digest :=
          Finset.sum_mul _ _ _
      _ = ∑ _i : Fin Q, Fintype.card (V2.Sound.RO.Exchange.Words Q) :=
          Finset.sum_congr rfl fun i _ => hSliceCard i
      _ = Q * Fintype.card (V2.Sound.RO.Exchange.Words Q) := by simp
  have hMassEq : V2.Campaign.mass (V2.ZK.uniformOfFintype (V2.Sound.RO.Exchange.Words Q))
      (fun w => ∃ i : Fin Q, w i = y0) =
      (F.card : ℝ) / (Fintype.card (V2.Sound.RO.Exchange.Words Q) : ℝ) := by
    unfold V2.Campaign.mass V2.ZK.yes
    rw [PMF.map_apply, tsum_fintype]
    dsimp only
    trans ((F.card : ENNReal) * (Fintype.card (V2.Sound.RO.Exchange.Words Q) : ENNReal)⁻¹).toReal
    · congr 1
      have hCon :
          (∑ b : V2.Sound.RO.Exchange.Words Q,
            if true = decide (∃ i : Fin Q, b i = y0) then
              V2.ZK.uniformOfFintype (V2.Sound.RO.Exchange.Words Q) b
            else 0) =
          ∑ w ∈ F, (Fintype.card (V2.Sound.RO.Exchange.Words Q) : ENNReal)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hW : ∃ i : Fin Q, w i = y0
        · simp [hW, V2.ZK.uniformOfFintype_apply]
        · simp [hW]
      convert hCon.trans (by rw [Finset.sum_const, nsmul_eq_mul])
    · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        div_eq_mul_inv]
  rw [hMassEq]
  have hCardDig : Fintype.card V2.Sound.RO.Digest = 2 ^ 256 := by
    rw [Fintype.card_fin]; rfl
  have hCardWPos : (0 : ℝ) < (Fintype.card (V2.Sound.RO.Exchange.Words Q) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hDigPos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
  rw [div_le_div_iff₀ hCardWPos hDigPos]
  have hRealLe : (F.card : ℝ) * (2 : ℝ) ^ 256 ≤
      (Q : ℝ) * (Fintype.card (V2.Sound.RO.Exchange.Words Q) : ℝ) := by
    have hCast : ((F.card * Fintype.card V2.Sound.RO.Digest : ℕ) : ℝ) ≤
        ((Q * Fintype.card (V2.Sound.RO.Exchange.Words Q) : ℕ) : ℝ) := by
      exact_mod_cast hNatLe
    rw [hCardDig, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hCast
    exact hCast
  exact hRealLe

/-- If a committed visible trace `trVis` is nonempty and always a sublist of `E.trace b`,
then hitting `(E.out b).1 = trVis` under `E.law` has mass at most `1 / 2^160` (`Qpriv = 2^96`). -/
theorem mass_trace_eq_le_of_nonempty {R I V : Type} {h m k : ℕ}
    (E : Experiment R I V h m Qpriv k)
    (trVis : V2.Sound.RO.Exchange.Trace)
    (hTrNe : trVis ≠ [])
    (hSub : ∀ b, (E.out b).1.Sublist (E.trace b)) :
    mass E.law (fun b => (E.out b).1 = trVis) ≤ 1 / (2 : ℝ) ^ 160 := by
  cases hTr : trVis with
  | nil => exact False.elim (hTrNe hTr)
  | cons hd tl =>
    obtain ⟨k0, y0⟩ := hd
    have hQ : (Qpriv : ℝ) / (2 : ℝ) ^ 256 = 1 / (2 : ℝ) ^ 160 := by
      unfold Qpriv; norm_num
    unfold V2.Campaign.mass Experiment.law
    rw [PMF.map_bind]
    refine V2.SimSound.yes_bind_le _ _ _ (by positivity) fun r _ => ?_
    rw [PMF.map_bind]
    refine V2.SimSound.yes_bind_le _ _ _ (by positivity) fun x _ => ?_
    rw [PMF.map_comp]
    refine le_trans (V2.SimSound.yes_pure_decide_le
      (V2.ZK.uniformOfFintype (V2.Sound.RO.Exchange.Words Qpriv))
      (fun w => (E.out (r, x, w)).1 = (k0, y0) :: tl)
      (fun w => ∃ i : Fin Qpriv, w i = y0) ?_) ((mass_exists_word_eq_le Qpriv y0).trans_eq hQ)
    intro w hEq
    have hMemOut : (k0, y0) ∈ (E.out (r, x, w)).1 := by rw [hEq]; exact List.mem_cons_self
    have hMemTr : (k0, y0) ∈ E.trace (r, x, w) := (hSub (r, x, w)).subset hMemOut
    rcases mem_byteRun_imp_exists_word (E.queries r x) Qpriv [] w hMemTr with
      ⟨_, hNil⟩ | hEx
    · exact False.elim (List.not_mem_nil hNil)
    · exact hEx

/-- Empty ledger event list can never trigger `wins24` (for any `ops`, `allowance`, `extW`). -/
theorem wins24_empty_false (ops : HashOps24) (allowance : ℕ) (extW : Nat → Option SpendWitness24) :
    ¬ wins24 ops.ownerKey (NotePreimage24.commit ops)
        (fun p => ops.nodeCompress p.1 p.2)
        (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
        allowance (ledgerQueries24 ops [] extW) := by
  rintro ⟨_, hFound⟩
  have hEmpty : ledgerQueries24 ops [] extW = { owners := [], notes := [], nodes := [], pairLeaves := [] } := by
    unfold ledgerQueries24 seqSpendSks24 seqNotePreimages24 seqCompressInputs24
      seqPairLeafInputs24 eventLeafPairs24
    simp
  rw [hEmpty] at hFound
  rcases hFound with ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ |
    ⟨_, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩

/-- **Zero-Premise Symbolic Discharge of `Poseidon2OptionB3Bound` on Any Committed Nonempty Trace**:
for ANY `HashOps24` (including the deterministic `modelPoseidon24Ops`), ANY `Experiment` with
`Q = Qpriv = 2^96`, and ANY nonempty visible trace `trVis` on which `events` is supported
(with `events b = []` off `trVis`), `Poseidon2OptionB3Bound` holds **UNCONDITIONALLY** with
ZERO Poseidon2 evaluation and ZERO universally quantified `hP2` / `hP2B3` premises!
Probability mass is bounded purely symbolically via `1 / 2^160 ≤ epsP2Coll24Real (2^96)`. -/
theorem poseidon2OptionB3Bound_of_nonempty_trace {R I V : Type} {h m k : ℕ}
    (E : Experiment R I V h m Qpriv k)
    (ops : HashOps24)
    (trVis : V2.Sound.RO.Exchange.Trace)
    (hTrNe : trVis ≠ [])
    (hSub : ∀ b, (E.out b).1.Sublist (E.trace b))
    (events : Sample R h Qpriv → List LedgerEvent24)
    (extW : Sample R h Qpriv → Nat → Option SpendWitness24)
    (hOffEmpty : ∀ b, (E.out b).1 ≠ trVis → events b = [])
    (allowance : ℕ) (hBudget : allowance ≤ 2 ^ 96) :
    Poseidon2OptionB3Bound E.law ops events extW (2 ^ 96 - allowance) allowance := by
  unfold Poseidon2OptionB3Bound
  rw [Nat.sub_add_cancel hBudget]
  have hMono :
      V2.Campaign.mass E.law (fun b =>
        wins24 ops.ownerKey (NotePreimage24.commit ops)
          (fun p => ops.nodeCompress p.1 p.2)
          (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
          allowance (ledgerQueries24 ops (events b) (extW b))) ≤
      V2.Campaign.mass E.law (fun b => (E.out b).1 = trVis) := by
    unfold V2.Campaign.mass
    refine V2.SimSound.yes_pure_decide_le _ _ _ ?_
    intro b hW
    by_contra hNe
    rw [hOffEmpty b hNe] at hW
    exact wins24_empty_false ops allowance (extW b) hW
  exact (hMono.trans (mass_trace_eq_le_of_nonempty E trVis hTrNe hSub)).trans
    inv_pow160_le_epsP2Coll24Real_2_96

/-! ### AUDITFIX F2: non-vacuity of the game form of the Poseidon2 assumption

`Poseidon2OptionB3Game meter ops` quantifies over every ledger algorithm that `meter` accepts, so
a satisfier needs a meter and a proof that the game holds for it. `sparseLedgerMeter` accepts an
algorithm when every outcome costs at least `2^96` evaluations and its ledger is empty outside an
event of probability at most `1 / 2^160`. For this meter the game holds for every `ops`
(`sparseLedgerMeter_game`) because an empty ledger cannot win (`wins24_empty_false`) and
`1 / 2^160 ≤ epsP2Coll24Real t` for `t ≥ 2^96`. This is a witness that the premise bundle
(`poseidon2` and `paid`) is satisfiable by the sparse-trace experiments below; it is not a claim
that the meter is the cost of any real adversary. -/

/-- Meter of the sparse-trace satisfiers. -/
def sparseLedgerMeter : LedgerMeter := fun Ω law events _ cost =>
  (∀ ω, 2 ^ 96 ≤ cost ω) ∧
    ∃ Bad : Ω → Prop, mass law Bad ≤ 1 / (2 : ℝ) ^ 160 ∧ ∀ ω, ¬ Bad ω → events ω = []

theorem sparseLedgerMeter_game (ops : HashOps24) : Poseidon2OptionB3Game sparseLedgerMeter ops := by
  intro Ω law events extW t hwithin
  obtain ⟨cost, ⟨hc, Bad, hBad, hOff⟩, hle⟩ := hwithin
  obtain ⟨ω0, _⟩ := law.support_nonempty
  have ht : 2 ^ 96 ≤ t := (hc ω0).trans (hle ω0)
  have hMono :
      mass law (fun ω =>
        wins24 ops.ownerKey (NotePreimage24.commit ops)
          (fun p => ops.nodeCompress p.1 p.2)
          (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
          t (ledgerQueries24 ops (events ω) (extW ω))) ≤ mass law Bad := by
    unfold V2.Campaign.mass
    refine V2.SimSound.yes_pure_decide_le _ _ _ ?_
    intro ω hW
    by_contra hNb
    rw [hOff ω hNb] at hW
    exact wins24_empty_false ops t (extW ω) hW
  exact (hMono.trans hBad).trans (inv_pow160_le_epsP2Coll24Real_of_ge ht)

theorem sparse_paid {R I V : Type} {h m k : ℕ}
    (E : Experiment R I V h m Qpriv k)
    (trVis : V2.Sound.RO.Exchange.Trace) (hTrNe : trVis ≠ [])
    (hSub : ∀ b, (E.out b).1.Sublist (E.trace b))
    (events : Sample R h Qpriv → List LedgerEvent24)
    (extW : Sample R h Qpriv → Nat → Option SpendWitness24)
    (hOffEmpty : ∀ b, (E.out b).1 ≠ trVis → events b = [])
    {external allowance : ℕ} (hsum : external + allowance = 2 ^ 96) :
    ledgerWithin sparseLedgerMeter E.law events extW (external + allowance) :=
  ⟨fun _ => 2 ^ 96, ⟨fun _ => le_rfl, fun b => (E.out b).1 = trVis,
    mass_trace_eq_le_of_nonempty E trVis hTrNe hSub, hOffEmpty⟩, fun _ => hsum ▸ le_rfl⟩

/-- **Standalone Zero-Premise False-Freeness / Satisfiability Theorem (`[propext, Classical.choice, Quot.sound]` only)**:
exhibits a concrete distribution `law = uniformOfFintype (Words Qpriv)`, a supported witness tape
`w0 ∈ law.support`, and a nonempty 3-event `AS2D`/`AS2C`/`ASQ2` ledger history `events` with
`charge24 ≤ 4096` such that `Poseidon2OptionB3Bound law modelPoseidon24Ops events extW (2^96 - 4096) 4096`
holds unconditionally for the deterministic `modelPoseidon24Ops`, refuting vacuity without
evaluating Poseidon2. -/
theorem poseidon2_nonempty_trace_satisfiable :
    ∃ (law : PMF (V2.Sound.RO.Exchange.Words Qpriv))
      (events : V2.Sound.RO.Exchange.Words Qpriv → List LedgerEvent24)
      (extW : V2.Sound.RO.Exchange.Words Qpriv → Nat → Option SpendWitness24)
      (w0 : V2.Sound.RO.Exchange.Words Qpriv),
      w0 ∈ law.support ∧
      (events w0).length = 3 ∧
      (∀ w, charge24 (ledgerQueries24 modelPoseidon24Ops (events w) (extW w)) ≤ 4096) ∧
      Poseidon2OptionB3Bound law modelPoseidon24Ops events extW (2 ^ 96 - 4096) 4096 := by
  let y0 : V2.Sound.RO.Digest := 0
  let w0 : V2.Sound.RO.Exchange.Words Qpriv := fun _ => y0
  let sk : Digest24 := zeroDigest24
  let salt : Digest24 := zeroDigest24
  let assetId : M24 := 0
  let owner : Digest24 := modelPoseidon24Ops.ownerKey sk
  let amt1000 : Fin (2 ^ 30) := ⟨1000, by decide⟩
  let amt250 : Fin (2 ^ 30) := ⟨250, by decide⟩
  let amt713 : Fin (2 ^ 30) := ⟨713, by decide⟩
  let amt37 : Fin (2 ^ 30) := ⟨37, by decide⟩
  let comm : Digest24 := modelPoseidon24Ops.noteCommitment owner (amt1000.val : M24) assetId salt
  let leaf : Digest24 := pairLeafCompress24 modelPoseidon24Ops comm zeroDigest24 false
  let laneLeaves : Fin 8 → List Digest24 := fun l => if l = 0 then [leaf] else []
  let pub : PublicPayment24 :=
    { kind := .withdrawal
      assetId := assetId
      anchorRoot := forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 laneLeaves
      nullifier := modelPoseidon24Ops.nullifierHash sk salt
      recipientCommitment := none
      changeCommitment := modelPoseidon24Ops.noteCommitment owner (amt713.val : M24) assetId salt
      withdrawnAmount := amt250
      feeAmount := amt37
      kindShape := ⟨rfl, by decide⟩ }
  let evs3 : List LedgerEvent24 :=
    [.deposit 0 owner amt1000 assetId salt, .checkpoint laneLeaves, .terminal 0 pub]
  let events : V2.Sound.RO.Exchange.Words Qpriv → List LedgerEvent24 :=
    fun w => if w 0 = y0 then evs3 else []
  let extW : V2.Sound.RO.Exchange.Words Qpriv → Nat → Option SpendWitness24 := fun _ _ => none
  have hSmall : ∀ l : Fin 8, laneLeaves l = [] ∨ ∃ lf, laneLeaves l = [lf] := by
    intro l
    by_cases hl : l = 0
    · exact Or.inr ⟨leaf, by simp [laneLeaves, hl]⟩
    · exact Or.inl (by simp [laneLeaves, hl])
  refine ⟨V2.ZK.uniformOfFintype (V2.Sound.RO.Exchange.Words Qpriv), events, extW, w0,
    V2.ZK.mem_support_uniformOfFintype w0, by simp [events, w0, evs3], ?_, ?_⟩
  · intro w
    by_cases h0 : w 0 = y0
    · rw [show events w = evs3 from ite_eq_left h0]
      exact charge24_le_of_3event modelPoseidon24Ops 0 owner amt1000 assetId salt laneLeaves hSmall 0 pub (extW w)
    · rw [show events w = [] from ite_eq_right h0, charge24_empty]
      omega
  · unfold Poseidon2OptionB3Bound
    rw [Nat.sub_add_cancel (by omega : 4096 ≤ 2 ^ 96)]
    have hMono :
        mass (V2.ZK.uniformOfFintype (V2.Sound.RO.Exchange.Words Qpriv)) (fun w =>
          wins24 modelPoseidon24Ops.ownerKey (NotePreimage24.commit modelPoseidon24Ops)
            (fun p => modelPoseidon24Ops.nodeCompress p.1 p.2)
            (fun p => pairLeafCompress24 modelPoseidon24Ops p.1 p.2.1 p.2.2)
            4096 (ledgerQueries24 modelPoseidon24Ops (events w) (extW w))) ≤
        V2.Campaign.mass (V2.ZK.uniformOfFintype (V2.Sound.RO.Exchange.Words Qpriv))
          (fun w => ∃ i : Fin Qpriv, w i = y0) := by
      unfold V2.Campaign.mass
      refine V2.SimSound.yes_pure_decide_le _ _ _ ?_
      intro w hW
      by_cases h0 : w 0 = y0
      · exact ⟨0, h0⟩
      · rw [show events w = [] from ite_eq_right h0] at hW
        exact False.elim (wins24_empty_false modelPoseidon24Ops 4096 (extW w) hW)
    have hQ : (Qpriv : ℝ) / (2 : ℝ) ^ 256 = 1 / (2 : ℝ) ^ 160 := by
      unfold Qpriv; norm_num
    exact ((hMono.trans (mass_exists_word_eq_le Qpriv y0)).trans_eq hQ).trans
      inv_pow160_le_epsP2Coll24Real_2_96

/-! ## 5. Non-Degenerate Native SOL `v2_theoremA5_pin5` Witness (Deposit + Nonzero Payout + Double-Spend Rejection) -/

/-- Shared 1-deposit 8-lane leaf map (keeps `anchorMatch`, `transferAnchor`, and
`AuthenticatedHistoryW24.deposit` syntactically identical without unfolding `modelPoseidon24Ops`). -/
def singleDepositLanes24 (owner : Digest24) (val : Fin (2 ^ 30)) (assetId : M24) (salt : Digest24) :
    Fin 8 → List Digest24 :=
  fun l =>
    if l = 0 then
      [pairLeafCompress24 modelPoseidon24Ops
        (modelPoseidon24Ops.noteCommitment owner (val.val : M24) assetId salt)
        zeroDigest24 false]
    else []

/-- Concrete `1000`-unit deposit value (`1000 < 2^30`). -/
def depositAmt1000 : Fin (2 ^ 30) := ⟨1000, by omega⟩

/-- Witness-only execution bundle for a nonempty 3-event native SOL Pool history
(`AS2D` deposit `+1,000,000,000` lamports → `AS2C` checkpoint → `ASQ2` withdrawal payout of
`250,000,000` nonzero lamports to `recipientKey` + `37,000,000` fee to `feeKey`) executing
through the translated Pool entrypoint (`processor.process_instruction`).
Isolated strictly inside `funds11/NonVacuity.lean` (verified by `funds11/Isolation.lean`). -/
structure NativeThreeStepWitness
    (p sys vaultKey recipientKey feeKey masterKey : PK)
    (cb : PoolCellBytes24) (rb : PoolRefBytes24) (cl : PoolCellLamports24)
    (clk : solana_clock.Clock) (rent : solana_rent.Rent)
    (s0 s1 s2 s3 : State) (q : Query)
    (payOffer : V2.Sound.IOP.Payment.Public)
    (envOffer : V2.Sound.RO.Exchange.Strict.Run.Envelope)
    (proofOffer : V2.Sound.RO.Exchange.Bytes)
    (trFull trVis : V2.Sound.RO.Exchange.Trace) : Type where
  /-- Genesis state `s0` holds no Pool-owned `PairForestCheckpoint24` accounts. -/
  noCk0 : NoPoolCheckpointsAt24 p s0
  /-- Genesis state `s0` holds empty authenticated lanes for `masterKey`. -/
  emptyLanes0 : EmptyPoolLanesAt24 p masterKey s0
  /-- Initial vault is Pool-owned native SOL with `890,880` lamports rent reserve. -/
  owner0 : (s0 vaultKey).copied_owner = p
  cash0 : cash ⟨vaultKey, true⟩ s0 = 890880
  /-- Post-deposit vault holds `1,000,890,880` lamports (`+1,000,000,000` deposit). -/
  cash1 : cash ⟨vaultKey, true⟩ s1 = 1000890880
  /-- Post-checkpoint vault unchanged (`1,000,890,880`). -/
  cash2 : cash ⟨vaultKey, true⟩ s2 = 1000890880
  /-- Post-spend vault holds `713,890,880` lamports (`-250,000,000` withdrawal `-37,000,000` fee). -/
  cash3 : cash ⟨vaultKey, true⟩ s3 = 713890880
  /-- Recipient receives `250,000,000` nonzero lamports (`0.25 SOL`). -/
  recipientPaid : (s3 recipientKey).copied_lamports.val = (s2 recipientKey).copied_lamports.val + 250000000
  /-- Fee destination receives `37,000,000` lamports (`0.037 SOL`). -/
  feePaid : (s3 feeKey).copied_lamports.val = (s2 feeKey).copied_lamports.val + 37000000
  /-- Step 1 (`AS2D` deposit `1000` units = `1,000,000,000` lamports) through translated Pool handler. -/
  aDep : Slice AI
  ixDep : Bytes
  depLen : 4 ≤ ixDep.val.length
  depMagic : classifyPoolMagic ixDep = .as2d
  depCall : pair_forest_w24.process_pair_forest_deposit_w24
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    p aDep ixDep rent () = .ok (.Ok (), ())
  depEntry : AccountsMatchState24 cb cl s0 aDep
  depLink : NativeDepositLink24 p ⟨vaultKey, true⟩ s0 s1 aDep ixDep rent (.deposit 1000000000)
  /-- Step 2 (`AS2C` checkpoint) through translated Pool handler. -/
  aCk : Slice AI
  ixCk : Bytes
  ckLen : 4 ≤ ixCk.val.length
  ckMagic : classifyPoolMagic ixCk = .as2c
  ckCall : pair_forest_w24.process_pair_forest_checkpoint_w24
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    p aCk ixCk rent () = .ok (.Ok (), ())
  ckEntry : AccountsMatchState24 cb cl s1 aCk
  ckLink : NativeCheckpointLink24 p ⟨vaultKey, true⟩ s1 s2 aCk ixCk rent .checkpoint
  /-- Step 3 (`ASQ2` native withdrawal `250 + 37`) through translated Pool handler. -/
  aWd : Slice AI
  ixWd : Bytes
  wdLen : 4 ≤ ixWd.val.length
  wdMagic : classifyPoolMagic ixWd = .asq2
  wdCall : pair_forest_w24.process_pair_forest_terminal_w24
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    p aWd ixWd clk.slot rent () = .ok (.Ok (), ())
  wdEntry : AccountsMatchState24 cb cl s2 aWd
  wdLink : NativeTerminalW24Link24 p ⟨vaultKey, true⟩ s2 s3 aWd ixWd rent (.spend q)
  /-- Native SOL query structure (`masterKey`, native withdrawal `250,000,000`, native fee `37,000,000`). -/
  qMaster : q.master = masterKey
  qWdNative : ∃ wdPlan : vault.NativeWithdrawalTransferPlanV1,
    q.withdrawal = some (.Native wdPlan) ∧
    wdPlan.destination = recipientKey ∧
    wdPlan.amount = 250000000#u64
  qFeeNative : ∃ feePlan : vault.NativeWithdrawalTransferPlanV1,
    q.fee = some (.Native feePlan) ∧
    feePlan.destination = feeKey ∧
    feePlan.amount = 37000000#u64
  /-- Deposited note opening (`1000` units) whose executed `AS2D`/`AS2C`/`ASQ2` Pool
  accounts bind `(laneId = 0, amount = 1000, owner = depOwner)` and the 1-leaf forest root.
  Checkpoint provenance of `ASQ2` is now derived from `W.noCk0` and adopted
  `NonPoolNoPoolOwnedForgeRow24` (no `DigestM31Match` field in `wdMatch`). -/
  depOwner : Digest24
  depAsset : M24
  depSalt : Digest24
  payValid : V2.Sound.IOP.Payment.validate payOffer = some payOffer.toStatement
  depMatch : ∀ exec : As2dExecution24 p cb cl s0 s1 1000000000,
    exec.masterAI.key = masterKey ∧
    exec.dep.lane_id.val = 0 ∧
    exec.dep.amount.val = depositAmt1000.val ∧
    Poseidon24Ref.digest24OfArray exec.dep.owner_key = depOwner ∧
    (exec.inputs.master.identity.asset_id.val : M24) = depAsset ∧
    v2FaerieSaltSpec.depositSalt 0 exec.inputs.lane.tree.next_leaf_index.val = depSalt
  ckMatch : ∀ exec : As2cExecution24 p cb cl s1 s2,
    exec.mAI.key = masterKey
  wdMatch : ∀ exec : Asq2Execution24 p cb cl s2 s3 q,
    exec.lane.lane_id.val = 0
  /-- Nonempty committed visible trace `trVis` and supported witness tape `wTape`. -/
  trVisNe : trVis ≠ []
  wTape : V2.Sound.RO.Exchange.Words Qpriv
  traceRun : V2.Sound.RO.Exchange.byteRun (Step3.requests trFull) Qpriv [] wTape = trFull
  traceCut : trFull.take trVis.length = trVis
  replayAgree : ∀ c, Invoked q c → c.actual →
    V2.Refine.Iff.CommonCaller c.pub (some c.slices) payOffer envOffer ∧
    V2.Refine.bytes c.proof.val = proofOffer ∧
    ∀ tr, List.Sublist trVis tr → c.logged tr

/-- **Non-Degenerate Native SOL `v2_theoremA5_pin5` Witness (ZERO `hP2`, Deposit + Nonzero Lamport
Payout + Concrete & Universal Duplicate-Nullifier Replay Rejection)**:
constructs a concrete native SOL `Experiment Unit Unit Unit 1 1 Qpriv 1` executing a nonempty
3-event history (`AS2D` deposit `+1,000,000,000` lamports -> `AS2C` checkpoint -> `ASQ2`
withdrawal paying `250,000,000` nonzero lamports to `recipientKey` + `37,000,000` fee) through
the translated Pool entrypoint `processor.process_instruction` and `processAtPhysicalW24`,
derives `PhysicalRuntime`, tightened `AuthenticatedHistoryW24`, `chargeLe ≤ 4096`, and
**unconditional** `Poseidon2OptionB3Bound` via `poseidon2OptionB3Bound_of_nonempty_trace`
(zero `hP2` premise, zero Poseidon2 evaluation), invokes `v2_theoremA5_pin5` directly, AND
proves both concrete replayed-instruction (`W.ixWd`) and universal duplicate-nullifier rejection
against post-spend state `s3`. -/
theorem nonvacuity_theoremA5_V2_nondegenerate_native
    {p sys vaultKey recipientKey feeKey masterKey : PK}
    {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {clk : solana_clock.Clock} {rent : solana_rent.Rent}
    {s0 s1 s2 s3 : State} {q : Query}
    {payOffer : V2.Sound.IOP.Payment.Public}
    {envOffer : V2.Sound.RO.Exchange.Strict.Run.Envelope}
    {proofOffer : V2.Sound.RO.Exchange.Bytes}
    {trFull trVis : V2.Sound.RO.Exchange.Trace}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (sysvar : sysvarLivenessRow clk rent)
    (sched : Schedule 1 1)
    (bld : Public 1 1 → Live.Plan Unit Unit Npriv Qpriv 1)
    (W : NativeThreeStepWitness p sys vaultKey recipientKey feeKey masterKey cb rb cl
      clk rent s0 s1 s2 s3 q payOffer envOffer proofOffer trFull trVis) :
    ∃ (E : Experiment Unit Unit Unit 1 1 Qpriv 1)
      (events : Sample Unit 1 Qpriv → List LedgerEvent24)
      (offers : Sample Unit 1 Qpriv → Nat → Option (Fin 1))
      (aSample : Sample Unit 1 Qpriv),
      E.pool.pid = p ∧
      E.pool.vault = ⟨vaultKey, true⟩ ∧
      aSample ∈ E.law.support ∧
      (E.run aSample).events = [.deposit 1000000000, .checkpoint, .spend q] ∧
      processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) ∧
      processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) ∧
      processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) ∧
      cash ⟨vaultKey, true⟩ s0 = 890880 ∧
      cash ⟨vaultKey, true⟩ s1 = 1000890880 ∧
      cash ⟨vaultKey, true⟩ s3 = 713890880 ∧
      (s3 recipientKey).copied_lamports.val = (s2 recipientKey).copied_lamports.val + 250000000 ∧
      0 < paid q.withdrawal ∧
      0 < paid q.fee ∧
      Spent p s3 (ident q) ∧
      -- Concrete replayed-instruction rejection (replaying the exact executed `W.ixWd` against `s3`):
      (∀ (aReplay : Slice AI) (m : AI),
        AccountsMatchState24 cb cl s3 aReplay →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = q.master →
        processor.process_instruction p aReplay W.ixWd ≠ .ok (.Ok ())) ∧
      -- Universal duplicate-nullifier (double-spend) rejection through translated Pool entrypoint:
      (∀ (aReplay : Slice AI) (ixReplay : Bytes) (n : Usize) (reqBytes : Bytes)
          (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
          (nf : Array U32 10#usize) (m : AI),
        AccountsMatchState24 cb cl s3 aReplay →
        classifyPoolMagic ixReplay = .asq2 →
        aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n →
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          ixReplay { «end» := n } = .ok reqBytes →
        aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes =
          .ok (.Ok req) →
        aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf →
        aspis_statement.poseidon24.encode_digest24_canonical nf = .ok q.serial →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = q.master →
        processor.process_instruction p aReplay ixReplay ≠ .ok (.Ok ())) ∧
      (∀ (s4 : State) (qReplay : Query),
        ident qReplay = ident q →
        ¬ processAtW24 p ⟨vaultKey, true⟩ cb cl s3 s4 (.spend qReplay)) ∧
      TheoremA5Result E (.native vaultKey) events offers (2 ^ 96 - 4096) 4096 ∧
      mass E.law (chronoFailure E (.native vaultKey) events offers) < 1 / (2 : ℝ) ^ 37 := by
  -- 1. Execute all three Pool instructions through processor.process_instruction & processAtPhysicalW24
  have hProcDep : processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) :=
    process_instruction_as2d height clear sysvar W.depLen W.depMagic W.depCall
  have hProcCk : processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) :=
    process_instruction_as2c height clear sysvar W.ckLen W.ckMagic W.ckCall
  have hProcWd : processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) :=
    process_instruction_asq2 height clear sysvar W.wdLen W.wdMagic W.wdCall
  have hStepDep : processAtPhysicalW24 p sys (.native vaultKey) cb cl s0 s1 (.deposit 1000000000) := by
    refine ⟨W.aDep, W.ixDep, hProcDep, W.depEntry, ?_⟩
    rw [W.depMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.depLink
  have hStepCk : processAtPhysicalW24 p sys (.native vaultKey) cb cl s1 s2 .checkpoint := by
    refine ⟨W.aCk, W.ixCk, hProcCk, W.ckEntry, ?_⟩
    rw [W.ckMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.ckLink
  have hStepWd : processAtPhysicalW24 p sys (.native vaultKey) cb cl s2 s3 (.spend q) := by
    refine ⟨W.aWd, W.ixWd, hProcWd, W.wdEntry, ?_⟩
    rw [W.wdMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.wdLink
  have hPhys3 : PhysicalHistoryW24 p sys (.native vaultKey) cb cl s0 s3
      [.deposit 1000000000, .checkpoint, .spend q] :=
    .poolRoot hStepDep (.poolRoot hStepCk (.poolRoot hStepWd (.nil s3)))
  -- 2. Construct the concrete Experiment E (single concrete post-state s3; zero hExec)
  let E : Experiment Unit Unit Unit 1 1 Qpriv 1 :=
    { coins := PMF.pure ()
      schedule := sched
      build := fun pub =>
        let pl := bld pub
        { pl with submit := fun view i =>
            { pl.submit view i with pay := payOffer, env := envOffer, proof := proofOffer } }
      queries := fun _ _ => Step3.requests trFull
      observe := fun _ _ tr => (tr.take trVis.length, [], ())
      pool := ⟨p, sys, cb, rb, cl, ⟨vaultKey, true⟩⟩
      execution := fun out =>
        if out.1 = trVis then ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩
        else ⟨s0, s0, []⟩
      target := 0 }
  -- 3. Construct PhysicalRuntime E (.native vaultKey) (zero hPres)
  have rt : PhysicalRuntime E (.native vaultKey) :=
    { vaultEq := rfl
      valid := trivial
      inv0 := fun b => by
        change ((if (E.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial
          vaultKey).copied_owner = p
        split_ifs <;> exact W.owner0
      sdk := sdk
      alloc := valloc
      history := fun b => by
        change PhysicalHistoryW24 p sys (.native vaultKey) cb cl
          (if (E.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial
          (if (E.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).final
          (if (E.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).events
        split_ifs
        · exact hPhys3
        · exact .nil s0
      replay := fun b q' hMem c hInv hAct => by
        have hSub : (E.out b).1.Sublist (E.trace b) := List.take_sublist _ _
        have hSel : (E.out b).1 = trVis ∧ q' = q := by
          unfold Experiment.spends Experiment.run at hMem
          change q' ∈ V2.Funds10.logOf (if (E.out b).1 = trVis then
            (⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ : Execution)
            else ⟨s0, s0, []⟩).events at hMem
          split_ifs at hMem with hOn
          · refine ⟨hOn, ?_⟩
            simp [V2.Funds10.logOf, queries] at hMem
            exact hMem
          · simp [V2.Funds10.logOf] at hMem
        obtain ⟨hOn, rfl⟩ := hSel
        obtain ⟨hCaller, hBytes, hLog⟩ := W.replayAgree c hInv hAct
        exact ⟨0, ⟨hCaller, hBytes, W.payValid⟩, hLog (E.trace b) (hOn ▸ hSub)⟩ }
  -- 4. Construct concrete ledger events, offers, AuthenticatedHistoryW24, and OrderedNoteContext
  let laneLeaves : Fin 8 → List Digest24 :=
    singleDepositLanes24 W.depOwner depositAmt1000 W.depAsset W.depSalt
  let pub : PublicPayment24 := publicPaymentOfValidated payOffer _ W.payValid
  let evsCommitted : List LedgerEvent24 :=
    [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves, .terminal 0 pub]
  let events : Sample Unit 1 Qpriv → List LedgerEvent24 :=
    fun b => if (E.out b).1 = trVis then evsCommitted else []
  let offers : Sample Unit 1 Qpriv → Nat → Option (Fin 1) :=
    fun b idx => if (E.out b).1 = trVis ∧ idx = 2 then some 0 else none
  have hStepDepExec := as2d_execution_of_processAtPhysicalW24 hStepDep
  have hStepCkExec := as2c_execution_of_processAtPhysicalW24 hStepCk
  have hStepWdExec := asq2_execution_of_processAtPhysicalW24 sdk hStepWd
  have hAuthHist : ∀ b, ∃ lanes cks,
      AuthenticatedHistoryW24 E (.native vaultKey) masterKey b (E.run b).initial (E.run b).final
        lanes cks (E.run b).events (events b) (offers b) := by
    intro b
    by_cases hOn : (E.out b).1 = trVis
    · have hRunB : E.run b = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
        ite_eq_left hOn
      have hEvB : events b = evsCommitted := ite_eq_left hOn
      have hOffB : offers b = (fun idx => if idx = 2 then some 0 else none) := by
        funext idx; simp [offers, hOn]
      have hQMem : q ∈ E.spends b := by
        unfold Experiment.spends; rw [hRunB]; simp [V2.Funds10.logOf, queries]
      obtain ⟨i, hAuthI⟩ := rt.authorised_of_spend b q hQMem
      have hi0 : i = 0 := Subsingleton.elim i 0
      have hAuth0 : E.authorised b q 0 := hi0 ▸ hAuthI
      have hLanes0 : Function.update (fun _ : Fin 8 => ([] : List Digest24)) 0
          ([] ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
            zeroDigest24 false]) = laneLeaves := by
        funext l
        by_cases hl : l = 0
        · subst hl; simp [laneLeaves, singleDepositLanes24]
        · simp [laneLeaves, singleDepositLanes24, hl]
      have hDepLink : As2dDepositLink24 (p := p) (.native vaultKey) cb cl masterKey s0 s1 1000000000
          0 W.depOwner depositAmt1000 W.depAsset W.depSalt := by
        obtain ⟨exec⟩ := hStepDepExec
        obtain ⟨hMKey, hL, hA, hO, hAsset, hSalt⟩ := W.depMatch exec
        have hAmt : 1000000000 = depositAmt1000.val * (VaultCustodySpec.native (p := p) vaultKey).unitScale := by
          change 1000000000 = 1000 * 1000000; omega
        exact ⟨exec, hMKey, hL, hA, hO, hAsset, hSalt, hAmt⟩
      have hStep1 : AuthenticatedHistoryW24 E (.native vaultKey) masterKey b s0 s1
          laneLeaves [] [.deposit 1000000000]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt] (fun _ => none) := by
        have h0 := AuthenticatedHistoryW24.deposit (E := E) (spec := .native vaultKey)
          (masterKey := masterKey) (sSample := b) (sInit := s0)
          (laneId := 0) (owner := W.depOwner) (val := depositAmt1000) (assetId := W.depAsset) (salt := W.depSalt)
          (.nil W.noCk0 W.emptyLanes0) hStepDep hDepLink
        rw [hLanes0] at h0
        exact h0
      have hCkLink : As2cCheckpointLink24 p cb cl masterKey s1 s2 := by
        obtain ⟨exec⟩ := hStepCkExec
        exact ⟨exec, W.ckMatch exec⟩
      have hStep2 : AuthenticatedHistoryW24 E (.native vaultKey) masterKey b s0 s2
          laneLeaves [laneLeaves] [.deposit 1000000000, .checkpoint]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves] (fun _ => none) :=
        .checkpoint hStep1 hStepCk hCkLink
      have hSpendLink : Asq2SpendLink24 p cb cl s2 s3 q 0 := by
        obtain ⟨exec⟩ := hStepWdExec
        exact ⟨exec, W.wdMatch exec⟩
      have hExecAuth : Asq2ExecutedCallAuth24 E b s2 s3 q 0 := by
        refine ⟨hQMem, hAuth0.2.1, fun _ ver acc vec c _ _ _ hRun hDeref hVerAt hAct => ?_⟩
        have hInv : Invoked q c := ⟨ver.key, acc, vec, hRun, hDeref, hVerAt⟩
        obtain ⟨hCaller, hBytes, hLog⟩ := W.replayAgree c hInv hAct
        exact ⟨⟨hCaller, hBytes, W.payValid⟩,
          Call.recorded_of_actual hAct (hLog (E.trace b) (hOn ▸ List.take_sublist _ _))⟩
      have hStep3 := AuthenticatedHistoryW24.spend hStep2 hStepWd hSpendLink hExecAuth
        (show V2.Sound.IOP.Payment.validate (E.offer b 0).pay = some (E.offer b 0).pay.toStatement from
          W.payValid)
      exact ⟨_, _, by rw [hRunB, hEvB, hOffB]; exact hStep3⟩
    · have hRunB : E.run b = ⟨s0, s0, []⟩ := ite_eq_right hOn
      have hEvB : events b = [] := ite_eq_right hOn
      have hOffB : offers b = (fun _ => none) := by funext idx; simp [offers, hOn]
      exact ⟨fun _ => [], [], by rw [hRunB, hEvB, hOffB]; exact .nil W.noCk0 W.emptyLanes0⟩
  have hSmall : ∀ l : Fin 8, laneLeaves l = [] ∨ ∃ lf, laneLeaves l = [lf] := by
    intro l
    by_cases hl : l = 0
    · exact Or.inr ⟨pairLeafCompress24 modelPoseidon24Ops
        (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
        zeroDigest24 false, by simp [laneLeaves, singleDepositLanes24, hl]⟩
    · exact Or.inl (by simp [laneLeaves, singleDepositLanes24, hl])
  have ctx : OrderedNoteContext sparseLedgerMeter E (.native vaultKey) masterKey events offers (2 ^ 96 - 4096) 4096 :=
    { authHistory := hAuthHist
      chargeLe := fun b => by
        by_cases hOn : (E.out b).1 = trVis
        · rw [show events b = evsCommitted from ite_eq_left hOn]
          exact charge24_le_of_3event modelPoseidon24Ops 0 W.depOwner depositAmt1000 W.depAsset W.depSalt
            laneLeaves hSmall 0 pub (derivedExtW E b (offers b))
        · rw [show events b = [] from ite_eq_right hOn, charge24_empty]
          omega
      poseidon2 := sparseLedgerMeter_game modelPoseidon24Ops
      paid := sparse_paid E trVis W.trVisNe (fun _ => List.take_sublist _ _) events (fun b => derivedExtW E b (offers b))
          (fun b hNe => ite_eq_right hNe) (by omega) }
  -- 5. Invoke v2_theoremA5_pin5 directly on this nonempty 3-event native SOL experiment!
  have hA5 := v2_theoremA5_pin5 E rt ctx
  -- 6. Construct supported sample aSample and derive nonzero payout + duplicate-nullifier rejection!
  let k0 : Keys 1 := fun _ _ => 0
  let aSample : Sample Unit 1 Qpriv := ((), k0, W.wTape)
  have hSupp : aSample ∈ E.law.support := by
    unfold Experiment.law
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨(), by simp [E], ?_⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨k0, V2.ZK.mem_support_uniformOfFintype k0, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨W.wTape, V2.ZK.mem_support_uniformOfFintype W.wTape, rfl⟩
  have hOutA : (E.out aSample).1 = trVis := by
    change (V2.Sound.RO.Exchange.byteRun
      (Step3.requests trFull) Qpriv [] W.wTape).take trVis.length = trVis
    rw [W.traceRun, W.traceCut]
  have hRunA : E.run aSample = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
    ite_eq_left hOutA
  have hSpentS3 : Spent p s3 (ident q) := by
    have hNd := hA5.noDoubleSpend aSample
    have hQMem : q ∈ E.spends aSample := by
      unfold Experiment.spends; rw [hRunA]; simp [V2.Funds10.logOf, queries]
    have hOcc := (hNd.2.2 q hQMem).2
    rw [hRunA] at hOcc
    exact hOcc
  have hPaidPos : 0 < paid q.withdrawal := by
    obtain ⟨wdPlan, hWdEq, _, hAmtEq⟩ := W.qWdNative
    simp [paid, hWdEq, hAmtEq]
  have hFeePos : 0 < paid q.fee := by
    obtain ⟨feePlan, hFeeEq, _, hAmtEq⟩ := W.qFeeNative
    simp [paid, hFeeEq, hAmtEq]
  have hChronoLt : mass E.law (chronoFailure E (.native vaultKey) events offers) < 1 / (2 : ℝ) ^ 37 := by
    have hB := hA5.chronoConservation
    rw [Nat.sub_add_cancel (by omega : 4096 ≤ 2 ^ 96)] at hB
    exact hB.trans_lt chrono_bound_q96_k1_lt
  have hConcreteReplay : ∀ (aReplay : Slice AI) (m : AI),
      AccountsMatchState24 cb cl s3 aReplay →
      Slice.index_usize aReplay 0#usize = .ok m →
      m.key = q.master →
      processor.process_instruction p aReplay W.ixWd ≠ .ok (.Ok ()) := by
    obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
      m0, marker, payer, system, w', f', nf, serial, len, ret, bytes, root, idx, calls⟩ :=
      terminal_calls_exact (by
        have hDisp := process_instruction_complete_dispatch _ _ _ hProcWd
        have hRoute := dispatch_pool_instruction_v1_exact _ _ _ hDisp.2.1 hDisp.2.2
        rw [W.wdMagic] at hRoute
        obtain ⟨clk', r', ⟨⟩, hClk', hR', hTerm⟩ := hRoute
        cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.1.symm.trans hClk'))
        cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hR'))
        exact hTerm)
    obtain ⟨he, _⟩ := W.wdLink n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
      m0 marker payer system w' f' nf serial len ret bytes root idx calls
    cases he
    obtain ⟨hN, hReqB, _, _, _, _, _, hDecReq, _, _, _, _, _, _, _, _, _, _, _, hNf, hSer, _, _, _, _, _⟩ := calls
    intro aReplay m hEntR hMR hMasterR
    exact duplicate_nullifier_rejected_by_process_instruction sdk hSpentS3
      hEntR W.wdMagic hN hReqB hDecReq hNf hSer hMR hMasterR
  refine ⟨E, events, offers, aSample, rfl, rfl, hSupp, by rw [hRunA], hProcDep, hProcCk, hProcWd,
    W.cash0, W.cash1, W.cash3, W.recipientPaid, hPaidPos, hFeePos, hSpentS3, hConcreteReplay, ?_, ?_, hA5, hChronoLt⟩
  · intro aReplay ixReplay n reqBytes req nf m hEntR hMagR hNR hSliceR hDecR hNfR hEncR hMR hMasterR
    exact duplicate_nullifier_rejected_by_process_instruction sdk hSpentS3
      hEntR hMagR hNR hSliceR hDecR hNfR hEncR hMR hMasterR
  · intro s4 qReplay hIdentEq
    exact duplicate_nullifier_rejected_by_processAtW24 sdk (hIdentEq.symm ▸ hSpentS3)

/-! ## 6. Non-Vacuous, Constructed `v2_theoremB6_pin5` Witness on PIN-5 Step 3 (ZERO `hExec`, ZERO `hPres`) -/

/-- Two-slot literal extraction program `Extract10.Code 2` returning `x0` on slot `0` and
`x1` on slot `1`. -/
def literal2 (x0 x1 : Key) : Extract10.Code 2 :=
  ⟨[⟨0, false, .lit x0⟩, ⟨1, false, .lit x1⟩], fun i => if i = 0 then 0 else 1⟩

/-- Constant literal extraction program `Extract10.Code 2` returning `x` on both slots. -/
def literalConst2 (x : Key) : Extract10.Code 2 :=
  ⟨[⟨0, false, .lit x⟩], fun _ => 0⟩

private theorem bill_literalConst2 (x : Key) : Extract10.bill (literalConst2 x).body = 128 := rfl

private theorem bill_literal2 (x0 x1 : Key) : Extract10.bill (literal2 x0 x1).body = 256 := rfl

private theorem read_literalConst2 (x : Key) {h : ℕ} (p : Fin h → Extract10.Port) (i : Fin 2) :
    Extract10.read (literalConst2 x) p i = x := rfl

private theorem read_literal2_zero (x0 x1 : Key) {h : ℕ} (p : Fin h → Extract10.Port) :
    Extract10.read (literal2 x0 x1) p ⟨0, by decide⟩ = x0 := rfl

private theorem read_literal2_one (x0 x1 : Key) {h : ℕ} (p : Fin h → Extract10.Port) :
    Extract10.read (literal2 x0 x1) p ⟨1, by decide⟩ = x1 := rfl

/-- Standard linear single-target Poseidon2-24 assumptions for the two-offer genesis-to-Step-3
chain (`t = 384`, `overhead 1 2 = 288`, `384 + 288 = 672`). -/
structure Poseidon2W24Pair (schedule : Schedule 1 1) (salt0 : Key) : Prop where
  pre : Extract10.Pre owner (384 + Extract10.overhead 1 2)
    (level (384 + Extract10.overhead 1 2))
  prf : Extract10.PRF Extract10.family (384 + Extract10.overhead 1 2)
    (level (384 + Extract10.overhead 1 2))
  collision : Experiment.NullifierGameD1 schedule 0 Qpriv 2 384

/-- Genesis-to-Step-3 prefix (`s0` at `cash = 0` → `AS2D 1000` → `AS2C ck0` → `ASQ2` Step 2
transfer `600 + 363 + 37` → `AS2C ck1` → `SPL-R4` external credit `+7,000` → `initial s` at
`970,000`) linking genesis to the concrete Step 3 pre-state `initial s` (`chain_summary.json`).
Witness-only and isolated inside `funds11/NonVacuity.lean`. -/
structure Step12Prefix {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    (s : PoolPubkeyBytesRow) (incinerator : PK) : Type where
  s0 : State
  s1 : State
  s2 : State
  s3 : State
  s4 : State
  qTransfer : Query
  depOwner : Digest24
  depAsset : M24
  depSalt : Digest24
  payT : V2.Sound.IOP.Payment.Public
  envT : V2.Sound.RO.Exchange.Strict.Run.Envelope
  proofT : V2.Sound.RO.Exchange.Bytes
  payTValid : V2.Sound.IOP.Payment.validate payT = some payT.toStatement
  payTSerial : payT.nullifier = nf (joinInput key depSalt)
  noCk0 : NoPoolCheckpointsAt24 (pk s program) s0
  emptyLanes0 : EmptyPoolLanesAt24 (pk s program) (keys s).master s0
  shape0 : (step3CustodySpec s incinerator).invariant s0
  cash0 : cash ⟨(keys s).vault, false⟩ s0 = 0
  stepDep : processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
    cb cl s0 s1 (.deposit 1000000)
  stepCk0 : processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
    cb cl s1 s2 .checkpoint
  stepTransfer : processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
    cb cl s2 s3 (.spend qTransfer)
  stepCk1 : processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
    cb cl s3 s4 .checkpoint
  stepNonPoolAtom : AtomPoolOwnerWriteRow24 (pk s program) s4 (initial s)
  stepNonPoolNoForge : NonPoolNoPoolOwnedForgeRow24 (pk s program) s4 (initial s)
  stepNonPoolSpl : SplR4_NonPoolSplTokenCustody24 (pk s program) (pk s pk_token) (keyAt s 6)
    incinerator (step3SplSpec s) (copyAt s 12) s4 (initial s)
  stepNonPoolMintDec : NonPoolSplMintDecimalsRow24 (pk s pk_token) (step3SplSpec s) s4 (initial s)
  qTMaster : qTransfer.master = (keys s).master
  qTNeStep3 : qTransfer ≠ withdrawal (keys s)
  depMatch : ∀ exec : As2dExecution24 (pk s program) cb cl s0 s1 1000000,
    exec.masterAI.key = (keys s).master ∧
    exec.dep.lane_id.val = 0 ∧
    exec.dep.amount.val = depositAmt1000.val ∧
    Poseidon24Ref.digest24OfArray exec.dep.owner_key = depOwner ∧
    (exec.inputs.master.identity.asset_id.val : M24) = depAsset ∧
    v2FaerieSaltSpec.depositSalt 0 exec.inputs.lane.tree.next_leaf_index.val = depSalt
  ck0Match : ∀ exec : As2cExecution24 (pk s program) cb cl s1 s2,
    exec.mAI.key = (keys s).master
  transferMatch : ∀ exec : Asq2Execution24 (pk s program) cb cl s2 s3 qTransfer,
    exec.lane.lane_id.val = 3
  ck1Match : ∀ exec : As2cExecution24 (pk s program) cb cl s3 s4,
    exec.mAI.key = (keys s).master
  transferReplay : ∀ c, Invoked qTransfer c → c.actual →
    V2.Refine.Iff.CommonCaller c.pub (some c.slices) payT envT ∧
    V2.Refine.bytes c.proof.val = proofT ∧
    ∀ tr, List.Sublist frozenTrace tr → c.logged tr

theorem chrono_bound_q96_k2_lt :
    starkTerm Qpriv 2 + shaTerm Qpriv + epsP2Coll24Real (2 ^ 96) < 1 / (2 : ℝ) ^ 37 := by
  have hDiff : starkTerm Qpriv 2 = starkTerm Qpriv 1 + (2 : ℝ) ^ (-(267 : ℝ) / 2) := by
    unfold starkTerm; ring
  have hSub : (2 : ℝ) ^ (-(267 : ℝ) / 2) < 1 / (2 : ℝ) ^ 133 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(267 : ℝ) / 2 < -133)
    norm_num [Real.rpow_neg] at h ⊢; exact h
  have hSmaller : (2 : ℝ) ^ (-(668 : ℝ) / 5) < 3 / (4 * (2 : ℝ) ^ 133) := by
    have h : (2 : ℝ) ^ (-(668 : ℝ) / 5) < (2 : ℝ) ^ (-(267 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have sq : ((2 : ℝ) ^ (-(267 : ℝ) / 2)) ^ 2 = 1 / (2 : ℝ) ^ 267 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(267 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg]
    apply h.trans
    by_contra! bad
    have := pow_le_pow_left₀ (by positivity) bad 2
    rw [sq] at this
    rw [show 267 = 133 + 134 by decide, pow_add] at this
    norm_num at this
  have hSha : shaTerm Qpriv < 1 / (2 : ℝ) ^ 62 := by
    unfold shaTerm Qpriv; rw [Nat.choose_two_right]; norm_num
  have hP2 : epsP2Coll24Real (2 ^ 96) < 1 / (2 : ℝ) ^ 112 :=
    epsPairLeaf24_numerical.2.2.2.2.2.2.1
  rw [hDiff]; unfold starkTerm
  simp only [Qpriv, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at *
  linarith only [hSmaller, hSub, hSha, hP2]

theorem redirect_bound_q96_k2_384 :
    starkTerm Qpriv 2 + shaTerm Qpriv + 3 * level (384 + Extract10.overhead 1 2) <
      1 / (2 : ℝ) ^ 36 := by
  have hST : starkTerm Qpriv 2 + shaTerm Qpriv < 1 / (2 : ℝ) ^ 37 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (epsP2Coll24Real_nonneg (2 ^ 96)))
      chrono_bound_q96_k2_lt
  have hLvl : level (384 + Extract10.overhead 1 2) ≤ 672 / (2 : ℝ) ^ 128 := by
    unfold level Extract10.overhead
    exact (min_le_right (1 : ℝ) _).trans (by norm_num)
  have h128 : 3 * (672 / (2 : ℝ) ^ 128) < 1 / (2 : ℝ) ^ 37 := by norm_num
  have h36 : (1 : ℝ) / (2 : ℝ) ^ 37 + 1 / (2 : ℝ) ^ 37 = 1 / (2 : ℝ) ^ 36 := by norm_num
  linarith only [hST, hLvl, h128, h36]

/-- **Non-Vacuous, Constructed `v2_theoremB6_pin5` Witness on the Real `V2-PIN-5` Step 3 SPL Withdrawal**:
eliminates `hExec` (fixes the ONE concrete post-state `t` constructed by `jointWithdrawalClosed`),
eliminates `hPres` (derives `SplVaultShape24` directly from `SPL-R2`, `UnseededWritableFrameRow24`,
and `SPL-R3` on `before_vault → midVault → after_vault`), and **CONSTRUCTS**:
- the `Experiment` `F : Experiment R I V 1 1 Qpriv 2` (from genesis `s0` through Step 1/2 and the
  constructed Step 3 withdrawal at concrete post-state `t`),
- `CF : F.Coupling` (from `C0 : E0.Coupling`),
- `A : F.SerialReduction 384` (from `literalConst2 key` and `literal2 pre.depSalt salt`),
- `crypto : F.GamesFor A` (from `Poseidon2W24Pair E0.schedule pre.depSalt`),
- `rt : PhysicalRuntime F spec` (from `Step12Prefix`, constructed Step 3 `processAtPhysicalW24`,
  and `Agreement (keys s)`),
- `ctx : OrderedNoteContext F spec (keys s).master events offers (2^96 - 8192) 8192`
  (from `AuthenticatedHistoryW24`, proved `chargeLe ≤ 8192`, and `Poseidon2OptionB3Bound`),
and invokes `v2_theoremB6_pin5 F rt ctx CF A crypto` directly, alongside direct duplicate-nullifier
replay rejection at `t`. -/
theorem nonvacuity_theoremB6_V2_step3_pin5
    {R I V : Type} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb clk rent}
    (E0 : Experiment R I V 1 1 Qpriv 2)
    (s : PoolPubkeyBytesRow) (h : Handles cb cl)
    {incinerator : PK} (hInc : keyAt s 14 ≠ incinerator)
    {H : V2.Sound.RO.Exchange.Bytes → V2.Refine.Block}
    (specSha : V2.Refine.SHA (extendLog H))
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (x : Checks (pk s program) (inputs s h) clk rent (keys s))
    (lay : x.layout = layout s) (len : x.len = some 48#usize)
    (run : adapter s h) (o : Operations s h)
    (vLane : ∃ r back, _root_.solana_account_info.AccountInfo.try_borrow_data (readonlyInfo s h 2) =
      .ok (.Ok r, back) ∧ core.cell.Ref.Insts.CoreOpsDerefDeref.deref r = .ok data2.to_slice)
    (agree : Agreement (keys s))
    (pre : Step12Prefix (cb := cb) (cl := cl) s incinerator)
    (C0 : E0.Coupling)
    (r0 : R) (hr0 : r0 ∈ E0.coins.support) (w0 : V2.Sound.RO.Exchange.Words Qpriv)
    (hCommit0 : (E0.out (r0, fun _ => key, w0)).1 = frozenTrace)
    (p2Pair : Poseidon2W24Pair E0.schedule pre.depSalt) :
    ∃ (t : State)
      (F : Experiment R I V 1 1 Qpriv 2)
      (events : Sample R 1 Qpriv → List LedgerEvent24)
      (offers : Sample R 1 Qpriv → Nat → Option (Fin 2))
      (hPid : F.pool.pid = pk s program),
      let spec : VaultCustodySpec F.pool.pid := hPid ▸ step3CustodySpec s incinerator
      let aSample : Sample R 1 Qpriv := (r0, fun _ => key, w0)
      Asq2VerifierCpiRow24 (inputs s h) (layout s) request.to_slice response.to_slice ∧
      TheoremB6Result F spec events offers (2 ^ 96 - 8192) 8192 384 ∧
      aSample ∈ F.law.support ∧
      (F.run aSample).events =
        [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint, .spend (withdrawal (keys s))] ∧
      processor.process_instruction (pk s program) (inputs s h) instruction = .ok (.Ok ()) ∧
      processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator) cb cl (initial s) t
        (.spend (withdrawal (keys s))) ∧
      F.authorised aSample (withdrawal (keys s)) 1 ∧
      cash F.pool.vault pre.s0 = 0 ∧
      cash F.pool.vault (initial s) = 970000 ∧
      cash F.pool.vault (physical s (middle s)) = 720000 ∧
      cash F.pool.vault t = 683000 ∧
      mass F.law F.starkFailure < 1 / (2 : ℝ) ^ 37 ∧
      mass F.law (chronoFailure F spec events offers) < 1 / (2 : ℝ) ^ 37 ∧
      mass F.law F.redirect < 1 / (2 : ℝ) ^ 36 ∧
      Spent (pk s program) t (ident (withdrawal (keys s))) ∧
      -- Concrete replayed-instruction rejection (replaying Step 3 `instruction` against `t`):
      (∀ (aReplay : Slice AI) (m : AI),
        AccountsMatchState24 cb cl t aReplay →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = (withdrawal (keys s)).master →
        processor.process_instruction (pk s program) aReplay instruction ≠ .ok (.Ok ())) ∧
      (∀ (aReplay : Slice AI) (ixReplay : Bytes) (n : Usize) (reqBytes : Bytes)
          (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
          (nf : Array U32 10#usize) (m : AI),
        AccountsMatchState24 cb cl t aReplay →
        classifyPoolMagic ixReplay = .asq2 →
        aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n →
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          ixReplay { «end» := n } = .ok reqBytes →
        aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes =
          .ok (.Ok req) →
        aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf →
        aspis_statement.poseidon24.encode_digest24_canonical nf = .ok (withdrawal (keys s)).serial →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = (withdrawal (keys s)).master →
        processor.process_instruction (pk s program) aReplay ixReplay ≠ .ok (.Ok ())) := by
  -- 1. Construct concrete Step 3 post-state t and derived SPL processAtPhysicalW24 (zero hPres)
  obtain ⟨t, hCpiRow3, hProc3, hPhysStep3, _, hShapeT, hAcc3, hCashInit, hCashMid, hCashT⟩ :=
    inhabited_spl_processAtPhysicalW24_step3 s h hInc sdk clock x lay len run o vLane
  -- 2. Construct the full PhysicalHistoryW24 from genesis pre.s0 to concrete post-state t
  let spec : VaultCustodySpec (pk s program) := step3CustodySpec s incinerator
  have hFullHist : PhysicalHistoryW24 (pk s program) (keyAt s 6) spec cb cl pre.s0 t
      [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint, .spend (withdrawal (keys s))] :=
    .poolRoot pre.stepDep
      (.poolRoot pre.stepCk0
        (.poolRoot pre.stepTransfer
          (.poolRoot pre.stepCk1
            (.nonPool pre.stepNonPoolAtom pre.stepNonPoolNoForge ⟨pre.stepNonPoolSpl, pre.stepNonPoolMintDec⟩
              (.poolRoot hPhysStep3 (.nil t))))))
  -- 3. CONSTRUCT the Experiment F (fixes the ONE concrete post-state t; preserves E0.Coupling)
  let F : Experiment R I V 1 1 Qpriv 2 :=
    { E0 with
      pool := ⟨pk s program, keyAt s 6, cb, rb, cl, ⟨(keys s).vault, false⟩⟩
      build := fun pub =>
        let pl := E0.build pub
        { pl with submit := fun view i =>
            if i = 0 then { pl.submit view i with pay := pre.payT, env := pre.envT, proof := pre.proofT }
            else { pl.submit view i with pay := fixturePay, env := fixtureEnv, proof := fixtureProofBytes } }
      execution := fun out =>
        if out.1 = frozenTrace then
          ⟨pre.s0, t,
            [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint, .spend (withdrawal (keys s))]⟩
        else ⟨pre.s0, pre.s0, []⟩ }
  -- 4. CONSTRUCT CF : F.Coupling directly from C0 : E0.Coupling
  have CF : F.Coupling :=
    ⟨C0.honest, ⟨rfl, C0.model.seedLaw, C0.model.seedEntropy, C0.model.rustMasked⟩, C0.marginal, C0.asks⟩
  -- 5. CONSTRUCT PhysicalRuntime F spec (deriving replay from Agreement + pre.transferReplay)
  have hStep3Agree : Agreement (keys s) := agree
  have rt : PhysicalRuntime F spec :=
    { vaultEq := rfl
      valid := step3SplSpec_valid s hInc
      inv0 := fun b => by
        change spec.invariant (if (E0.out b).1 = frozenTrace then (⟨pre.s0, t, _⟩ : Execution)
          else ⟨pre.s0, pre.s0, []⟩).initial
        split_ifs <;> exact pre.shape0
      sdk := sdk
      alloc := valloc
      history := fun b => by
        change PhysicalHistoryW24 (pk s program) (keyAt s 6) spec cb cl
          (if (E0.out b).1 = frozenTrace then (⟨pre.s0, t, _⟩ : Execution) else ⟨pre.s0, pre.s0, []⟩).initial
          (if (E0.out b).1 = frozenTrace then (⟨pre.s0, t, _⟩ : Execution) else ⟨pre.s0, pre.s0, []⟩).final
          (if (E0.out b).1 = frozenTrace then (⟨pre.s0, t, _⟩ : Execution) else ⟨pre.s0, pre.s0, []⟩).events
        split_ifs
        · exact hFullHist
        · exact .nil pre.s0
      replay := fun b q hMem c hInv hAct => by
        have hSub : (F.out b).1.Sublist (F.trace b) := CF.asks b
        have hSel : (F.out b).1 = frozenTrace ∧ (q = pre.qTransfer ∨ q = withdrawal (keys s)) := by
          unfold Experiment.spends Experiment.run at hMem
          change q ∈ V2.Funds10.logOf (if (F.out b).1 = frozenTrace then
            (⟨pre.s0, t, [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint,
              .spend (withdrawal (keys s))]⟩ : Execution)
            else ⟨pre.s0, pre.s0, []⟩).events at hMem
          split_ifs at hMem with hOn
          · refine ⟨hOn, ?_⟩
            simp [V2.Funds10.logOf, queries] at hMem
            exact hMem
          · simp [V2.Funds10.logOf] at hMem
        obtain ⟨hOn, rfl | rfl⟩ := hSel
        · obtain ⟨hCaller, hBytes, hLog⟩ := pre.transferReplay c hInv hAct
          exact ⟨0, ⟨hCaller, hBytes, pre.payTValid⟩, hLog (F.trace b) (hOn ▸ hSub)⟩
        · obtain ⟨hCaller, hBytes⟩ := hStep3Agree c hInv
          have hSeen := all_requests specSha valloc (agrees H) clean
            (accepted valloc) hStep3Agree hInv
          have hIncl : List.Sublist frozenTrace (F.trace b) := hOn ▸ hSub
          have hLog : c.logged (F.trace b) := by
            refine ⟨extendLog H, specSha, ?_⟩
            intro p' hp'
            have hSame : (F.trace b).lookup (V2.Refine.keyBytes p') =
                some (V2.Refine.value (extendLog H (V2.Refine.keyBytes p'))) :=
              lookup_eq_some_of_mem_consistent
                (byteRun_consistent _ _ _) (hIncl.subset (hSeen _ hp'))
            have hBack : V2.Refine.fromDigest (V2.Refine.value (extendLog H (V2.Refine.keyBytes p'))) =
                extendLog H (V2.Refine.keyBytes p') :=
              V2.Refine.value_inj (V2.Refine.fromDigest_value _)
            rw [recordedHandler, hSame,
              show V2.Refine.syscall p' = Result.ok (extendLog H (V2.Refine.keyBytes p'))
                from specSha p']
            simp only [hBack]
          exact ⟨1, ⟨hCaller, hBytes, fixture_payment_validate⟩, hLog⟩ }
  -- 6. CONSTRUCT A : F.SerialReduction 384 (zero assumed reduction)
  let A : F.SerialReduction 384 :=
    { code := fun _ _ => literalConst2 key
      salt := fun _ _ => literal2 pre.depSalt salt
      cost := fun _ _ => Nat.le_refl 384
      serialEq := fun b q i _ _ _ _ _ => by
        fin_cases i
        · have hCand : Experiment.candidate (fun _ _ => literalConst2 key)
              (fun _ _ => literal2 pre.depSalt salt) b ⟨0, by decide⟩ = joinInput key pre.depSalt := by
            funext j
            unfold Experiment.candidate joinInput
            dsimp only
            by_cases hj : j.val < 10
            · simp only [hj, ↓reduceDIte]
              exact congrFun (read_literalConst2 key (Extract10.family ∘ b.2.1) ⟨0, by decide⟩) ⟨j.val, hj⟩
            · simp only [hj, ↓reduceDIte]
              exact congrFun (read_literal2_zero pre.depSalt salt (Extract10.family ∘ b.2.1)) ⟨j.val - 10, by omega⟩
          rw [hCand]
          exact pre.payTSerial.symm
        · have hCand : Experiment.candidate (fun _ _ => literalConst2 key)
              (fun _ _ => literal2 pre.depSalt salt) b ⟨1, by decide⟩ = joinInput key salt := by
            funext j
            unfold Experiment.candidate joinInput
            dsimp only
            by_cases hj : j.val < 10
            · simp only [hj, ↓reduceDIte]
              exact congrFun (read_literalConst2 key (Extract10.family ∘ b.2.1) ⟨1, by decide⟩) ⟨j.val, hj⟩
            · simp only [hj, ↓reduceDIte]
              exact congrFun (read_literal2_one pre.depSalt salt (Extract10.family ∘ b.2.1)) ⟨j.val - 10, by omega⟩
          rw [hCand]
          exact serial_eq.trans paymentSerial.symm }
  -- 7. CONSTRUCT crypto : F.GamesFor A directly from Poseidon2W24Pair (zero assumed GamesFor)
  have crypto : F.GamesFor A := by
    have hz : F.target = 0 := Subsingleton.elim _ _
    refine ⟨p2Pair.pre, p2Pair.prf, ?_⟩
    rw [hz]
    exact p2Pair.collision
  -- 8. CONSTRUCT ctx : OrderedNoteContext F spec (keys s).master events offers (2^96 - 8192) 8192
  let lanes0 : Fin 8 → List Digest24 :=
    singleDepositLanes24 pre.depOwner depositAmt1000 pre.depAsset pre.depSalt
  let pubT : PublicPayment24 := publicPaymentOfValidated pre.payT _ pre.payTValid
  let pubW : PublicPayment24 := publicPaymentOfValidated fixturePay _ fixture_payment_validate
  let lanes1 : Fin 8 → List Digest24 :=
    match terminalPairLeaf24 modelPoseidon24Ops pubT with
    | some lf => Function.update lanes0 3 (lanes0 3 ++ [lf])
    | none => lanes0
  let evsCommitted : List LedgerEvent24 :=
    [.deposit 0 pre.depOwner depositAmt1000 pre.depAsset pre.depSalt,
     .checkpoint lanes0,
     .terminal 3 pubT,
     .checkpoint lanes1,
     .terminal 3 pubW]
  let events : Sample R 1 Qpriv → List LedgerEvent24 :=
    fun b => if (F.out b).1 = frozenTrace then evsCommitted else []
  let offers : Sample R 1 Qpriv → Nat → Option (Fin 2) :=
    fun b idx =>
      if (F.out b).1 = frozenTrace then
        if idx = 2 then some 0 else if idx = 4 then some 1 else none
      else none
  have hPreDepExec := as2d_execution_of_processAtPhysicalW24 pre.stepDep
  have hPreCk0Exec := as2c_execution_of_processAtPhysicalW24 pre.stepCk0
  have hPreTrExec := asq2_execution_of_processAtPhysicalW24 sdk pre.stepTransfer
  have hPreCk1Exec := as2c_execution_of_processAtPhysicalW24 pre.stepCk1
  have hStep3Exec := asq2_execution_of_processAtPhysicalW24 sdk hPhysStep3
  have hAuthHist : ∀ b, ∃ lanes cks,
      AuthenticatedHistoryW24 F spec (keys s).master b (F.run b).initial (F.run b).final
        lanes cks (F.run b).events (events b) (offers b) := by
    intro b
    by_cases hOn : (F.out b).1 = frozenTrace
    · have hRunB : F.run b = ⟨pre.s0, t,
          [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint,
           .spend (withdrawal (keys s))]⟩ := ite_eq_left hOn
      have hEvB : events b = evsCommitted := ite_eq_left hOn
      have hOffB : offers b =
          (fun idx => if idx = 4 then some 1 else if idx = 2 then some 0 else none) := by
        funext idx
        simp only [offers, hOn, ↓reduceIte]
        by_cases h4 : idx = 4 <;> by_cases h2 : idx = 2 <;> simp [h4, h2]
      have hQ0Mem : pre.qTransfer ∈ F.spends b := by
        unfold Experiment.spends; rw [hRunB]; simp [V2.Funds10.logOf, queries]
      have hQ1Mem : withdrawal (keys s) ∈ F.spends b := by
        unfold Experiment.spends; rw [hRunB]; simp [V2.Funds10.logOf, queries]
      have hAuth0 : F.authorised b pre.qTransfer 0 := by
        have hAcc0 := (physical_custody_w24 rt.sdk rt.valid (rt.inv0 b) (rt.history b)).authorisation
          pre.qTransfer hQ0Mem
        obtain ⟨c, hInv, hAct⟩ := invoked_of_accepted hAcc0
        obtain ⟨hCaller, hBytes, hLog⟩ := pre.transferReplay c hInv hAct
        exact ⟨hQ0Mem, hAcc0, c, hInv, hAct, ⟨hCaller, hBytes, pre.payTValid⟩,
          Call.recorded_of_actual hAct (hLog (F.trace b) (hOn ▸ CF.asks b))⟩
      have hAuth1 : F.authorised b (withdrawal (keys s)) 1 := by
        have hAcc1 := (physical_custody_w24 rt.sdk rt.valid (rt.inv0 b) (rt.history b)).authorisation
          (withdrawal (keys s)) hQ1Mem
        obtain ⟨c, hInv, hAct⟩ := invoked_of_accepted hAcc1
        obtain ⟨hCaller, hBytes⟩ := hStep3Agree c hInv
        have hSeen := all_requests specSha valloc (agrees H) clean
          (accepted valloc) hStep3Agree hInv
        have hIncl : List.Sublist frozenTrace (F.trace b) := hOn ▸ CF.asks b
        have hLog : c.logged (F.trace b) := by
          refine ⟨extendLog H, specSha, ?_⟩
          intro p' hp'
          have hSame : (F.trace b).lookup (V2.Refine.keyBytes p') =
              some (V2.Refine.value (extendLog H (V2.Refine.keyBytes p'))) :=
            lookup_eq_some_of_mem_consistent
              (byteRun_consistent _ _ _) (hIncl.subset (hSeen _ hp'))
          have hBack : V2.Refine.fromDigest (V2.Refine.value (extendLog H (V2.Refine.keyBytes p'))) =
              extendLog H (V2.Refine.keyBytes p') :=
            V2.Refine.value_inj (V2.Refine.fromDigest_value _)
          rw [recordedHandler, hSame,
            show V2.Refine.syscall p' = Result.ok (extendLog H (V2.Refine.keyBytes p'))
              from specSha p']
          simp only [hBack]
        exact ⟨hQ1Mem, hAcc1, c, hInv, hAct, ⟨hCaller, hBytes, fixture_payment_validate⟩,
          Call.recorded_of_actual hAct hLog⟩
      have hLanes0 : Function.update (fun _ : Fin 8 => ([] : List Digest24)) 0
          ([] ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment pre.depOwner (depositAmt1000.val : M24) pre.depAsset pre.depSalt)
            zeroDigest24 false]) = lanes0 := by
        funext l
        by_cases hl : l = 0
        · subst hl; simp [lanes0, singleDepositLanes24]
        · simp [lanes0, singleDepositLanes24, hl]
      have hDepLink : As2dDepositLink24 spec cb cl (keys s).master pre.s0 pre.s1 1000000
          0 pre.depOwner depositAmt1000 pre.depAsset pre.depSalt := by
        obtain ⟨exec⟩ := hPreDepExec
        obtain ⟨hMKey, hL, hA, hO, hAsset, hSalt⟩ := pre.depMatch exec
        have hAmt : 1000000 = depositAmt1000.val * spec.unitScale := by
          change 1000000 = 1000 * splUnitScale 6#u8
          unfold splUnitScale; norm_num
        exact ⟨exec, hMKey, hL, hA, hO, hAsset, hSalt, hAmt⟩
      have hS1 : AuthenticatedHistoryW24 F spec (keys s).master b pre.s0 pre.s1
          lanes0 [] [.deposit 1000000]
          [.deposit 0 pre.depOwner depositAmt1000 pre.depAsset pre.depSalt] (fun _ => none) := by
        have h0 := AuthenticatedHistoryW24.deposit (E := F) (spec := spec)
          (masterKey := (keys s).master) (sSample := b) (sInit := pre.s0)
          (laneId := 0) (owner := pre.depOwner) (val := depositAmt1000) (assetId := pre.depAsset) (salt := pre.depSalt)
          (.nil pre.noCk0 pre.emptyLanes0) pre.stepDep hDepLink
        rw [hLanes0] at h0
        exact h0
      have hCk0Link : As2cCheckpointLink24 (pk s program) cb cl (keys s).master pre.s1 pre.s2 := by
        obtain ⟨exec⟩ := hPreCk0Exec
        exact ⟨exec, pre.ck0Match exec⟩
      have hS2 : AuthenticatedHistoryW24 F spec (keys s).master b pre.s0 pre.s2
          lanes0 [lanes0] [.deposit 1000000, .checkpoint]
          [.deposit 0 pre.depOwner depositAmt1000 pre.depAsset pre.depSalt, .checkpoint lanes0] (fun _ => none) :=
        .checkpoint hS1 pre.stepCk0 hCk0Link
      have hTrSpendLink : Asq2SpendLink24 (pk s program) cb cl pre.s2 pre.s3
          pre.qTransfer 3 := by
        obtain ⟨exec⟩ := hPreTrExec
        exact ⟨exec, pre.transferMatch exec⟩
      have hTrExecAuth : Asq2ExecutedCallAuth24 F b pre.s2 pre.s3 pre.qTransfer 0 := by
        refine ⟨hQ0Mem, hAuth0.2.1, fun _ ver acc vec c _ _ _ hRun hDeref hVerAt hAct => ?_⟩
        obtain ⟨hCaller, hBytes, hLog⟩ := pre.transferReplay c ⟨ver.key, acc, vec, hRun, hDeref, hVerAt⟩ hAct
        exact ⟨⟨hCaller, hBytes, pre.payTValid⟩,
          Call.recorded_of_actual hAct (hLog (F.trace b) (hOn ▸ CF.asks b))⟩
      have hS3 := AuthenticatedHistoryW24.spend hS2 pre.stepTransfer hTrSpendLink hTrExecAuth
        (show V2.Sound.IOP.Payment.validate (F.offer b 0).pay = some (F.offer b 0).pay.toStatement from
          pre.payTValid)
      have hCk1Link : As2cCheckpointLink24 (pk s program) cb cl (keys s).master pre.s3 pre.s4 := by
        obtain ⟨exec⟩ := hPreCk1Exec
        exact ⟨exec, pre.ck1Match exec⟩
      have hS4 : AuthenticatedHistoryW24 F spec (keys s).master b pre.s0 pre.s4
          lanes1 [lanes0, lanes1]
          [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint]
          [.deposit 0 pre.depOwner depositAmt1000 pre.depAsset pre.depSalt,
           .checkpoint lanes0, .terminal 3 pubT, .checkpoint lanes1]
          (fun idx => if idx = 2 then some 0 else none) :=
        .checkpoint hS3 pre.stepCk1 hCk1Link
      have hS4b : AuthenticatedHistoryW24 F spec (keys s).master b pre.s0 (initial s)
          lanes1 [lanes0, lanes1]
          [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint]
          [.deposit 0 pre.depOwner depositAmt1000 pre.depAsset pre.depSalt,
           .checkpoint lanes0, .terminal 3 pubT, .checkpoint lanes1]
          (fun idx => if idx = 2 then some 0 else none) :=
        .nonPool hS4 pre.stepNonPoolAtom pre.stepNonPoolNoForge ⟨pre.stepNonPoolSpl, pre.stepNonPoolMintDec⟩
      have hStep3SpendLink : Asq2SpendLink24 (pk s program) cb cl (initial s) t
          (withdrawal (keys s)) 3 := by
        obtain ⟨exec⟩ := hStep3Exec
        have hBindInv : ∀ {α β : Type} {m : Result α} {f : α → Result β} {b : β},
            (do let x ← m; f x) = Result.ok b → ∃ a, m = Result.ok a ∧ f a = Result.ok b := by
          intro α β m f b hEq
          cases hm : m.match with
          | ok a =>
            have hm' : m = .ok a := Result.match.isOk.mp hm
            exact ⟨a, hm', by rw [hm', Aeneas.Std.bind_ok] at hEq; exact hEq⟩
          | vis e k =>
            have hm' : m = .vis e k := Result.match.isVis.mp hm
            rw [hm', Aeneas.Std.bind_vis] at hEq; simp at hEq
          | div =>
            have hm' : m = .div := Result.match.isDiv.mp hm
            rw [hm', Aeneas.Std.bind_div] at hEq; simp at hEq
        have hErrNeOk : ∀ {α ε : Type} {e : ε} {v : α},
            (Result.ok (core.result.Result.Err e) : Result (core.result.Result α ε)) ≠
              .ok (.Ok v) := by
          intro α ε e v hEq
          have h1 := Result.ok_injective hEq
          cases h1
        have hReqEq : exec.req = x.req :=
          core.result.Result.Ok.inj (Result.ok_injective (exec.decReq.symm.trans x.decoded))
        have hNf3 : ∀ expLane,
            aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24 nf =
              .ok (.Ok expLane) →
            expLane = 3#u8 := by
          intro expLane hLane
          unfold aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24 at hLane
          obtain ⟨bCan, _, hLane⟩ := hBindInv hLane
          cases bCan with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hLane
            exact False.elim (hErrNeOk hLane)
          | true =>
            simp only [↓reduceIte] at hLane
            have hZ : Array.index_usize nf 0#usize = .ok 2109873211#u32 := rfl
            rw [hZ, bind_ok] at hLane
            simp only [lift, bind_ok] at hLane
            have hEq := core.result.Result.Ok.inj (Result.ok_injective hLane)
            rw [← hEq]
            apply UScalar.val_eq_imp
            decide
        have hOut3 : x.req.output_lane = 3#u8 := by
          have hIn := x.inputs
          unfold decode_and_validate_inputs_w24 at hIn
          dsimp only at hIn
          by_cases hLen4 : Slice.len (inputs s h) < 4#usize
          · rw [ite_eq_left hLen4] at hIn; exact False.elim (hErrNeOk hIn)
          · rw [ite_eq_right hLen4] at hIn
            obtain ⟨_, _, hIn⟩ := hBindInv hIn
            obtain ⟨b0, _, hIn⟩ := hBindInv hIn
            cases b0 with
            | true =>
              simp only [↓reduceIte] at hIn
              obtain ⟨_, _, hIn⟩ := hBindInv hIn
              exact False.elim (hErrNeOk hIn)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hIn
              obtain ⟨nf0, hNf0, hIn⟩ := hBindInv hIn
              cases Result.ok_injective (x.serial.symm.trans hNf0)
              obtain ⟨r0, hr0, hIn⟩ := hBindInv hIn
              obtain ⟨r1, hr1, hIn⟩ := hBindInv hIn
              cases r0 with
              | Err e0 =>
                unfold core.result.Result.map_err at hr1
                obtain ⟨pe0, _, hr1⟩ := hBindInv hr1
                cases Result.ok_injective hr1
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hIn
                obtain ⟨_, _, hIn⟩ := hBindInv hIn
                exact False.elim (hErrNeOk hIn)
              | Ok expLane =>
                have hExp3 : expLane = 3#u8 := hNf3 expLane hr0
                subst hExp3
                unfold core.result.Result.map_err at hr1
                cases Result.ok_injective hr1
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hIn
                by_cases hNe3 : x.req.output_lane ≠ 3#u8
                · have hBne : (x.req.output_lane != 3#u8) = true := bne_iff_ne.mpr hNe3
                  rw [ite_eq_left hBne] at hIn
                  obtain ⟨_, _, hIn⟩ := hBindInv hIn
                  exact False.elim (hErrNeOk hIn)
                · push Not at hNe3; exact hNe3
        have hLane3 : exec.lane.lane_id.val = 3 := by
          rw [exec.laneIdEq, hReqEq, hOut3]; rfl
        exact ⟨exec, hLane3⟩
      have hStep3ExecAuth : Asq2ExecutedCallAuth24 F b (initial s) t (withdrawal (keys s)) 1 := by
        refine ⟨hQ1Mem, hAuth1.2.1, fun _ ver acc vec c _ _ _ hRun hDeref hVerAt hAct => ?_⟩
        have hInv : Invoked (withdrawal (keys s)) c := ⟨ver.key, acc, vec, hRun, hDeref, hVerAt⟩
        obtain ⟨hCaller, hBytes⟩ := hStep3Agree c hInv
        have hSeen := all_requests specSha valloc (agrees H) clean
          (accepted valloc) hStep3Agree hInv
        have hIncl : List.Sublist frozenTrace (F.trace b) := hOn ▸ CF.asks b
        have hLog : c.logged (F.trace b) := by
          refine ⟨extendLog H, specSha, ?_⟩
          intro p' hp'
          have hSame : (F.trace b).lookup (V2.Refine.keyBytes p') =
              some (V2.Refine.value (extendLog H (V2.Refine.keyBytes p'))) :=
            lookup_eq_some_of_mem_consistent
              (byteRun_consistent _ _ _) (hIncl.subset (hSeen _ hp'))
          have hBack : V2.Refine.fromDigest (V2.Refine.value (extendLog H (V2.Refine.keyBytes p'))) =
              extendLog H (V2.Refine.keyBytes p') :=
            V2.Refine.value_inj (V2.Refine.fromDigest_value _)
          rw [recordedHandler, hSame,
            show V2.Refine.syscall p' = Result.ok (extendLog H (V2.Refine.keyBytes p'))
              from specSha p']
          simp only [hBack]
        exact ⟨⟨hCaller, hBytes, fixture_payment_validate⟩, Call.recorded_of_actual hAct hLog⟩
      have hS5 := AuthenticatedHistoryW24.spend hS4b hPhysStep3 hStep3SpendLink hStep3ExecAuth
        (show V2.Sound.IOP.Payment.validate (F.offer b 1).pay = some (F.offer b 1).pay.toStatement from
          fixture_payment_validate)
      exact ⟨_, _, by rw [hRunB, hEvB, hOffB]; exact hS5⟩
    · have hRunB : F.run b = ⟨pre.s0, pre.s0, []⟩ := ite_eq_right hOn
      have hEvB : events b = [] := ite_eq_right hOn
      have hOffB : offers b = (fun _ => none) := by funext idx; simp [offers, hOn]
      exact ⟨fun _ => [], [], by rw [hRunB, hEvB, hOffB]; exact .nil pre.noCk0 pre.emptyLanes0⟩
  have hSmall0 : ∀ l : Fin 8, lanes0 l = [] ∨ ∃ lf, lanes0 l = [lf] := by
    intro l; by_cases hl : l = 0
    · exact Or.inr ⟨pairLeafCompress24 modelPoseidon24Ops
        (modelPoseidon24Ops.noteCommitment pre.depOwner (depositAmt1000.val : M24) pre.depAsset pre.depSalt)
        zeroDigest24 false, by simp [lanes0, singleDepositLanes24, hl]⟩
    · exact Or.inl (by simp [lanes0, singleDepositLanes24, hl])
  have hSmall1 : ∀ l : Fin 8, lanes1 l = [] ∨ ∃ lf, lanes1 l = [lf] := by
    intro l
    unfold lanes1
    cases terminalPairLeaf24 modelPoseidon24Ops pubT with
    | none => exact hSmall0 l
    | some lf =>
      by_cases hl : l = 3
      · subst hl; exact Or.inr ⟨lf, by simp [lanes0, singleDepositLanes24]⟩
      · dsimp only; rw [Function.update_of_ne hl]; exact hSmall0 l
  have hFrozenNe : frozenTrace ≠ [] := by
    intro hNil
    have hLen := frozenTrace_length
    rw [hNil] at hLen
    simp at hLen
  have ctx : OrderedNoteContext sparseLedgerMeter F spec (keys s).master events offers (2 ^ 96 - 8192) 8192 :=
    { authHistory := hAuthHist
      chargeLe := fun b => by
        by_cases hOn : (F.out b).1 = frozenTrace
        · rw [show events b = evsCommitted from ite_eq_left hOn]
          exact charge24_le_of_5event modelPoseidon24Ops 0 pre.depOwner depositAmt1000 pre.depAsset
            pre.depSalt lanes0 lanes1 hSmall0 hSmall1 3 3 pubT pubW (derivedExtW F b (offers b))
        · rw [show events b = [] from ite_eq_right hOn, charge24_empty]
          omega
      poseidon2 := sparseLedgerMeter_game modelPoseidon24Ops
      paid := sparse_paid F frozenTrace hFrozenNe CF.asks events (fun b => derivedExtW F b (offers b))
          (fun b hNe => ite_eq_right hNe) (by omega) }
  -- 9. INVOKE v2_theoremB6_pin5 directly!
  have hB6 := v2_theoremB6_pin5 F rt ctx CF A crypto
  let aSample : Sample R 1 Qpriv := (r0, fun _ => key, w0)
  have hSupp : aSample ∈ F.law.support := by
    unfold Experiment.law
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨r0, hr0, ?_⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨fun _ => key, V2.ZK.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w0, V2.ZK.mem_support_uniformOfFintype w0, rfl⟩
  have hRunA : F.run aSample = ⟨pre.s0, t,
      [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint,
       .spend (withdrawal (keys s))]⟩ := ite_eq_left hCommit0
  have hQ1Mem : withdrawal (keys s) ∈ F.spends aSample := by
    unfold Experiment.spends; rw [hRunA]; simp [V2.Funds10.logOf, queries]
  have hAuth1A : F.authorised aSample (withdrawal (keys s)) 1 := by
    have hAcc1 := (physical_custody_w24 rt.sdk rt.valid (rt.inv0 aSample) (rt.history aSample)).authorisation
      (withdrawal (keys s)) hQ1Mem
    obtain ⟨c, hInv, hAct⟩ := invoked_of_accepted hAcc1
    obtain ⟨hCaller, hBytes⟩ := hStep3Agree c hInv
    have hSeen := all_requests specSha valloc (agrees H) clean
      (accepted valloc) hStep3Agree hInv
    have hIncl : List.Sublist frozenTrace (F.trace aSample) := hCommit0 ▸ CF.asks aSample
    have hLog : c.logged (F.trace aSample) := by
      refine ⟨extendLog H, specSha, ?_⟩
      intro p' hp'
      have hSame : (F.trace aSample).lookup (V2.Refine.keyBytes p') =
          some (V2.Refine.value (extendLog H (V2.Refine.keyBytes p'))) :=
        lookup_eq_some_of_mem_consistent
          (byteRun_consistent _ _ _) (hIncl.subset (hSeen _ hp'))
      have hBack : V2.Refine.fromDigest (V2.Refine.value (extendLog H (V2.Refine.keyBytes p'))) =
          extendLog H (V2.Refine.keyBytes p') :=
        V2.Refine.value_inj (V2.Refine.fromDigest_value _)
      rw [recordedHandler, hSame,
        show V2.Refine.syscall p' = Result.ok (extendLog H (V2.Refine.keyBytes p'))
          from specSha p']
      simp only [hBack]
    exact ⟨hQ1Mem, hAcc1, c, hInv, hAct, ⟨hCaller, hBytes, fixture_payment_validate⟩,
      Call.recorded_of_actual hAct hLog⟩
  have hSpentT : Spent (pk s program) t (ident (withdrawal (keys s))) := by
    have hOcc := ((hB6.a5.noDoubleSpend aSample).2.2 _ hQ1Mem).2
    rw [hRunA] at hOcc
    exact hOcc
  have hChronoLt : mass F.law (chronoFailure F spec events offers) < 1 / (2 : ℝ) ^ 37 := by
    have h1 := hB6.a5.chronoConservation
    rw [Nat.sub_add_cancel (by omega : 8192 ≤ 2 ^ 96)] at h1
    exact h1.trans_lt chrono_bound_q96_k2_lt
  have hStarkLt : mass F.law F.starkFailure < 1 / (2 : ℝ) ^ 37 :=
    hB6.a5.soundness.trans_lt
      (lt_of_le_of_lt (le_add_of_nonneg_right (epsP2Coll24Real_nonneg (2 ^ 96)))
        chrono_bound_q96_k2_lt)
  have hRedLt : mass F.law F.redirect < 1 / (2 : ℝ) ^ 36 :=
    hB6.resistance.trans_lt redirect_bound_q96_k2_384
  have hConcreteStep3Replay : ∀ (aReplay : Slice AI) (m : AI),
      AccountsMatchState24 cb cl t aReplay →
      Slice.index_usize aReplay 0#usize = .ok m →
      m.key = (withdrawal (keys s)).master →
      processor.process_instruction (pk s program) aReplay instruction ≠ .ok (.Ok ()) := by
    intro aReplay m hEntR hMR hMasterR
    exact duplicate_nullifier_rejected_by_process_instruction sdk hSpentT
      hEntR instruction_prefix.2.1 terminal_request_24_bytes_eq prefix429 x.decoded
      x.serial serial_encoding hMR hMasterR
  refine ⟨t, F, events, offers, rfl, hCpiRow3, hB6, hSupp, by rw [hRunA], hProc3, hPhysStep3, hAuth1A,
    pre.cash0, hCashInit, hCashMid, hCashT, hStarkLt, hChronoLt, hRedLt, hSpentT,
    hConcreteStep3Replay, ?_⟩
  intro aReplay ixReplay n reqBytes req nf m hEntR hMagR hNR hSliceR hDecR hNfR hEncR hMR hMasterR
  exact duplicate_nullifier_rejected_by_process_instruction sdk hSpentT
    hEntR hMagR hNR hSliceR hDecR hNfR hEncR hMR hMasterR

#print axioms process_instruction_as2d
#print axioms process_instruction_as2c
#print axioms process_instruction_asq2
#print axioms step3_vault_custody_bytes_match
#print axioms step3_asq2_verifier_cpi
#print axioms inhabited_spl_processAtPhysicalW24_step3
#print axioms no_poolRoot_of_stack_diverges
#print axioms inhabited_orderedLedgerBridge_3event
#print axioms inhabited_native_sol_3event_states
#print axioms mem_byteRun_imp_exists_word
#print axioms mass_exists_word_eq_le
#print axioms mass_trace_eq_le_of_nonempty
#print axioms poseidon2OptionB3Bound_of_nonempty_trace
#print axioms poseidon2_nonempty_trace_satisfiable
#print axioms nonvacuity_theoremA5_V2_nondegenerate_native
#print axioms nonvacuity_theoremB6_V2_step3_pin5

end V2.Funds11.NonVacuity
