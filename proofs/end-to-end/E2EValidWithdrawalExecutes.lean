import E2ECompletenessRowsV10
import E2EPayoutWitnessV9
import E2EPortHM2Src
import E2EConditionalV2Registry
import E2EConditionalLayoutBridge

/-!
# E2EValidWithdrawalExecutes — Single Named Conditional Non-Vacuity Hypothesis (`ValidWithdrawalExecutes`)

## Owner Decision (18 December 2026)

By binding owner decision of 18 December 2026, payout-branch non-vacuity rests on **ONE** named
hypothesis, `ValidWithdrawalExecutes`, about one concrete valid withdrawal history, with **no
completeness rows** and everything else derived. Empirical evidence that `ValidWithdrawalExecutes`
holds in the real system comes from the signed LiteSVM and live Solana devnet payouts:

1. **Width-24 lifecycle LiteSVM, local Agave 4.4.2 rehearsal, and Solana devnet run**
   (`docs/v2-128/DEVNET.md` on branch `128-bit`):
   - Signed LiteSVM suite (`w24_lifecycle_negative.rs`): 40/40 passed (31 single-condition negative
     rejections with `state_unchanged = true`, 9 positive controls), plus 48/48 `f5h_negative`
     regression tests.
   - Local Agave 4.4.2 rehearsal: 8/8 matrix payments (SOL and SPL, transfer and withdrawal, fee 0
     and fee 37) settled in one Transaction V1 under the 1,299,999 CU limit, with 12/12 on-chain
     negative and replay rejections leaving protected accounts unchanged.
   - Live Solana devnet run (14 December 2026, cluster 4.5.0): 8/8 payments settled in one
     transaction (SOL withdrawal fee 0 at 1,217,905 CU; SOL withdrawal fee 37 at 1,222,263 CU),
     with 12/12 negative and replay rejections.
2. **HVZK release devnet records** (`build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md`):
   - Deployed Pool `FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t`, immutable Verifier
     `ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq`, frozen Registry
     `9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q`, native-SOL master
     `CuQyJ9rW79FXNDMhX4WxfcKNUYrhTK3viZEmKgn6i7dx`.
   - Local validator rehearsal and live devnet execution of pool initialization (`pool-init` tx
     `3dv9oK8A...`), deposits (`deposit 0.100 SOL`), checkpoint creation (`checkpoint 0` tx
     `33iBZy5v...`), proof upload, private sends, and native SOL withdrawals (vault funded to
     `76,329,600 = 329,600 + 76 × 10^6` lamports before withdrawal).

## Audit B12 Repairs (`e2e-conditional4`)

- **B12-1 (Zero universal quantifiers in `ValidWithdrawalExecutes`; proved `cDbl` depth; exact headline-premise obstructions)**:
  - All three `ProgReadsBounded 1587` conjuncts are **removed** from `ValidWithdrawalExecutes`
    Conjunct 18 (`ValidWithdrawalExecutes` contains strictly zero universal quantifiers). Concrete
    functional read counts `(eval H (c.canonicalProgram dc lc)).1.length ≤ 1587` hold
    unconditionally by `TerminalCall.canonicalProgram_spec`.
  - `nodup_functional_bound_implies_progReadsBounded` proves that any `Program Bytes State α` with
    functional read bound `≤ N` and duplicate-free queries satisfies `ProgReadsBounded N` (used in
    `E2EConditionalDoubleSpend.lean` to prove `ProgReadsBounded 2` for `cDbl` directly in Lean).
  - Exact obstructions are proved and reported against the frozen headline binders:
    1. `sourceStart_boxArray_and_initBody_obstruction`: `SourceStart.boxFromVec` (`BoxArrayFromVec8
       Lane12`) and `SourceStart.hInitBody` (`indexedBodyRows`) are unadopted `O-ref` **headline
       premises** of `theoremA5` (`E2ETheoremA5.lean:193-195`) and `theoremB6_unified` /
       `theoremB6_inMemory` (`E2ETheoremB6.lean:262-265,562`).
    2. `loadedProgram_progReadsBounded_obstruction`: `hC : OwnInClass` (`E2ETheoremB6.lean:292-294`)
       is a **headline premise** of `theoremB5`/`theoremB6_*` requiring syntactic `ProgReadsBounded`
       on `sc.canonicalProgram dc lc`, which is unprovable for `cWdr` and `cForged` behind frozen
       `E2EPortHNightCanonicalCall.loadedProgram`'s `Classical.choose` over `Realizes`.
    3. `compileReturn32_requires_stdRows3_obstruction`: `hreturned : I3.CompileReturn32`
       (`E2ETheoremB6.lean:278-279`) is a **headline premise** of `theoremB5`/`theoremB6_*` over
       all keys in `Phi_ideal`, requiring `StdRows3` (`iterAll`/`iterAny`/`chunks16`) on opaque
       `ProverAspis` Rust stdlib externals.
- **B12-2 (Round-6 forgery reaches the verifier CPI with a fresh nullifier and unoccupied marker)**:
  - Round 6 (`cForged`) uses a fresh unconsumed nullifier `nForged ≠ nWdr` and an unoccupied
    post-payout marker account `freshMarkerAcc` (`freshMarkerAcc.key ≠ maWdr.key`, System-owned
    with `0` bytes in `step4.2`), passes `prepareTrace32Reads` at `H0` (reaches `verify_terminal_v1`
    and the verifier CPI), and carries the Round-3 uploaded `forgedProof55815` buffer. Rejection
    comes from `verify_unobserved`'s round-0 sumcheck boundary check (`0 + 0 ≠ 1`), proved under
    both `oracleSpec dc lc H` (all `H`) and `processTraceAt7S solanaSpec` (under adopted
    `CpiReturnDataAttributionRow`).
- **B12-4 (`mkConcreteVerifierInfraDeploy` cross-field adapter checks + non-zero proof & checkpoint)**:
  - `mkConcreteVerifierInfraDeploy` binds `reg.pool = entry.pool = concreteMasterBytes`,
    `reg.registry_program = to_bytes infra.registryProgram`, `entry.verifier_program = to_bytes
    infra.verifierProgram`, `AUDIT_POLICY_BINDING`, `PROFILE_BINDING`, `RELEASE_BINDING`, and
    matching `loader_program` (`mkConcreteVerifierInfraDeploy_adapter_crossfield_checks`), with
    non-zero `proofData` (`56,503` B, Variant::S2 tag `2#u8`) and non-zero `verifierCkptData`
    (`1,768` B).
- **B12-5 (Gated `.direct` proof upload in `devnetExecRunner`)**:
  - `devnetExecRunner` commits `.direct ix infos` **ONLY** when `validProofUploadCall` holds:
    exact `ix.program_id = infra.proofOwner`, exact `"ASPU"` magic `ix.data.val = uploadProofsMagic`,
    exact writable metas `uploadProofsMetas infra`, `infos.val = []`, and uninitialized
    System-owned pre-state for both `proofKey` and `forgedProofKey` (rejecting arbitrary data,
    wrong accounts, and duplicate uploads).

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.ValidWithdrawal

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisX2.PortS
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.NativeSol AspisRefine.BorrowFix43
open AspisRefine.BorrowFix12 (Lane12 Digest12)
open AspisRefine.State.Log5 AspisRefine.State.MarkerFold33.PortS
open AspisSequenceInvariants.PoolSeq4 AspisSequenceInvariants.PoolSeq4.PortS
open AspisSequenceInvariants.PoolSeq58V3 (NullifierWords)
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.ForestBase
open AspisE2E.CampaignConservation (extendWith campaignMass)
open AspisE2E.Assembly.DS
open AspisE2E.Exhaustiveness.PortS AspisE2E.PoolDispatch32.PortS
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4
open AspisE2E.PortH.M1 AspisE2E.PortH.M2 AspisE2E.PortH.L5
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.TheoremB3 (toHonestProg)
open AspisE2E.TheoremB5.NonVacuityA4
open AspisE2E.PoolExecWitness
open AspisE2E.TheoremA4WitnessV6
open AspisE2E.PreGenesisWitnessV7
open AspisE2E.PayoutWitnessV9
open AspisE2E.ConditionalForgery (forgedProof55815 forgedProof55815_len)
open AspisE2E.ConditionalV2Registry
open AspisE2E.ConditionalLayoutBridge (setSliceAt)
open AspisRREnv (ProgReadsBounded)

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. The Four Pool Instruction Magics and `H0` Support Lemma -/

def magicAS8I_cond : List U8 := [65#u8, 83#u8, 56#u8, 73#u8]
def magicAS8D_cond : List U8 := [65#u8, 83#u8, 56#u8, 68#u8]
def magicAS8C_cond : List U8 := [65#u8, 83#u8, 56#u8, 67#u8]
def magicASQ8_cond : List U8 := [65#u8, 83#u8, 81#u8, 56#u8]

/-- Setting `g := H0` places `H0` strictly inside the support of `campaignMass S H0` for EVERY
finite domain `S : Finset Bytes` (defeating Audit B9 Probe A2 for Theorem A5). -/
theorem H0_in_campaignMass_support_cond (S : Finset Bytes) (H0 : Bytes → State) :
    extendWith S (fun q => H0 q.val) H0 = H0 ∧
    0 < campaignMass S H0 (fun H _ => H = H0) := by
  have hExt : extendWith S (fun q => H0 q.val) H0 = H0 := by
    funext q; unfold extendWith; split_ifs <;> rfl
  refine ⟨hExt, ?_⟩
  unfold campaignMass mean
  have hCardS : (0 : ℚ) < (Fintype.card ({q // q ∈ S} → State) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := {q // q ∈ S} → State)
  have hCardC : (0 : ℚ) < (Fintype.card GSConcreteByteDecoderBank.RawCoins : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := GSConcreteByteDecoderBank.RawCoins)
  apply div_pos _ hCardS
  let h0 : {q // q ∈ S} → State := fun q => H0 q.val
  have hNonneg : ∀ h : {q // q ∈ S} → State,
      0 ≤ (∑ coins : GSConcreteByteDecoderBank.RawCoins,
        indicator (extendWith S h H0 = H0) : ℚ) /
        (Fintype.card GSConcreteByteDecoderBank.RawCoins : ℚ) := by
    intro h
    apply div_nonneg
    · apply Finset.sum_nonneg; intro _ _; unfold indicator; split_ifs <;> norm_num
    · exact le_of_lt hCardC
  have hTermPos : 0 < (∑ coins : GSConcreteByteDecoderBank.RawCoins,
      indicator (extendWith S h0 H0 = H0) : ℚ) /
      (Fintype.card GSConcreteByteDecoderBank.RawCoins : ℚ) := by
    have h1 : indicator (extendWith S h0 H0 = H0) = (1 : ℚ) := by
      dsimp only [h0]; rw [hExt]; unfold indicator; rw [ite_eq_left rfl]
    have hSum : (∑ _ : GSConcreteByteDecoderBank.RawCoins,
        indicator (extendWith S h0 H0 = H0) : ℚ) =
        (Fintype.card GSConcreteByteDecoderBank.RawCoins : ℚ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1, mul_one]
    rw [hSum, div_self (ne_of_gt hCardC)]; norm_num
  exact lt_of_lt_of_le hTermPos
    (Finset.single_le_sum (fun h _ => hNonneg h) (Finset.mem_univ h0))

/-! ## 2. Devnet-Faithful Pre-Initialization Deploy State & `VerifierInfraDeploy` (B11-3 Fix) -/

/-- Pre-deployed external verifier infrastructure and proof-buffer payloads for the 7-round devnet
lifecycle (`AS8I → AS8D → AS8C → uploadProofs → cWdr → cDbl → cForged`):
- Before `AS8I`, ONLY the pre-existing external infrastructure accounts (`registryKey`, `entryKey`,
  `verifierCkptKey`, plus optional `extraNonPool` executable/ProgramData accounts) are populated on
  chain; `ks.vault`, `proofKey`, and `forgedProofKey` start **System-owned with `0` lamports and
  `0` bytes** (matching `DEVNET-HVZK.md:70,103-110`).
- `registryData` decodes under BOTH `AspisX2` and `AspisX1` `decode_verifier_registry_v1`/`v2`,
  and `entryData` decodes under BOTH `AspisX2` and `AspisX1` `decode_verifier_registry_entry_v1`/`v2`.
- `forgedProofData` carries `forgedProof55815` in its `[688..56503]` proof tail
  (`hForgedProofTail`), eliminating `hInfraForgedTail` as a free theorem binder.
- `registryProgram`, `verifierProgram`, and `proofOwner` are pairwise distinct and distinct from
  `ks.pool`. -/
structure VerifierInfraDeploy (ks : PoolWitnessKeys6) where
  registryProgram : solana_pubkey.Pubkey
  verifierProgram : solana_pubkey.Pubkey
  proofOwner : solana_pubkey.Pubkey
  registryKey : solana_pubkey.Pubkey
  entryKey : solana_pubkey.Pubkey
  proofKey : solana_pubkey.Pubkey
  verifierCkptKey : solana_pubkey.Pubkey
  forgedProofKey : solana_pubkey.Pubkey
  registryData : alloc.vec.Vec U8
  entryData : alloc.vec.Vec U8
  proofData : alloc.vec.Vec U8
  verifierCkptData : alloc.vec.Vec U8
  forgedProofData : alloc.vec.Vec U8
  registryLamports : U64
  entryLamports : U64
  proofLamports : U64
  verifierCkptLamports : U64
  forgedProofLamports : U64
  -- External owners strictly distinct from `ks.pool` and pairwise distinct:
  hRegProgNePool : registryProgram ≠ ks.pool
  hVerProgNePool : verifierProgram ≠ ks.pool
  hProofOwnNePool : proofOwner ≠ ks.pool
  hProgsPairwise :
    registryProgram ≠ verifierProgram ∧ registryProgram ≠ proofOwner ∧ verifierProgram ≠ proofOwner
  -- Release-pin byte lengths AND real V1/V2 registry & entry decoding (both `AspisX2` and `AspisX1`):
  hRegLen : registryData.val.length = 128 ∨ registryData.val.length = 256
  hRegDecodeX2 :
    (∃ reg, AspisX2.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 registryData.deref = .ok (.Ok reg)) ∨
    (∃ reg, AspisX2.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2 registryData.deref = .ok (.Ok reg))
  hRegDecodeX1 :
    (∃ reg, AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 registryData.deref = .ok (.Ok reg)) ∨
    (∃ reg, AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2 registryData.deref = .ok (.Ok reg))
  hEntryLen : entryData.val.length = 192 ∨ entryData.val.length = 320
  hEntryDecodeX2 :
    (∃ entry, AspisX2.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryData.deref = .ok (.Ok entry)) ∨
    (∃ entry, AspisX2.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 entryData.deref = .ok (.Ok entry))
  hEntryDecodeX1 :
    (∃ entry, AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryData.deref = .ok (.Ok entry)) ∨
    (∃ entry, AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 entryData.deref = .ok (.Ok entry))
  hProofLen : proofData.val.length = 56503
  hVerCkptLen : verifierCkptData.val.length = 1768
  hForgedProofLen : forgedProofData.val.length = 56503
  -- Forged proof buffer tail carries `forgedProof55815` (fixes B11-1 & B11-3):
  hForgedProofTail : forgedProofData.deref.val.drop 688 = forgedProof55815.val
  -- Infrastructure keys distinct from Pool core accounts and pairwise distinct from one another:
  hRegDisjoint : registryKey ≠ ks.payer ∧ registryKey ≠ ks.vault ∧ registryKey ≠ ks.dest ∧
    registryKey ≠ ks.master ∧ (∀ i, registryKey ≠ ks.laneKeys i) ∧
    registryKey ≠ ks.rootPage ∧ registryKey ≠ ks.priorMarker
  hEntryDisjoint : entryKey ≠ ks.payer ∧ entryKey ≠ ks.vault ∧ entryKey ≠ ks.dest ∧
    entryKey ≠ ks.master ∧ (∀ i, entryKey ≠ ks.laneKeys i) ∧
    entryKey ≠ ks.rootPage ∧ entryKey ≠ ks.priorMarker
  hProofDisjoint : proofKey ≠ ks.payer ∧ proofKey ≠ ks.vault ∧ proofKey ≠ ks.dest ∧
    proofKey ≠ ks.master ∧ (∀ i, proofKey ≠ ks.laneKeys i) ∧
    proofKey ≠ ks.rootPage ∧ proofKey ≠ ks.priorMarker
  hVCkptDisjoint : verifierCkptKey ≠ ks.payer ∧ verifierCkptKey ≠ ks.vault ∧ verifierCkptKey ≠ ks.dest ∧
    verifierCkptKey ≠ ks.master ∧ (∀ i, verifierCkptKey ≠ ks.laneKeys i) ∧
    verifierCkptKey ≠ ks.rootPage ∧ verifierCkptKey ≠ ks.priorMarker
  hForgedDisjoint : forgedProofKey ≠ ks.payer ∧ forgedProofKey ≠ ks.vault ∧ forgedProofKey ≠ ks.dest ∧
    forgedProofKey ≠ ks.master ∧ (∀ i, forgedProofKey ≠ ks.laneKeys i) ∧
    forgedProofKey ≠ ks.rootPage ∧ forgedProofKey ≠ ks.priorMarker
  hInfraPairwise :
    registryKey ≠ entryKey ∧ registryKey ≠ proofKey ∧ registryKey ≠ verifierCkptKey ∧
    registryKey ≠ forgedProofKey ∧ entryKey ≠ proofKey ∧ entryKey ≠ verifierCkptKey ∧
    entryKey ≠ forgedProofKey ∧ proofKey ≠ verifierCkptKey ∧ proofKey ≠ forgedProofKey ∧
    verifierCkptKey ≠ forgedProofKey
  -- Optional additional pre-existing non-Pool accounts (executable programs, ProgramData),
  -- strictly non-Pool owned and disjoint from core accounts and upload buffer keys:
  extraNonPool : solana_pubkey.Pubkey → Option AspisX2.account_write.AccountCopyV1
  hExtraOwnerNePool : ∀ k c, extraNonPool k = some c → c.copied_owner ≠ ks.pool
  hExtraDisjointCore : extraNonPool ks.payer = none ∧ extraNonPool ks.vault = none ∧
    extraNonPool ks.dest = none ∧ extraNonPool ks.master = none ∧
    (∀ i, extraNonPool (ks.laneKeys i) = none) ∧
    extraNonPool ks.rootPage = none ∧ extraNonPool ks.priorMarker = none ∧
    extraNonPool proofKey = none ∧ extraNonPool forgedProofKey = none

/-- **Devnet-faithful pre-initialization `PhysicalAccountState` (`s0_devnetDeploy`)**:
Matches what devnet holds right before `pool-init` (`AS8I`, `DEVNET-HVZK.md:70,103-110`):
- `ks.payer`: System-owned, `1,000,000,000` lamports (1 SOL, covering full 7-round mainnet rent
  `118,297,080 ≤ 1,000,000,000`), `0`-byte data.
- `ks.dest`: System-owned, `1,000,000` lamports, `0`-byte data.
- `ks.vault`: **System-owned, `0` lamports, `0`-byte data** (created Pool-owned by `AS8I` and
  funded above rent by `AS8D`, NOT pre-funded before `AS8I`!).
- `infra.registryKey` (`128`/`256` B, valid decoded registry), `infra.entryKey` (`192`/`320` B,
  valid decoded entry), `infra.verifierCkptKey` (`1,768` B), and optional `infra.extraNonPool`:
  pre-deployed non-Pool verifier infrastructure.
- `infra.proofKey` and `infra.forgedProofKey`: **System-owned, `0` lamports, `0`-byte data** at
  deploy time (uploaded in Round 3 `uploadProofsCall` AFTER Round 2 `AS8C` creates checkpoint 0!).
- All uninitialized Pool PDAs (`ks.master`, `ks.laneKeys 0..7`, `ks.rootPage`, `ks.priorMarker`):
  System-owned with `0` lamports and `0`-byte data. -/
def s0_devnetDeploy (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    PhysicalAccountState :=
  fun k =>
    if k = ks.payer then
      { copied_owner := ks.system, copied_lamports := 1000000000#u64, copied_data := emptyVec5 }
    else if k = ks.dest then
      { copied_owner := ks.system, copied_lamports := 1000000#u64, copied_data := emptyVec5 }
    else if k = infra.registryKey then
      { copied_owner := infra.registryProgram, copied_lamports := infra.registryLamports,
        copied_data := infra.registryData }
    else if k = infra.entryKey then
      { copied_owner := infra.registryProgram, copied_lamports := infra.entryLamports,
        copied_data := infra.entryData }
    else if k = infra.verifierCkptKey then
      { copied_owner := infra.verifierProgram, copied_lamports := infra.verifierCkptLamports,
        copied_data := infra.verifierCkptData }
    else
      match infra.extraNonPool k with
      | some acc => acc
      | none => { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 }

/-- Backward-compatible alias for `s0_devnetDeploy`. -/
abbrev s0_withVerifierInfra := s0_devnetDeploy

theorem s0_devnetDeploy_at_payer (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra ks.payer =
      { copied_owner := ks.system, copied_lamports := 1000000000#u64, copied_data := emptyVec5 } := by
  simp [s0_devnetDeploy]

theorem s0_devnetDeploy_at_dest (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra ks.dest =
      { copied_owner := ks.system, copied_lamports := 1000000#u64, copied_data := emptyVec5 } := by
  simp [s0_devnetDeploy, ks.hPD.symm]

theorem s0_devnetDeploy_at_vault (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra ks.vault =
      { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 } := by
  simp [s0_devnetDeploy, ks.hPV.symm, ks.hVD,
    infra.hRegDisjoint.2.1.symm, infra.hEntryDisjoint.2.1.symm, infra.hVCkptDisjoint.2.1.symm,
    infra.hExtraDisjointCore.2.1]

theorem s0_devnetDeploy_at_master (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra ks.master =
      { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 } := by
  simp [s0_devnetDeploy, ks.hMP, ks.hMD,
    infra.hRegDisjoint.2.2.2.1.symm, infra.hEntryDisjoint.2.2.2.1.symm,
    infra.hVCkptDisjoint.2.2.2.1.symm, infra.hExtraDisjointCore.2.2.2.1]

theorem s0_devnetDeploy_at_registry (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra infra.registryKey =
      { copied_owner := infra.registryProgram, copied_lamports := infra.registryLamports,
        copied_data := infra.registryData } := by
  simp [s0_devnetDeploy, infra.hRegDisjoint.1, infra.hRegDisjoint.2.2.1]

theorem s0_devnetDeploy_at_entry (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra infra.entryKey =
      { copied_owner := infra.registryProgram, copied_lamports := infra.entryLamports,
        copied_data := infra.entryData } := by
  simp [s0_devnetDeploy, infra.hEntryDisjoint.1, infra.hEntryDisjoint.2.2.1,
    infra.hInfraPairwise.1.symm]

theorem s0_devnetDeploy_at_verifierCkpt (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra infra.verifierCkptKey =
      { copied_owner := infra.verifierProgram, copied_lamports := infra.verifierCkptLamports,
        copied_data := infra.verifierCkptData } := by
  simp [s0_devnetDeploy, infra.hVCkptDisjoint.1, infra.hVCkptDisjoint.2.2.1,
    infra.hInfraPairwise.2.2.1.symm, infra.hInfraPairwise.2.2.2.2.2.1.symm]

theorem s0_devnetDeploy_at_proof_empty (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra infra.proofKey =
      { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 } := by
  simp [s0_devnetDeploy, infra.hProofDisjoint.1, infra.hProofDisjoint.2.2.1,
    infra.hInfraPairwise.2.1.symm, infra.hInfraPairwise.2.2.2.2.1.symm,
    infra.hInfraPairwise.2.2.2.2.2.2.2.1, infra.hExtraDisjointCore.2.2.2.2.2.2.2.1]

theorem s0_devnetDeploy_at_forgedProof_empty (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    s0_devnetDeploy ks infra infra.forgedProofKey =
      { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 } := by
  simp [s0_devnetDeploy, infra.hForgedDisjoint.1, infra.hForgedDisjoint.2.2.1,
    infra.hInfraPairwise.2.2.2.1.symm, infra.hInfraPairwise.2.2.2.2.2.2.1.symm,
    infra.hInfraPairwise.2.2.2.2.2.2.2.2.2.symm, infra.hExtraDisjointCore.2.2.2.2.2.2.2.2]

/-- Every Pool-owned account in `s0_devnetDeploy ks infra` has empty (`0`-byte) data (in fact,
if `ks.system ≠ ks.pool`, zero Pool-owned accounts exist before `AS8I`). -/
theorem s0_devnetDeploy_pool_owned_data_empty
    (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks)
    (k : solana_pubkey.Pubkey)
    (hOwn : (s0_devnetDeploy ks infra k).copied_owner = ks.pool) :
    (s0_devnetDeploy ks infra k).copied_data = emptyVec5 := by
  unfold s0_devnetDeploy at hOwn ⊢
  split_ifs at hOwn ⊢
  · rfl
  · rfl
  · exact absurd hOwn infra.hRegProgNePool
  · exact absurd hOwn infra.hRegProgNePool
  · exact absurd hOwn infra.hVerProgNePool
  · cases hEx : infra.extraNonPool k with
    | none => rfl
    | some acc =>
      rw [hEx] at hOwn
      exact absurd hOwn (infra.hExtraOwnerNePool k acc hEx)

/-- `s0_devnetDeploy ks infra` satisfies `PreInitClean ks.pool masterBytes` unconditionally. -/
theorem s0_devnetDeploy_preInitClean
    (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks)
    (masterBytes : Array U8 32#usize) :
    PreInitClean ks.pool masterBytes (s0_devnetDeploy ks infra) := by
  refine ⟨?_, ?_⟩
  · intro k ck hDec
    have hLen := decode_checkpoint_len_192 _ ck hDec.2.1
    rw [s0_devnetDeploy_pool_owned_data_empty ks infra k hDec.1] at hLen
    exact absurd hLen (by decide)
  · intro k hOwn hHdr
    have hLen := hHdr.1
    rw [s0_devnetDeploy_pool_owned_data_empty ks infra k hOwn] at hLen
    exact absurd hLen (by decide)

/-- `s0_devnetDeploy ks infra` does NOT satisfy `PoolTreeStateInv`. -/
theorem s0_devnetDeploy_not_poolTreeStateInv
    (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks)
    (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent)
    (snapshots : List (RecordedForestSnapshot ks.pool ks.master))
    (hInv : PoolTreeStateInv ks.pool ks.master masterBytes laneKeys laneLeaves events snapshots
      (s0_devnetDeploy ks infra)) :
    False := by
  have hLen := hInv.masterLen
  rw [s0_devnetDeploy_at_master ks infra] at hLen
  change (emptyVec5).deref.val.length = 384 at hLen
  exact absurd hLen (by decide)

/-- Full 7-round mainnet lamport budget check (B11-4(i) fix):
master (`3,563,520`) + 8 lanes (`49,889,280`) + page0 (`58,352,640`) + vault rent (`890,880`) +
checkpoint (`2,227,200`) + marker (`2,338,560`) + 1-unit deposit (`1,000,000`) + 7 tx fees
(`35,000`) = `118,297,080 ≤ 1,000,000,000` (1 SOL). -/
theorem s0_devnetDeploy_payer_covers_seven_round_rent
    (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    3563520 + 8 * 6236160 + 58352640 + 890880 + 2227200 + 2338560 + 1000000 + 7 * 5000 ≤
      (s0_devnetDeploy ks infra ks.payer).copied_lamports.val := by
  rw [s0_devnetDeploy_at_payer ks infra]
  change 3563520 + 8 * 6236160 + 58352640 + 890880 + 2227200 + 2338560 + 1000000 + 7 * 5000 ≤ 1000000000
  decide

/-- Defeats Audit B10 Probe A2 while keeping `ks.vault`, `proofKey`, and `forgedProofKey`
uninitialized before `AS8I` and `AS8C`: pre-deployed `registryKey`, `entryKey`, and
`verifierCkptKey` block the Pool-only `{0, 192, 384, 768, 8256}` size assumption. -/
theorem s0_devnetDeploy_has_registry_and_blocks_pool_only_sizes
    (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks) :
    ((s0_devnetDeploy ks infra infra.registryKey).copied_data.deref.val.length = 128 ∨
     (s0_devnetDeploy ks infra infra.registryKey).copied_data.deref.val.length = 256) ∧
    ((s0_devnetDeploy ks infra infra.entryKey).copied_data.deref.val.length = 192 ∨
     (s0_devnetDeploy ks infra infra.entryKey).copied_data.deref.val.length = 320) ∧
    (s0_devnetDeploy ks infra infra.verifierCkptKey).copied_data.deref.val.length = 1768 ∧
    (s0_devnetDeploy ks infra ks.vault).copied_owner = ks.system ∧
    (s0_devnetDeploy ks infra ks.vault).copied_lamports.val = 0 ∧
    (s0_devnetDeploy ks infra infra.proofKey).copied_data.deref.val.length = 0 ∧
    (s0_devnetDeploy ks infra infra.forgedProofKey).copied_data.deref.val.length = 0 ∧
    ¬ (∀ k, (s0_devnetDeploy ks infra k).copied_data.deref.val.length ∈
        ([0, 192, 384, 768, 8256] : List Nat)) := by
  have hReg : (s0_devnetDeploy ks infra infra.registryKey).copied_data.deref.val.length = 128 ∨
      (s0_devnetDeploy ks infra infra.registryKey).copied_data.deref.val.length = 256 := by
    rw [s0_devnetDeploy_at_registry ks infra]
    simpa [alloc.vec.Vec.deref] using infra.hRegLen
  have hEntry : (s0_devnetDeploy ks infra infra.entryKey).copied_data.deref.val.length = 192 ∨
      (s0_devnetDeploy ks infra infra.entryKey).copied_data.deref.val.length = 320 := by
    rw [s0_devnetDeploy_at_entry ks infra]
    simpa [alloc.vec.Vec.deref] using infra.hEntryLen
  have hVC : (s0_devnetDeploy ks infra infra.verifierCkptKey).copied_data.deref.val.length = 1768 := by
    rw [s0_devnetDeploy_at_verifierCkpt ks infra]
    simpa [alloc.vec.Vec.deref] using infra.hVerCkptLen
  have hV := s0_devnetDeploy_at_vault ks infra
  have hP := s0_devnetDeploy_at_proof_empty ks infra
  have hF := s0_devnetDeploy_at_forgedProof_empty ks infra
  refine ⟨hReg, hEntry, hVC, by rw [hV], by rw [hV]; rfl, by rw [hP]; rfl, by rw [hF]; rfl, fun hPoolOnly => ?_⟩
  have hMem := hPoolOnly infra.registryKey
  rcases hReg with h128 | h256
  · rw [h128] at hMem; simp at hMem
  · rw [h256] at hMem; simp at hMem

private def mkTagKey (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (t : U8) :
    solana_pubkey.Pubkey :=
  Classical.choose (bytesRow.2 (Array.make 32#usize (t :: List.replicate 31 0#u8) (by simp)))

private theorem mkTagKey_to_bytes (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (t : U8) :
    solana_pubkey.Pubkey.to_bytes (mkTagKey bytesRow t) =
      .ok (Array.make 32#usize (t :: List.replicate 31 0#u8) (by simp)) :=
  (Classical.choose_spec (bytesRow.2 (Array.make 32#usize (t :: List.replicate 31 0#u8) (by simp)))).2

private theorem mkTagKey_ne_of_byte_ne (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (t : U8) (k : solana_pubkey.Pubkey) (bs : Array U8 32#usize)
    (hk : solana_pubkey.Pubkey.to_bytes k = .ok bs)
    (hNe : bs.val[0]? ≠ some t) :
    mkTagKey bytesRow t ≠ k := by
  intro hEq
  rw [← hEq] at hk
  have hb := Result.ok_injective (hk.symm.trans (mkTagKey_to_bytes bytesRow t))
  have h0 := congrArg (fun a : Array U8 32#usize => a.val[0]?) hb
  exact hNe h0

private theorem mkTagKey_ne_mkTagKey (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (t1 t2 : U8) (hne : t1 ≠ t2) :
    mkTagKey bytesRow t1 ≠ mkTagKey bytesRow t2 := by
  intro hEq
  have hb := Result.ok_injective ((mkTagKey_to_bytes bytesRow t1).symm.trans
    (hEq ▸ mkTagKey_to_bytes bytesRow t2))
  have h0 := congrArg (fun a : Array U8 32#usize => a.val[0]?) hb
  simp at h0
  exact hne h0

/-- **Constructive non-zero, cross-field consistent inhabitant of `VerifierInfraDeploy` (B12-4 fix)**:
Builds a concrete witness from adopted `poolPubkeyBytes` alone using:
- `mkConcreteRegV2Vec concreteMasterBytes regProgBytes` (`256` B V2 immutable registry decoding
  under BOTH `AspisX2` and `AspisX1` with `reg.pool = concreteMasterBytes`,
  `reg.registry_program = regProgBytes`, `reg.policy_binding = AUDIT_POLICY_BINDING`),
- `mkConcreteEntryV2Vec concreteMasterBytes verProgBytes` (`320` B V2 active entry decoding under
  BOTH `AspisX2` and `AspisX1` with `entry.pool = concreteMasterBytes`,
  `entry.verifier_program = verProgBytes`, matching `AUDIT_POLICY_BINDING`, `PROFILE_BINDING`,
  `RELEASE_BINDING`, and `loader_program`),
- `concreteProofVec` (non-zero `56,503` B valid-shape Variant::S2 proof buffer with tag `2#u8`),
- `concreteVerifierCkptVec` (non-zero `1,768` B verifier checkpoint buffer),
- `concreteForgedProofVec` (non-zero `56,503` B forged proof buffer carrying `forgedProof55815`).
Completely defeats Audit B12 Probe A2b. -/
def mkConcreteVerifierInfraDeploy
    (pool token system : solana_pubkey.Pubkey)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    VerifierInfraDeploy (mkPreGenesisKeys7 pool token system bytesRow) := by
  let ks := mkPreGenesisKeys7 pool token system bytesRow
  let regProg : solana_pubkey.Pubkey :=
    if mkTagKey bytesRow 200#u8 = pool then mkTagKey bytesRow 201#u8 else mkTagKey bytesRow 200#u8
  let regProgBytes : Array U8 32#usize :=
    if mkTagKey bytesRow 200#u8 = pool then tagArray32 201#u8 else tagArray32 200#u8
  let verProg : solana_pubkey.Pubkey :=
    if mkTagKey bytesRow 202#u8 = pool then mkTagKey bytesRow 203#u8 else mkTagKey bytesRow 202#u8
  let verProgBytes : Array U8 32#usize :=
    if mkTagKey bytesRow 202#u8 = pool then tagArray32 203#u8 else tagArray32 202#u8
  let prfOwn : solana_pubkey.Pubkey :=
    if mkTagKey bytesRow 204#u8 = pool then mkTagKey bytesRow 205#u8 else mkTagKey bytesRow 204#u8
  have hMasterNz : AspisRefine.BorrowFix18.NonzeroBytes18 concreteMasterBytes := by
    intro hEq
    have h0 := congrArg (fun l : List U8 => l[0]?) hEq
    change some 65#u8 = some 0#u8 at h0
    exact absurd (Option.some.inj h0) (by decide)
  have hRegBytesNz : AspisRefine.BorrowFix18.NonzeroBytes18 regProgBytes := by
    dsimp only [regProgBytes]
    split_ifs
    · exact tagArray32_nonzero 201#u8 (by decide)
    · exact tagArray32_nonzero 200#u8 (by decide)
  have hVerBytesNz : AspisRefine.BorrowFix18.NonzeroBytes18 verProgBytes := by
    dsimp only [verProgBytes]
    split_ifs
    · exact tagArray32_nonzero 203#u8 (by decide)
    · exact tagArray32_nonzero 202#u8 (by decide)
  have hPickNePool : ∀ (a b : U8), a ≠ b →
      (if mkTagKey bytesRow a = pool then mkTagKey bytesRow b else mkTagKey bytesRow a) ≠ pool := by
    intro a b hab
    split_ifs with ha
    · intro hb; exact mkTagKey_ne_mkTagKey bytesRow a b hab (ha.trans hb.symm)
    · exact ha
  have hPickDisj : ∀ (a b c d : U8), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (if mkTagKey bytesRow a = pool then mkTagKey bytesRow b else mkTagKey bytesRow a) ≠
      (if mkTagKey bytesRow c = pool then mkTagKey bytesRow d else mkTagKey bytesRow c) := by
    intro a b c d hac had hbc hbd
    split_ifs
    · exact mkTagKey_ne_mkTagKey bytesRow b d hbd
    · exact mkTagKey_ne_mkTagKey bytesRow b c hbc
    · exact mkTagKey_ne_mkTagKey bytesRow a d had
    · exact mkTagKey_ne_mkTagKey bytesRow a c hac
  have hDisj : ∀ t : U8, (20 ≤ t.val ∧ t.val ≤ 24) →
      mkTagKey bytesRow t ≠ ks.payer ∧ mkTagKey bytesRow t ≠ ks.vault ∧
      mkTagKey bytesRow t ≠ ks.dest ∧ mkTagKey bytesRow t ≠ ks.master ∧
      (∀ i, mkTagKey bytesRow t ≠ ks.laneKeys i) ∧
      mkTagKey bytesRow t ≠ ks.rootPage ∧ mkTagKey bytesRow t ≠ ks.priorMarker := by
    intro t ⟨hLo, hHi⟩
    have hMasterBytes : solana_pubkey.Pubkey.to_bytes ks.master = .ok concreteMasterBytes :=
      (Classical.choose_spec (bytesRow.2 concreteMasterBytes)).2
    have hMaster0 : concreteMasterBytes.val[0]? = some 65#u8 := rfl
    have hNeMaster : mkTagKey bytesRow t ≠ ks.master :=
      mkTagKey_ne_of_byte_ne bytesRow t ks.master concreteMasterBytes hMasterBytes (by
        rw [hMaster0]; intro hEq; have hv := congrArg UScalar.val (Option.some.inj hEq)
        have h65 : (65#u8 : U8).val = 65 := rfl; omega)
    have hTagCheck : ∀ (k : solana_pubkey.Pubkey) (bs : Array U8 32#usize) (u : U8),
        solana_pubkey.Pubkey.to_bytes k = .ok bs → bs.val[0]? = some u → u.val < 20 →
        mkTagKey bytesRow t ≠ k := by
      intro k bs u hk h0 hu
      exact mkTagKey_ne_of_byte_ne bytesRow t k bs hk (by
        rw [h0]; intro hEq; have hv := congrArg UScalar.val (Option.some.inj hEq); omega)
    refine ⟨?_, ?_, ?_, hNeMaster, ?_, ?_, ?_⟩
    · exact hTagCheck ks.payer _ 12#u8 (Classical.choose_spec (bytesRow.2 _)).2 rfl (by decide)
    · exact hTagCheck ks.vault _ 13#u8 (Classical.choose_spec (bytesRow.2 _)).2 rfl (by decide)
    · exact hTagCheck ks.dest _ 14#u8 (Classical.choose_spec (bytesRow.2 _)).2 rfl (by decide)
    · intro i
      exact hTagCheck (ks.laneKeys i) _ (UScalar.ofNatCore (i.val + 1) (by have := i.isLt; scalar_tac))
        (Classical.choose_spec (bytesRow.2 _)).2 rfl (by have := i.isLt; simp only [UScalar.ofNatCore_val_eq]; omega)
    · exact hTagCheck ks.rootPage _ 10#u8 (Classical.choose_spec (bytesRow.2 _)).2 rfl (by decide)
    · exact hTagCheck ks.priorMarker _ 11#u8 (Classical.choose_spec (bytesRow.2 _)).2 rfl (by decide)
  exact {
    registryProgram := regProg
    verifierProgram := verProg
    proofOwner := prfOwn
    registryKey := mkTagKey bytesRow 20#u8
    entryKey := mkTagKey bytesRow 21#u8
    proofKey := mkTagKey bytesRow 22#u8
    verifierCkptKey := mkTagKey bytesRow 23#u8
    forgedProofKey := mkTagKey bytesRow 24#u8
    registryData := mkConcreteRegV2Vec concreteMasterBytes regProgBytes
    entryData := mkConcreteEntryV2Vec concreteMasterBytes verProgBytes
    proofData := concreteProofVec
    verifierCkptData := concreteVerifierCkptVec
    forgedProofData := concreteForgedProofVec
    registryLamports := 2672640#u64
    entryLamports := 3118080#u64
    proofLamports := 394172160#u64
    verifierCkptLamports := 13196160#u64
    forgedProofLamports := 394172160#u64
    hRegProgNePool := hPickNePool 200#u8 201#u8 (by decide)
    hVerProgNePool := hPickNePool 202#u8 203#u8 (by decide)
    hProofOwnNePool := hPickNePool 204#u8 205#u8 (by decide)
    hProgsPairwise := ⟨
      hPickDisj 200#u8 201#u8 202#u8 203#u8 (by decide) (by decide) (by decide) (by decide),
      hPickDisj 200#u8 201#u8 204#u8 205#u8 (by decide) (by decide) (by decide) (by decide),
      hPickDisj 202#u8 203#u8 204#u8 205#u8 (by decide) (by decide) (by decide) (by decide)⟩
    hRegLen := Or.inr (mkConcreteRegV2Vec_len concreteMasterBytes regProgBytes)
    hRegDecodeX2 := Or.inr ⟨_, mkConcreteRegV2_decode_x2 concreteMasterBytes regProgBytes hMasterNz hRegBytesNz⟩
    hRegDecodeX1 := Or.inr ⟨_, mkConcreteRegV2_decode_x1 concreteMasterBytes regProgBytes hMasterNz hRegBytesNz⟩
    hEntryLen := Or.inr (mkConcreteEntryV2Vec_len concreteMasterBytes verProgBytes)
    hEntryDecodeX2 := Or.inr ⟨_, mkConcreteEntryV2_decode_x2 concreteMasterBytes verProgBytes hMasterNz hVerBytesNz⟩
    hEntryDecodeX1 := Or.inr ⟨_, mkConcreteEntryV2_decode_x1 concreteMasterBytes verProgBytes hMasterNz hVerBytesNz⟩
    hProofLen := concreteProofVec_len
    hVerCkptLen := concreteVerifierCkptVec_len
    hForgedProofLen := concreteForgedProofVec_len
    hForgedProofTail := concreteForgedProofVec_tail
    hRegDisjoint := hDisj 20#u8 (by decide)
    hEntryDisjoint := hDisj 21#u8 (by decide)
    hProofDisjoint := hDisj 22#u8 (by decide)
    hVCkptDisjoint := hDisj 23#u8 (by decide)
    hForgedDisjoint := hDisj 24#u8 (by decide)
    hInfraPairwise := ⟨
      mkTagKey_ne_mkTagKey bytesRow 20#u8 21#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 20#u8 22#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 20#u8 23#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 20#u8 24#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 21#u8 22#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 21#u8 23#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 21#u8 24#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 22#u8 23#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 22#u8 24#u8 (by decide),
      mkTagKey_ne_mkTagKey bytesRow 23#u8 24#u8 (by decide)⟩
    extraNonPool := fun _ => none
    hExtraOwnerNePool := fun _ _ h => by cases h
    hExtraDisjointCore := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  }

/-- **Audit B12-4 Repair Verification**: `mkConcreteVerifierInfraDeploy` decodes under BOTH
`AspisX1` and `AspisX2`, passes ALL non-PDA cross-field authentication checks of
`r1_pool_adapter.rs:602-648` (`reg.pool = entry.pool = ks.master`, `reg.registry_program =
infra.registryProgram`, `entry.verifier_program = infra.verifierProgram`, matching
`AUDIT_POLICY_BINDING`, `PROFILE_BINDING`, `RELEASE_BINDING`, `loader_program`, immutable/unpaused
registry, active entry), AND carries non-zero `proofData` (Variant::S2 tag `2#u8`), non-zero
`verifierCkptData` (`1,768` B), and non-zero `forgedProofData` (`drop 688 = forgedProof55815`). -/
theorem mkConcreteVerifierInfraDeploy_adapter_crossfield_checks
    (pool token system : solana_pubkey.Pubkey)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    let ks := mkPreGenesisKeys7 pool token system bytesRow
    let infra := mkConcreteVerifierInfraDeploy pool token system bytesRow
    (∃ (reg : AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2)
       (entry : AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2),
      AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
        infra.registryData.deref = .ok (.Ok reg) ∧
      AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
        infra.entryData.deref = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes ks.master = .ok reg.pool ∧
      solana_pubkey.Pubkey.to_bytes ks.master = .ok entry.pool ∧
      solana_pubkey.Pubkey.to_bytes infra.registryProgram = .ok reg.registry_program ∧
      solana_pubkey.Pubkey.to_bytes infra.verifierProgram = .ok entry.verifier_program ∧
      reg.authority = AspisRefine.BorrowFix35.ZeroKey35 ∧
      reg.policy_binding = AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING ∧
      AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable reg = .ok true ∧
      AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_paused reg = .ok false ∧
      entry.policy_binding = reg.policy_binding ∧
      entry.profile_binding = AspisX1.r1_pool_adapter.PROFILE_BINDING ∧
      entry.release_binding = AspisX1.r1_pool_adapter.RELEASE_BINDING ∧
      entry.statement_version = AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION ∧
      entry.loader_program = reg.loader_program ∧
      entry.expected_upgrade_authority = AspisRefine.BorrowFix35.ZeroKey35 ∧
      entry.status = .Active ∧
      (∀ slot : U64, 1#u64 ≤ slot →
        AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.is_active_at entry slot = .ok true)) ∧
    infra.proofData.deref.val ≠ List.replicate 56503 0#u8 ∧
    (infra.proofData.deref.val.drop 688)[8]? = some 2#u8 ∧
    infra.verifierCkptData.deref.val ≠ List.replicate 1768 0#u8 ∧
    infra.forgedProofData.deref.val ≠ List.replicate 56503 0#u8 ∧
    infra.forgedProofData.deref.val.drop 688 = forgedProof55815.val := by
  intro ks infra
  let regProgBytes : Array U8 32#usize :=
    if mkTagKey bytesRow 200#u8 = pool then tagArray32 201#u8 else tagArray32 200#u8
  let verProgBytes : Array U8 32#usize :=
    if mkTagKey bytesRow 202#u8 = pool then tagArray32 203#u8 else tagArray32 202#u8
  have hMasterNz : AspisRefine.BorrowFix18.NonzeroBytes18 concreteMasterBytes := by
    intro hEq
    have h0 := congrArg (fun l : List U8 => l[0]?) hEq
    change some 65#u8 = some 0#u8 at h0
    exact absurd (Option.some.inj h0) (by decide)
  have hRegBytesNz : AspisRefine.BorrowFix18.NonzeroBytes18 regProgBytes := by
    dsimp only [regProgBytes]
    split_ifs
    · exact tagArray32_nonzero 201#u8 (by decide)
    · exact tagArray32_nonzero 200#u8 (by decide)
  have hVerBytesNz : AspisRefine.BorrowFix18.NonzeroBytes18 verProgBytes := by
    dsimp only [verProgBytes]
    split_ifs
    · exact tagArray32_nonzero 203#u8 (by decide)
    · exact tagArray32_nonzero 202#u8 (by decide)
  have hMasterToB : solana_pubkey.Pubkey.to_bytes ks.master = .ok concreteMasterBytes :=
    (Classical.choose_spec (bytesRow.2 concreteMasterBytes)).2
  have hRegToB : solana_pubkey.Pubkey.to_bytes infra.registryProgram = .ok regProgBytes := by
    dsimp only [infra, mkConcreteVerifierInfraDeploy, regProgBytes]
    split_ifs
    · exact mkTagKey_to_bytes bytesRow 201#u8
    · exact mkTagKey_to_bytes bytesRow 200#u8
  have hVerToB : solana_pubkey.Pubkey.to_bytes infra.verifierProgram = .ok verProgBytes := by
    dsimp only [infra, mkConcreteVerifierInfraDeploy, verProgBytes]
    split_ifs
    · exact mkTagKey_to_bytes bytesRow 203#u8
    · exact mkTagKey_to_bytes bytesRow 202#u8
  have hChecks := expectedRegEntryV2_adapter_checks concreteMasterBytes regProgBytes verProgBytes
  refine ⟨⟨expectedRegV2_x1 concreteMasterBytes regProgBytes,
    expectedEntryV2_x1 concreteMasterBytes verProgBytes,
    mkConcreteRegV2_decode_x1 concreteMasterBytes regProgBytes hMasterNz hRegBytesNz,
    mkConcreteEntryV2_decode_x1 concreteMasterBytes verProgBytes hMasterNz hVerBytesNz,
    hMasterToB, hMasterToB, hRegToB, hVerToB,
    hChecks.2.2.1, hChecks.2.2.2.1, hChecks.2.2.2.2.1, hChecks.2.2.2.2.2.1,
    hChecks.2.2.2.2.2.2.2.2.1, hChecks.2.2.2.2.2.2.2.2.2.1, hChecks.2.2.2.2.2.2.2.2.2.2.1,
    hChecks.2.2.2.2.2.2.2.2.2.2.2.1, hChecks.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hChecks.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hChecks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hChecks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    concreteProofVec_ne_zero, concreteProofVec_tag, concreteVerifierCkptVec_ne_zero,
    concreteForgedProofVec_ne_zero, concreteForgedProofVec_tail⟩

theorem verifierInfraDeploy_inhabited
    (pool token system : solana_pubkey.Pubkey)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    Nonempty (VerifierInfraDeploy (mkPreGenesisKeys7 pool token system bytesRow)) :=
  ⟨mkConcreteVerifierInfraDeploy pool token system bytesRow⟩

/-! ## 4. Round-3 Post-`AS8C` Proof Upload & Devnet Execution Runner (`devnetExecRunner`) -/

/-- Empty `AccountInfo` slice used by the non-Pool upload call (`uploadProofsCall`). -/
def emptyAccountsSlice : Slice solana_account_info.AccountInfo :=
  Slice.from [] (by scalar_tac)

/-- Documented 4-byte Aspis proof-upload magic (`"ASPU"`, `r1_pool_adapter.rs:42`). -/
def uploadProofsMagic : List U8 := [65#u8, 83#u8, 80#u8, 85#u8]

/-- Exact writable account metas `[infra.proofKey, infra.forgedProofKey]` for Round-3 proof upload. -/
def uploadProofsMetas {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks) :
    alloc.vec.Vec solana_instruction.account_meta.AccountMeta :=
  alloc.vec.Vec.from
    [{ pubkey := infra.proofKey, is_signer := false, is_writable := true },
     { pubkey := infra.forgedProofKey, is_signer := false, is_writable := true }]
    (by simp; scalar_tac)

/-- Non-Pool instruction targeting `infra.proofOwner` (`≠ pool`) with documented `"ASPU"` magic
and writable metas `[proofKey, forgedProofKey]` to upload both proof buffers AFTER Round 2 (`AS8C`). -/
def uploadProofsIx {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks) :
    solana_instruction.Instruction :=
  { program_id := infra.proofOwner
    accounts := uploadProofsMetas infra
    data := alloc.vec.Vec.from uploadProofsMagic (by simp [uploadProofsMagic]; scalar_tac) }

/-- Round-3 non-Pool `.direct` call uploading `infra.proofKey` and `infra.forgedProofKey` AFTER
Round 2 (`AS8C`). -/
def uploadProofsCall {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks) : ShaCall Unit :=
  .direct (uploadProofsIx infra) emptyAccountsSlice

/-- `paymentOwnedEntry (paymentCpiEntry dc lc emptyAccountsSlice)` fails at account index 0, so
`uploadProofsCall` issues ZERO SHA-256 queries (`ProgReadsBounded 0`). -/
theorem paymentOwnedEntry_emptyAccountsSlice_fail (dc : DataCells) (lc : LamportCells) :
    paymentOwnedEntry (paymentCpiEntry dc lc emptyAccountsSlice) = .fail .arrayOutOfBounds := by
  have hVal : (paymentCpiEntry dc lc emptyAccountsSlice).val = [] := by
    rw [cpi_entry_projection]
    unfold emptyAccountsSlice
    rw [Slice.from_val]
    rfl
  have hIdx0 : Slice.index_usize (paymentCpiEntry dc lc emptyAccountsSlice) 0#usize = .fail .arrayOutOfBounds := by
    simp [Slice.index_usize, hVal]
  simp only [paymentOwnedEntry, AspisRefine.Adapter.afterstate_bytes,
    AspisRefine.Adapter.proof_bytes, lift, bind_ok, hIdx0, bind_fail]

theorem uploadProofsCall_canonicalProgram_done {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks) (dc : DataCells) (lc : LamportCells) :
    (uploadProofsCall infra).canonicalProgram dc lc = .done (.fail .arrayOutOfBounds) := by
  change canonicalReplyReads dc lc (uploadProofsIx infra) emptyAccountsSlice = .done (.fail .arrayOutOfBounds)
  unfold canonicalReplyReads
  rw [paymentOwnedEntry_emptyAccountsSlice_fail dc lc]
  rfl

theorem uploadProofsCall_progReadsBounded_zero {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks) (dc : DataCells) (lc : LamportCells) :
    ProgReadsBounded 0 (toHonestProg ((uploadProofsCall infra).canonicalProgram dc lc)) := by
  rw [uploadProofsCall_canonicalProgram_done]
  trivial

/-- Update state with the uploaded proof buffers (`infra.proofKey` and `infra.forgedProofKey`),
leaving all Pool accounts (`ks.vault`, `ks.master`, lanes, checkpoints, markers) untouched. -/
def applyProofUpload {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (st : PhysicalAccountState) : PhysicalAccountState :=
  fun k =>
    if k = infra.proofKey then
      { copied_owner := infra.proofOwner, copied_lamports := infra.proofLamports,
        copied_data := infra.proofData }
    else if k = infra.forgedProofKey then
      { copied_owner := infra.proofOwner, copied_lamports := infra.forgedProofLamports,
        copied_data := infra.forgedProofData }
    else st k

/-- **Documented System / Proof-Upload Precondition Gate (B12-5 fix)**:
A `.direct ix infos` proof-upload call commits under `devnetExecRunner` **if and only if**:
1. `ix.program_id = infra.proofOwner` (targets the upload program, `≠ ks.pool`),
2. `ix.data.val = uploadProofsMagic` (exact documented `"ASPU"` instruction data),
3. `ix.accounts = uploadProofsMetas infra` (exact two writable upload targets),
4. `infos.val = []` (matches the direct upload call envelope), AND
5. Both `infra.proofKey` and `infra.forgedProofKey` are currently uninitialized System-owned
   `0`-byte accounts in `entry` (System `create_account` precondition: prevents overwriting
   already-initialized or Pool-owned accounts and rejects duplicate upload replays). -/
def validProofUploadCall {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (entry : PhysicalAccountState) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) : Prop :=
  ix.program_id = infra.proofOwner ∧
  ix.data.val = uploadProofsMagic ∧
  ix.accounts = uploadProofsMetas infra ∧
  infos.val = [] ∧
  (entry infra.proofKey).copied_owner = ks.system ∧
  (entry infra.proofKey).copied_data = emptyVec5 ∧
  (entry infra.forgedProofKey).copied_owner = ks.system ∧
  (entry infra.forgedProofKey).copied_data = emptyVec5

/-- **Devnet-ordered execution runner (`devnetExecRunner`, B12-5 repaired)**:
- Pool calls (`.terminal c` with `c.pool = pool`): commits non-terminal calls (`AS8I`, `AS8D`,
  `AS8C`) iff `processTraceAt7S solanaSpec` succeeds, and folds ONLY the real `processTraceAt7S
  solanaSpec` log via `fold32` (never falling back to an oracle trace).
  (Note on Audit B12 Probe F1: `stepTx` itself is a frozen upstream function in
  `E2EHarvestCampaignTrace.lean` that computes `committed` for terminal `"ASQ8"` calls from
  `terminalCallSucceeded pool c ans`; feeding a synthetic `fakeAns` decoupled from `c.run` bypasses
  any runner, whereas every real campaign frame satisfies `AgaveExecutesPoolEntrypointRow`.)
- Non-Pool `.direct ix infos` calls: commits **ONLY** when `validProofUploadCall infra entry ix infos`
  holds (exact program ID, exact `"ASPU"` magic, exact writable metas, and uninitialized
  System-owned pre-state for both proof buffers), rejecting arbitrary `ix.data`, arbitrary metas,
  and replay uploads (defeating Audit B12 Probe F2). -/
def devnetExecRunner {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool) :
    CampaignValidatorRunner ks.pool where
  metas := metasOf
  signers := fun _ _ => [ks.payer]
  preprocess := fun st _ => debitFee st ks.payer 5000
  postState := fun st ev =>
    let entry := debitFee st ks.payer 5000
    match ev with
    | ⟨.terminal c, _, _⟩ =>
      if c.pool = ks.pool then
        if h : ∃ log, processTraceAt7S solanaSpec (envOf c.data) ks.pool c.accounts c.data [] =
            .ok (.Ok (), log) then
          fold32 u s v w lp entry (Classical.choose h)
        else entry
      else entry
    | ⟨.direct ix infos, _, _⟩ =>
      if validProofUploadCall infra entry ix infos then applyProofUpload infra entry else entry
  rollbackState := fun st _ => debitFee st ks.payer 5000
  body := bodyOf
  nonTerminalCommitted := fun st ev =>
    let entry := debitFee st ks.payer 5000
    match ev with
    | ⟨.terminal c, _, _⟩ =>
      if c.pool = ks.pool then
        decide (∃ log, processTraceAt7S solanaSpec (envOf c.data) ks.pool c.accounts c.data [] =
          .ok (.Ok (), log))
      else false
    | ⟨.direct ix infos, _, _⟩ => decide (validProofUploadCall infra entry ix infos)
  extraLog := fun _ _ => []

theorem devnetExecRunner_stepTx_snd_indep_own {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (c : ShaCall Unit) (ans : c.Answer) (own1 own2 : ShaHistory) :
    let runner := devnetExecRunner infra u s v w lp envOf metasOf bodyOf
    (stepTx ks.pool runner st ⟨c, ans, own1⟩).2 = (stepTx ks.pool runner st ⟨c, ans, own2⟩).2 := by
  intro runner
  cases c with
  | terminal tc =>
    dsimp only [stepTx, Transaction21.after, runner, devnetExecRunner]
  | direct ix infos =>
    dsimp only [stepTx, Transaction21.after, runner, devnetExecRunner]
    split <;> rfl

theorem devnetExecRunner_upload_post {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (ans : (uploadProofsCall infra).Answer) (own : ShaHistory)
    (hProofPre : (st infra.proofKey).copied_owner = ks.system ∧ (st infra.proofKey).copied_data = emptyVec5)
    (hForgedPre : (st infra.forgedProofKey).copied_owner = ks.system ∧ (st infra.forgedProofKey).copied_data = emptyVec5) :
    let runner := devnetExecRunner infra u s v w lp envOf metasOf bodyOf
    let res := stepTx ks.pool runner st ⟨uploadProofsCall infra, ans, own⟩
    res.1.1.committed = true ∧
    res.2 = applyProofUpload infra (debitFee st ks.payer 5000) ∧
    res.2 ks.vault = st ks.vault ∧
    res.2 infra.proofKey =
      { copied_owner := infra.proofOwner, copied_lamports := infra.proofLamports,
        copied_data := infra.proofData } ∧
    res.2 infra.forgedProofKey =
      { copied_owner := infra.proofOwner, copied_lamports := infra.forgedProofLamports,
        copied_data := infra.forgedProofData } := by
  intro runner res
  have hDebitProof : debitFee st ks.payer 5000 infra.proofKey = st infra.proofKey := by
    simp [debitFee, FeeRollback43, infra.hProofDisjoint.1]
  have hDebitForged : debitFee st ks.payer 5000 infra.forgedProofKey = st infra.forgedProofKey := by
    simp [debitFee, FeeRollback43, infra.hForgedDisjoint.1]
  have hValidUp : validProofUploadCall infra (debitFee st ks.payer 5000)
      (uploadProofsIx infra) emptyAccountsSlice := by
    refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change (alloc.vec.Vec.from uploadProofsMagic _).val = uploadProofsMagic
      rw [alloc.vec.Vec.from_val]
    · change (Slice.from ([] : List solana_account_info.AccountInfo) _).val = []
      rw [Slice.from_val]
    · rw [hDebitProof]; exact hProofPre.1
    · rw [hDebitProof]; exact hProofPre.2
    · rw [hDebitForged]; exact hForgedPre.1
    · rw [hDebitForged]; exact hForgedPre.2
  have hProgNe : (uploadProofsIx infra).program_id ≠ ks.pool := infra.hProofOwnNePool
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, devnetExecRunner, uploadProofsCall]
    rw [ite_eq_right hProgNe]
    exact decide_eq_true hValidUp
  have hAfter : res.2 = applyProofUpload infra (debitFee st ks.payer 5000) := by
    dsimp only [res, stepTx, Transaction21.after, runner, devnetExecRunner, uploadProofsCall]
    rw [ite_eq_right hProgNe, decide_eq_true hValidUp]
    simp only [↓reduceIte, hValidUp]
  have hVault : res.2 ks.vault = st ks.vault := by
    rw [hAfter]
    simp only [applyProofUpload, infra.hProofDisjoint.2.1.symm, infra.hForgedDisjoint.2.1.symm,
      ↓reduceIte, debitFee, FeeRollback43, ks.hPV.symm]
  have hProof : res.2 infra.proofKey =
      { copied_owner := infra.proofOwner, copied_lamports := infra.proofLamports,
        copied_data := infra.proofData } := by
    rw [hAfter]; simp [applyProofUpload]
  have hForged : res.2 infra.forgedProofKey =
      { copied_owner := infra.proofOwner, copied_lamports := infra.forgedProofLamports,
        copied_data := infra.forgedProofData } := by
    rw [hAfter]; simp [applyProofUpload, infra.hInfraPairwise.2.2.2.2.2.2.2.2.1.symm]
  exact ⟨hCom, hAfter, hVault, hProof, hForged⟩

/-- **Audit B12-5 Probe F2 Repair**: `devnetExecRunner` REJECTS `.direct` calls targeting
`infra.proofOwner` when `ix.data` does not equal `"ASPU"`, when `ix.accounts ≠ uploadProofsMetas`,
OR when `uploadProofsCall` is replayed after proof buffers have already been populated (`len = 56503 ≠ 0`). -/
theorem devnetExecRunner_direct_rejects_malformed_and_replay {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState)
    (badIx : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (ansBad : (ShaCall.direct (R := Unit) badIx infos).Answer)
    (ansRep : (uploadProofsCall infra).Answer)
    (hBadOwn : badIx.program_id = infra.proofOwner)
    (hBadData : badIx.data.val ≠ uploadProofsMagic)
    (hProofPre : (st infra.proofKey).copied_owner = ks.system ∧ (st infra.proofKey).copied_data = emptyVec5)
    (hForgedPre : (st infra.forgedProofKey).copied_owner = ks.system ∧ (st infra.forgedProofKey).copied_data = emptyVec5) :
    let runner := devnetExecRunner infra u s v w lp envOf metasOf bodyOf
    let resBad := stepTx ks.pool runner st ⟨.direct badIx infos, ansBad, []⟩
    let resUp := stepTx ks.pool runner st ⟨uploadProofsCall infra, ansRep, []⟩
    let resReplay := stepTx ks.pool runner resUp.2 ⟨uploadProofsCall infra, ansRep, []⟩
    resBad.1.1.committed = false ∧
    resBad.2 = debitFee st ks.payer 5000 ∧
    resReplay.1.1.committed = false ∧
    resReplay.2 = debitFee resUp.2 ks.payer 5000 := by
  intro runner resBad resUp resReplay
  have hBadNePool : badIx.program_id ≠ ks.pool := hBadOwn ▸ infra.hProofOwnNePool
  have hNotBad : ¬ validProofUploadCall infra (debitFee st ks.payer 5000) badIx infos :=
    fun h => hBadData h.2.1
  have hBadCom : resBad.1.1.committed = false := by
    dsimp only [resBad, stepTx, runner, devnetExecRunner]
    rw [ite_eq_right hBadNePool]
    exact decide_eq_false hNotBad
  have hBadPost : resBad.2 = debitFee st ks.payer 5000 := by
    dsimp only [resBad, stepTx, Transaction21.after, runner, devnetExecRunner]
    rw [ite_eq_right hBadNePool, decide_eq_false hNotBad]
    rfl
  obtain ⟨_, _, _, hUpProof, _⟩ :=
    devnetExecRunner_upload_post infra u s v w lp envOf metasOf bodyOf st ansRep [] hProofPre hForgedPre
  have hNotReplay : ¬ validProofUploadCall infra (debitFee resUp.2 ks.payer 5000)
      (uploadProofsIx infra) emptyAccountsSlice := by
    intro h
    have hD := h.2.2.2.2.2.1
    have hDeb : debitFee resUp.2 ks.payer 5000 infra.proofKey = resUp.2 infra.proofKey := by
      simp [debitFee, FeeRollback43, infra.hProofDisjoint.1]
    rw [hDeb, hUpProof] at hD
    have hLen := congrArg (fun v : alloc.vec.Vec U8 => v.val.length) hD
    change infra.proofData.val.length = emptyVec5.val.length at hLen
    rw [infra.hProofLen] at hLen
    have h0 : emptyVec5.val.length = 0 := by
      unfold emptyVec5; rw [alloc.vec.Vec.from_val]; rfl
    omega
  have hProgNe : (uploadProofsIx infra).program_id ≠ ks.pool := infra.hProofOwnNePool
  have hRepCom : resReplay.1.1.committed = false := by
    dsimp only [resReplay, stepTx, runner, devnetExecRunner, uploadProofsCall]
    rw [ite_eq_right hProgNe]
    exact decide_eq_false hNotReplay
  have hRepPost : resReplay.2 = debitFee resUp.2 ks.payer 5000 := by
    dsimp only [resReplay, stepTx, Transaction21.after, runner, devnetExecRunner, uploadProofsCall]
    rw [ite_eq_right hProgNe, decide_eq_false hNotReplay]
    rfl
  exact ⟨hBadCom, hBadPost, hRepCom, hRepPost⟩

theorem devnetExecRunner_agaveExec_upload {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (ans : (uploadProofsCall infra).Answer) (own : ShaHistory) :
    let runner := devnetExecRunner infra u s v w lp envOf metasOf bodyOf
    let step := stepTx ks.pool runner st ⟨uploadProofsCall infra, ans, own⟩
    step.1.1.committed = true →
    ∀ r ∈ step.1.1.instructions, AgaveExecutesPoolEntrypointRow ks.pool (rootEnvOf6 envOf r) r := by
  intro runner step _ r hr
  dsimp only [step, stepTx, uploadProofsCall, uploadProofsIx] at hr
  rw [ite_eq_right infra.hProofOwnNePool] at hr
  simp only [List.mem_singleton] at hr
  subst hr
  intro ix infos sg b a ok body hEq hProg
  cases hEq
  exact absurd hProg infra.hProofOwnNePool

/-! ## 5. Deterministic Call Builders (`buildPostPayoutDblCall`, `buildForgedCallWithMarker`) -/

/-- Deterministic Round-5 double-spend `TerminalCall Unit` built from `cWdr` by replacing ONLY
`cWdr.accounts[markerIdx]` with the occupied 208-byte post-payout marker account from `postWdrState`. -/
def buildPostPayoutDblCall
    (cWdr : TerminalCall Unit)
    (markerIdx : Usize)
    (maWdr : AspisX2.solana_account_info.AccountInfo)
    (postWdrState : PhysicalAccountState)
    (postMarkerCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8))) :
    TerminalCall Unit :=
  let postMarkerAcc : AspisX2.solana_account_info.AccountInfo :=
    { maWdr with owner := (postWdrState maWdr.key).copied_owner, data := postMarkerCell }
  { cWdr with accounts := setSliceAt cWdr.accounts markerIdx.val postMarkerAcc }

/-- Deterministic Round-6 forged-proof `TerminalCall Unit` (Audit B11 Finding B11-2 fix):
replaces **BOTH**:
1. `cWdr.accounts[markerIdx]` with the **current post-payout 208-byte occupied marker account**
   from `postWdrState` (defeating Audit B11 Probe D2's stale-marker finding), AND
2. `cWdr.accounts[proofIdx]` with the uploaded 56,503-byte forged proof account carrying
   `forgedProof55815` at `[688..56503]`. -/
def buildForgedCallWithMarker
    (cWdr : TerminalCall Unit)
    (markerIdx : Usize)
    (maWdr : AspisX2.solana_account_info.AccountInfo)
    (postWdrState : PhysicalAccountState)
    (postMarkerCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8)))
    (proofIdx : Usize)
    (proofAccWdr : AspisX2.solana_account_info.AccountInfo)
    (forgedProofKey proofOwner : solana_pubkey.Pubkey)
    (forgedProofCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8))) :
    TerminalCall Unit :=
  let postMarkerAcc : AspisX2.solana_account_info.AccountInfo :=
    { maWdr with owner := (postWdrState maWdr.key).copied_owner, data := postMarkerCell }
  let forgedProofAcc : AspisX2.solana_account_info.AccountInfo :=
    { proofAccWdr with key := forgedProofKey, owner := proofOwner, data := forgedProofCell }
  let accts1 := setSliceAt cWdr.accounts markerIdx.val postMarkerAcc
  { cWdr with accounts := setSliceAt accts1 proofIdx.val forgedProofAcc }

/-! ## 6. Exact Statement of `ValidWithdrawalExecutes` (Strictly Zero Universal Quantifiers) -/

/-- **ONE Named Conditional Non-Vacuity Hypothesis (`ValidWithdrawalExecutes`, Audit B12 repaired)**
(Owner decision 18 December 2026; empirical evidence: signed LiteSVM and live Solana devnet
payouts in `docs/v2-128/DEVNET.md` on branch `128-bit` and
`build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md`).

States ONLY concrete execution facts about ONE concrete devnet-ordered lifecycle history
`[cInit ("AS8I"), cDep ("AS8D"), cCkpt ("AS8C"), uploadProofsCall (non-Pool "ASPU"),
cWdr ("ASQ8"), cDbl (derived 208-byte occupied-marker replay), cForged (fresh-nullifier
unoccupied-marker "ASQ8" reaching verifier CPI with forgedProof55815)]` starting from
`deployState := s0_devnetDeploy ks infra` at ONE fixed oracle `H0`.

Every conjunct is concrete-history only (**STRICTLY ZERO universal quantifiers**, ZERO
`ProgReadsBounded`, ZERO completeness rows, ZERO soundness events):
- Conjuncts 1–4 (`AS8I` pool init): `DEVNET-HVZK.md` §4.2 `pool-init` tx `3dv9oK8A...`.
- Conjuncts 5–7 (`AS8D` deposit): `DEVNET-HVZK.md` §3 deposit `0.100 SOL` and `DEVNET.md` LiteSVM.
- Conjuncts 8–10 (`AS8C` checkpoint 0): `DEVNET-HVZK.md` §4.2 `checkpoint 0` tx `33iBZy5v...`.
- Conjunct 11 (post-`AS8I`/`AS8D`/`AS8C` Pool-owned native vault ≥ rent `890,880` AND proof
  buffers still uninitialized System-owned before Round-3 upload): `DEVNET-HVZK.md` §3.
- Conjuncts 12–17 (Round-4 native-SOL `ASQ8` withdrawal at `H0`):
  `DEVNET.md` 14 Dec 2026 8/8 matrix payments (SOL withdrawal fee 0 at 1,217,905 CU; fee 37 at
  1,222,263 CU) and `DEVNET-HVZK.md` §3 native withdrawals.
- Conjunct 18 (Round-5 double-spend `AccountInfo.data` cell link for the post-payout 208-byte
  occupied marker in `step4.2`): `DEVNET.md` 14 Dec 2026 12/12 on-chain negative/replay rejections
  and 40/40 LiteSVM `w24_lifecycle_negative`.
- Conjunct 19 (Round-6 fresh-nullifier / unoccupied-marker `"ASQ8"` forgery `cForged` on
  post-payout state `step4.2`, passing `prepareTrace32Reads` at `H0` to reach the verifier CPI
  while carrying the Round-3 uploaded `forgedProof55815` buffer from `step3.2`): `DEVNET.md`
  14 Dec 2026 12/12 negative rejections and 40/40 LiteSVM `w24_lifecycle_negative`. -/
def ValidWithdrawalExecutes
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit) : Prop :=
  let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
  let deployState := s0_devnetDeploy ks infra
  let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
  let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
  let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
  let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
  let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩
  let step4 := stepTx pool runner step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩
  -- 1–4. Round 0 (`AS8I` pool initialization on `pool` / `ks.master`; `DEVNET-HVZK.md` §4.2 `pool-init`):
  cInit.pool = pool ∧
  cInit.data.val.take 4 = magicAS8I_cond ∧
  (∃ mInitAcc, Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc ∧ mInitAcc.key = ks.master) ∧
  (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit)) ∧
  -- 5–7. Round 1 (`AS8D` native-SOL deposit on `pool`; `DEVNET-HVZK.md` §3, `DEVNET.md` LiteSVM):
  cDep.pool = pool ∧
  cDep.data.val.take 4 = magicAS8D_cond ∧
  (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep)) ∧
  -- 8–10. Round 2 (`AS8C` checkpoint 0 creation on `pool`; `DEVNET-HVZK.md` §4.2 `checkpoint 0`):
  cCkpt.pool = pool ∧
  cCkpt.data.val.take 4 = magicAS8C_cond ∧
  (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), logCkpt)) ∧
  -- 11. Post-`AS8I`/`AS8D`/`AS8C` native vault initialized and funded above rent, and proof buffers still uninitialized:
  (NativeVaultShape pool (step2.2 ks.vault) ∧
   890880 ≤ (step2.2 ks.vault).copied_lamports.val ∧
   (step2.2 infra.proofKey).copied_owner = system ∧
   (step2.2 infra.proofKey).copied_data = emptyVec5 ∧
   (step2.2 infra.forgedProofKey).copied_owner = system ∧
   (step2.2 infra.forgedProofKey).copied_data = emptyVec5) ∧
  -- 12–17. Round 4 (valid native-SOL `ASQ8` withdrawal at fixed oracle `H0`; `DEVNET.md` 14 Dec 2026 8/8 matrix payments):
  cWdr.pool = pool ∧
  hasTerminalMagic cWdr.data ∧
  (∃ mWdrAcc, Slice.index_usize cWdr.accounts 0#usize = .ok mWdrAcc ∧ mWdrAcc.key = ks.master) ∧
  IsNativeVaultWithdrawal9 pool ks.vault cWdr ∧
  (∃ logWdr, processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr)) ∧
  terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true ∧
  -- 18. Round 5 (concrete-history `AccountInfo.data` cell alignment for the post-payout 208-byte marker in `step4.2`;
  --     ZERO `ProgReadsBounded`, ZERO universal quantifiers):
  (∃ (inputsWdr : pair_forest.TerminalInputsV1) (is_nativeWdr : Bool)
     (layoutWdr : pair_forest.PairForestSpendLayoutV1)
     (maWdr : solana_account_info.AccountInfo)
     (postMarkerCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8))),
    pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
    vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr ∧
    pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
      inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr) ∧
    Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr ∧
    (cellBytes1 ∘ dc) postMarkerCell = (step4.2 maWdr.key).copied_data.deref) ∧
  -- 19. Round 6 (B12-2: concrete fresh-nullifier, unoccupied-marker `"ASQ8"` call `cForged` on post-payout
  --     state `step4.2` that passes `prepareTrace32Reads` at `H0` to reach the verifier CPI while carrying
  --     the Round-3 uploaded `forgedProof55815` buffer from `step3.2`; ZERO universal quantifiers):
  (cForged.pool = pool ∧
   hasTerminalMagic cForged.data ∧
   ∃ (inputsWdr : pair_forest.TerminalInputsV1) (nWdr : NullifierWords)
     (is_nativeWdr : Bool) (layoutWdr : pair_forest.PairForestSpendLayoutV1)
     (maWdr : solana_account_info.AccountInfo)
     (inputsF : pair_forest.TerminalInputsV1) (nF : NullifierWords)
     (is_nativeF : Bool) (layoutF : pair_forest.PairForestSpendLayoutV1)
     (freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo)
     (readyF : nullifier.PlannedPairForestNullifierMarkerV1)
     (wpF fpF : Option pair_forest.TerminalWithdrawalPlanV1)
     (crF : Option Usize) (rtF : Unit) (lF : List (Entry32 Unit)),
     pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
     aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
       inputsWdr.request.public = .ok nWdr ∧
     vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr ∧
     pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
       inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr) ∧
     Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr ∧
     pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
     aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
       inputsF.request.public = .ok nF ∧
     nF ≠ nWdr ∧
     vault.is_native_sol_identity_v1 inputsF.master.identity = .ok is_nativeF ∧
     pair_forest.plan_pair_forest_spend_layout_v1 pool cForged.accounts
       inputsF.lane inputsF.withdrawal inputsF.has_fee is_nativeF inputsF.hints = .ok (.Ok layoutF) ∧
     Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
     freshMarkerAcc.key ≠ maWdr.key ∧
     (step4.2 freshMarkerAcc.key).copied_owner = system ∧
     (step4.2 freshMarkerAcc.key).copied_data = emptyVec5 ∧
     (cellBytes1 ∘ dc) freshMarkerAcc.data = (step4.2 freshMarkerAcc.key).copied_data.deref ∧
     outcome (sharedDigest H0) (prepareTrace32Reads solana pool cForged.accounts inputsF cForged.rent () []) =
       .ok ((.Ok (layoutF, readyF, wpF, fpF, crF), rtF), lF) ∧
     Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
     forgedProofAcc.key = infra.forgedProofKey ∧
     forgedProofAcc.owner = infra.proofOwner ∧
     (cellBytes1 ∘ dc) forgedProofAcc.data = (step3.2 infra.forgedProofKey).copied_data.deref)

/-! ## 7. Shared Execution Helpers for `devnetExecRunner` (`AS8I`, `AS8D`, `AS8C`, `ASQ8`, `SourceStart`) -/

theorem not_hasTerminalMagic_of_ckpt (data : Slice U8)
    (h : data.val.take 4 = magicAS8C_cond) : ¬ hasTerminalMagic data := by
  intro hT
  unfold hasTerminalMagic at hT
  rw [h] at hT
  exact absurd hT (by unfold magicAS8C_cond; decide)

theorem devnetExecRunner_agaveExec_nonTerminal {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (hNotTerm : ¬ hasTerminalMagic c.data) :
    let runner := devnetExecRunner infra u s v w lp envH0 metasOf bodyOf
    let step := stepTx ks.pool runner st ⟨.terminal c, ans, own⟩
    step.1.1.committed = true →
    ∀ r ∈ step.1.1.instructions, AgaveExecutesPoolEntrypointRow ks.pool (rootEnvOf6 envH0 r) r := by
  intro runner step hCom r hr
  dsimp only [step, stepTx] at hCom hr
  rw [ite_eq_right (fun h => hNotTerm h.2)] at hCom
  simp only [List.mem_singleton] at hr
  subst hr
  intro ix infos sg b a ok body hEq hProg _
  cases hEq
  dsimp only [runner, devnetExecRunner] at hCom
  rw [ite_eq_left hProg] at hCom
  have hEx := of_decide_eq_true hCom
  obtain ⟨log, hLog⟩ := hEx
  have hSlice : (vecOfSlice c.data).slice = c.data := vecOfSlice_slice c.data
  dsimp only [rootEnvOf6]
  rw [hSlice]
  exact (processAt7V_logged_iff solanaSpec (envH0 c.data) ks.pool c.accounts c.data (.Ok ())).mpr ⟨log, hLog⟩

theorem devnetExecRunner_agaveExec_terminal_of_solanaSpec {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (hSolOk : ∃ log, processTraceAt7S solanaSpec (envH0 c.data) ks.pool c.accounts c.data [] =
      .ok (.Ok (), log)) :
    let runner := devnetExecRunner infra u s v w lp envH0 metasOf bodyOf
    let step := stepTx ks.pool runner st ⟨.terminal c, ans, own⟩
    step.1.1.committed = true →
    ∀ r ∈ step.1.1.instructions, AgaveExecutesPoolEntrypointRow ks.pool (rootEnvOf6 envH0 r) r := by
  intro runner step _ r hr
  dsimp only [step, stepTx] at hr
  simp only [List.mem_singleton] at hr
  subst hr
  intro ix infos sg b a ok body hEq hProg _
  cases hEq
  obtain ⟨log, hLog⟩ := hSolOk
  have hSlice : (vecOfSlice c.data).slice = c.data := vecOfSlice_slice c.data
  dsimp only [rootEnvOf6]
  rw [hSlice]
  exact (processAt7V_logged_iff solanaSpec (envH0 c.data) ks.pool c.accounts c.data (.Ok ())).mpr ⟨log, hLog⟩

theorem devnetExecRunner_init_commits {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (cInit : TerminalCall Unit)
    (ans : (ShaCall.terminal cInit).Answer) (own : ShaHistory)
    (hPool : cInit.pool = ks.pool)
    (hMagic : cInit.data.val.take 4 = magicAS8I_cond)
    (hInitExec : ∃ logInit, processTraceAt7S solanaSpec (envH0 cInit.data) ks.pool cInit.accounts cInit.data [] =
      .ok (.Ok (), logInit)) :
    let runner := devnetExecRunner infra u s v w lp envH0 metasOf bodyOf
    let res := stepTx ks.pool runner st ⟨.terminal cInit, ans, own⟩
    res.1.1.committed = true ∧
    ∃ (logInit : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (rInit : Execution21),
      processTraceAt7S solanaSpec (envH0 cInit.data) ks.pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit) ∧
      res.1.1.instructions = [rInit] ∧
      rInit.RootSuccess ∧
      rInit.pre = debitFee st ks.payer 5000 ∧
      rInit.post = fold32 u s v w lp (debitFee st ks.payer 5000) logInit ∧
      res.2 = fold32 u s v w lp (debitFee st ks.payer 5000) logInit := by
  intro runner res
  have hNotTerm : ¬ hasTerminalMagic cInit.data := not_hasTerminalMagic_of_init cInit.data hMagic
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, devnetExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hPool, decide_eq_true hInitExec]
  obtain ⟨logInit, hTrace⟩ := hInitExec
  have hEx : ∃ l, processTraceAt7S solanaSpec (envH0 cInit.data) ks.pool cInit.accounts cInit.data [] = .ok (.Ok (), l) :=
    ⟨logInit, hTrace⟩
  have hCh : Classical.choose hEx = logInit :=
    (Prod.mk.inj (Result.ok_injective ((Classical.choose_spec hEx).symm.trans hTrace))).2
  refine ⟨hCom, logInit, _, hTrace, rfl, hCom, rfl, ?_, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, devnetExecRunner]
    have hCom' : (if cInit.pool = ks.pool ∧ hasTerminalMagic cInit.data then terminalCallSucceeded ks.pool cInit ans
        else if cInit.pool = ks.pool then
          decide (∃ log, processTraceAt7S solanaSpec (envH0 cInit.data) ks.pool cInit.accounts cInit.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, devnetExecRunner]
    have hCom' : (if cInit.pool = ks.pool ∧ hasTerminalMagic cInit.data then terminalCallSucceeded ks.pool cInit ans
        else if cInit.pool = ks.pool then
          decide (∃ log, processTraceAt7S solanaSpec (envH0 cInit.data) ks.pool cInit.accounts cInit.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]

theorem devnetExecRunner_dep_commits {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (cDep : TerminalCall Unit)
    (ans : (ShaCall.terminal cDep).Answer) (own : ShaHistory)
    (hPool : cDep.pool = ks.pool)
    (hMagic : cDep.data.val.take 4 = magicAS8D_cond)
    (hDepExec : ∃ logDep, processTraceAt7S solanaSpec (envH0 cDep.data) ks.pool cDep.accounts cDep.data [] =
      .ok (.Ok (), logDep)) :
    let runner := devnetExecRunner infra u s v w lp envH0 metasOf bodyOf
    let res := stepTx ks.pool runner st ⟨.terminal cDep, ans, own⟩
    res.1.1.committed = true ∧
    ∃ (logDep : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (rDep : Execution21),
      processTraceAt7S solanaSpec (envH0 cDep.data) ks.pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep) ∧
      2 ≤ logDep.length ∧ (∀ e, logDep ≠ [e]) ∧
      res.1.1.instructions = [rDep] ∧
      rDep.RootSuccess ∧
      rDep.pre = debitFee st ks.payer 5000 ∧
      rDep.post = fold32 u s v w lp (debitFee st ks.payer 5000) logDep ∧
      res.2 = fold32 u s v w lp (debitFee st ks.payer 5000) logDep := by
  intro runner res
  have hNotTerm : ¬ hasTerminalMagic cDep.data := not_hasTerminalMagic_of_deposit cDep.data hMagic
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, devnetExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hPool, decide_eq_true hDepExec]
  obtain ⟨logDep, hTrace⟩ := hDepExec
  have hEx : ∃ l, processTraceAt7S solanaSpec (envH0 cDep.data) ks.pool cDep.accounts cDep.data [] = .ok (.Ok (), l) :=
    ⟨logDep, hTrace⟩
  have hCh : Classical.choose hEx = logDep :=
    (Prod.mk.inj (Result.ok_injective ((Classical.choose_spec hEx).symm.trans hTrace))).2
  have hGe2 : 2 ≤ logDep.length ∧ ∀ e, logDep ≠ [e] :=
    processTraceAt7S_deposit_len_ge (envH0 cDep.data) ks.pool cDep.accounts cDep.data logDep hMagic hTrace
  refine ⟨hCom, logDep, _, hTrace, hGe2.1, hGe2.2, rfl, hCom, rfl, ?_, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, devnetExecRunner]
    have hCom' : (if cDep.pool = ks.pool ∧ hasTerminalMagic cDep.data then terminalCallSucceeded ks.pool cDep ans
        else if cDep.pool = ks.pool then
          decide (∃ log, processTraceAt7S solanaSpec (envH0 cDep.data) ks.pool cDep.accounts cDep.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, devnetExecRunner]
    have hCom' : (if cDep.pool = ks.pool ∧ hasTerminalMagic cDep.data then terminalCallSucceeded ks.pool cDep ans
        else if cDep.pool = ks.pool then
          decide (∃ log, processTraceAt7S solanaSpec (envH0 cDep.data) ks.pool cDep.accounts cDep.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]

theorem devnetExecRunner_ckpt_commits {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (cCkpt : TerminalCall Unit)
    (ans : (ShaCall.terminal cCkpt).Answer) (own : ShaHistory)
    (hPool : cCkpt.pool = ks.pool)
    (hMagic : cCkpt.data.val.take 4 = magicAS8C_cond)
    (hCkptExec : ∃ logCkpt, processTraceAt7S solanaSpec (envH0 cCkpt.data) ks.pool cCkpt.accounts cCkpt.data [] =
      .ok (.Ok (), logCkpt)) :
    let runner := devnetExecRunner infra u s v w lp envH0 metasOf bodyOf
    let res := stepTx ks.pool runner st ⟨.terminal cCkpt, ans, own⟩
    res.1.1.committed = true ∧
    ∃ (logCkpt : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (rCkpt : Execution21),
      processTraceAt7S solanaSpec (envH0 cCkpt.data) ks.pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), logCkpt) ∧
      res.1.1.instructions = [rCkpt] ∧
      rCkpt.RootSuccess ∧
      rCkpt.pre = debitFee st ks.payer 5000 ∧
      rCkpt.post = fold32 u s v w lp (debitFee st ks.payer 5000) logCkpt ∧
      res.2 = fold32 u s v w lp (debitFee st ks.payer 5000) logCkpt := by
  intro runner res
  have hNotTerm : ¬ hasTerminalMagic cCkpt.data := not_hasTerminalMagic_of_ckpt cCkpt.data hMagic
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, devnetExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hPool, decide_eq_true hCkptExec]
  obtain ⟨logCkpt, hTrace⟩ := hCkptExec
  have hEx : ∃ l, processTraceAt7S solanaSpec (envH0 cCkpt.data) ks.pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), l) :=
    ⟨logCkpt, hTrace⟩
  have hCh : Classical.choose hEx = logCkpt :=
    (Prod.mk.inj (Result.ok_injective ((Classical.choose_spec hEx).symm.trans hTrace))).2
  refine ⟨hCom, logCkpt, _, hTrace, rfl, hCom, rfl, ?_, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, devnetExecRunner]
    have hCom' : (if cCkpt.pool = ks.pool ∧ hasTerminalMagic cCkpt.data then terminalCallSucceeded ks.pool cCkpt ans
        else if cCkpt.pool = ks.pool then
          decide (∃ log, processTraceAt7S solanaSpec (envH0 cCkpt.data) ks.pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, devnetExecRunner]
    have hCom' : (if cCkpt.pool = ks.pool ∧ hasTerminalMagic cCkpt.data then terminalCallSucceeded ks.pool cCkpt ans
        else if cCkpt.pool = ks.pool then
          decide (∃ log, processTraceAt7S solanaSpec (envH0 cCkpt.data) ks.pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]

/-- Round 4 (`ASQ8` withdrawal at `H0` under `devnetExecRunner`): commits, derives `4 ≤ logWdr.length`,
`verifierRecords logWdr ≠ []`, `nWdr ∈ committedNullifiersForMaster`, and strict native vault debit
(`0 < wplan.amount.val`, post-withdrawal vault strictly lower than pre-withdrawal vault). -/
theorem devnetExecRunner_wdr_commits_at_H0_and_debits_vault
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (ks : PoolWitnessKeys6)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy ks)
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (cWdr : TerminalCall Unit) (own : ShaHistory)
    (mAcc : solana_account_info.AccountInfo)
    (hPool : cWdr.pool = ks.pool)
    (hMagic : hasTerminalMagic cWdr.data)
    (hIdx0 : Slice.index_usize cWdr.accounts 0#usize = .ok mAcc)
    (hMasterKey : mAcc.key = ks.master)
    (hNative : IsNativeVaultWithdrawal9 ks.pool ks.vault cWdr)
    (hWdrExec : ∃ logWdr, processTraceAt7S solanaSpec (envH0 cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
      .ok (.Ok (), logWdr))
    (hSuccH0 : terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true) :
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envH0 metasOf bodyOf
    let ansH0 := (ShaCall.terminal cWdr).run dc lc H0
    let res := stepTx ks.pool runner st ⟨.terminal cWdr, ansH0, own⟩
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports [trackedVault ks.vault]
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnvOf6 envH0 r) r) →
    res.1.1.committed = true ∧
    ∃ (logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (rWdr : Execution21)
      (inputsWdr : pair_forest.TerminalInputsV1) (nWdr : NullifierWords)
      (wplan : vault.NativeWithdrawalTransferPlanV1),
      processTraceAt7S solanaSpec (envH0 cWdr.data) ks.pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr) ∧
      4 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧ verifierRecords logWdr ≠ [] ∧
      pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputsWdr.request.public = .ok nWdr ∧
      res.1.1.instructions = [rWdr] ∧
      rWdr.RootSuccess ∧
      rWdr.pre = debitFee st ks.payer 5000 ∧
      rWdr.post = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) logWdr ∧
      res.2 = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) logWdr ∧
      AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master [res.1] = [nWdr] ∧
      0 < wplan.amount.val ∧
      (res.2 ks.vault).copied_lamports.val + wplan.amount.val = (st ks.vault).copied_lamports.val ∧
      (res.2 ks.vault).copied_lamports.val < (st ks.vault).copied_lamports.val := by
  intro runner ansH0 res hAdopted
  have hSol := solanaSpecExecRunner_wdr_commits_at_H0_and_debits_vault dc lc H0 cellBytes1 ks cellLamports
    rows envH0 metasOf bodyOf st cWdr own mAcc hPool hMagic hIdx0 hMasterKey hNative hWdrExec hSuccH0
    hAdopted
  rcases hSol with ⟨hCom, _, logWdr, rWdr, inputsWdr, nWdr, wplan, hTr, _, hNeSing, hVerNe, hGe4,
    hLoad, hNull, hInsts, hSucc, hPre, hPost, hAfter, _, hSingle, hPos, hEq, hLt⟩
  exact ⟨hCom, logWdr, rWdr, inputsWdr, nWdr, wplan, hTr, hGe4, hNeSing, hVerNe, hLoad, hNull,
    hInsts, hSucc, hPre, hPost, hAfter, hSingle, hPos, hEq, hLt⟩

/-- Constructive `SourceStart` on `txInit` from `s0_devnetDeploy ks infra` with ZERO completeness
rows (`hMasterBytes`, `hClean`, `hInitCommitted`, `hInitMagic`, `hInitMasterKey` are all proved;
only the two obstructed `SourceStart` `O-ref` fields `boxFromVec` and `hInitBody` remain). -/
def devnetExecRunner_sourceStart_cond
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (cInit : TerminalCall Unit) (ans : (ShaCall.terminal cInit).Answer) (own : ShaHistory)
    (mInitAcc : solana_account_info.AccountInfo)
    (hInitPool : cInit.pool = pool)
    (hInitMagic : cInit.data.val.take 4 = magicAS8I_cond)
    (hInitIdx0 : Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc)
    (hInitMaster : mInitAcc.key = (mkPreGenesisKeys7 pool token system rows.bytesRow).master)
    (hInitExec : ∃ logInit, processTraceAt7S solanaSpec (envH0 cInit.data) pool cInit.accounts cInit.data [] =
      .ok (.Ok (), logInit))
    (boxFromVec : BoxArrayFromVec8 Lane12)
    (hInitBody :
      let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
      let deployState := s0_devnetDeploy ks infra
      let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envH0 metasOf bodyOf
      let txInit := (stepTx pool runner deployState ⟨.terminal cInit, ans, own⟩).1
      let rInit : Execution21 :=
        .call { program_id := cInit.pool
                accounts := metasOf deployState ⟨.terminal cInit, ans, own⟩
                data := vecOfSlice cInit.data }
          cInit.accounts [ks.payer] (debitFee deployState ks.payer 5000)
          (runner.postState deployState ⟨.terminal cInit, ans, own⟩)
          txInit.1.committed
          (bodyOf deployState ⟨.terminal cInit, ans, own⟩).toExec
      let rowsH := rowsAtOracle rows dc lc H
      ∀ initEnv,
        PoolRootEntrypointNoG2 (oracleSpec dc lc H) initEnv pool (cellBytes1 ∘ dc) cellLamports
          rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost rowsH.lamportPost rInit →
        ∀ rent log,
          initEnv.rent = .ok (.Ok rent) →
          initializeTrace solana pool cInit.accounts cInit.data rent () [] = .ok ((.Ok (), ()), log) →
          indexedBodyRows rowsH.unsigned rowsH.signed rInit.pre
            (bodyOf deployState ⟨.terminal cInit, ans, own⟩).toExec log) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let deployState := s0_devnetDeploy ks infra
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envH0 metasOf bodyOf
    SourceStart dc lc H pool token system ks.master concreteMasterBytes
      (cellBytes1 ∘ dc) cellLamports (rowsAtOracle rows dc lc H)
      (stepTx pool runner deployState ⟨.terminal cInit, ans, own⟩).1 where
  hMasterBytes := (Classical.choose_spec (rows.bytesRow.2 concreteMasterBytes)).2
  boxFromVec := boxFromVec
  hClean := s0_devnetDeploy_preInitClean (mkPreGenesisKeys7 pool token system rows.bytesRow)
    infra concreteMasterBytes
  initRoot :=
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let deployState := s0_devnetDeploy ks infra
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envH0 metasOf bodyOf
    let txInit := (stepTx pool runner deployState ⟨.terminal cInit, ans, own⟩).1
    .call { program_id := cInit.pool
            accounts := metasOf deployState ⟨.terminal cInit, ans, own⟩
            data := vecOfSlice cInit.data }
      cInit.accounts [ks.payer] (debitFee deployState ks.payer 5000)
      (runner.postState deployState ⟨.terminal cInit, ans, own⟩)
      txInit.1.committed
      (bodyOf deployState ⟨.terminal cInit, ans, own⟩).toExec
  initTail := []
  hInitCommitted := by
    have hNotTerm : ¬ hasTerminalMagic cInit.data := by
      intro hT; unfold hasTerminalMagic at hT; rw [hInitMagic] at hT; exact absurd hT (by unfold magicAS8I_cond; decide)
    dsimp only [stepTx, devnetExecRunner, mkPreGenesisKeys7]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hInitPool, decide_eq_true hInitExec]
  hInitInsts := rfl
  initIx := { program_id := cInit.pool
              accounts := metasOf (s0_devnetDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow) infra)
                ⟨.terminal cInit, ans, own⟩
              data := vecOfSlice cInit.data }
  initInfos := cInit.accounts
  initSg := [(mkPreGenesisKeys7 pool token system rows.bytesRow).payer]
  initB := debitFee (s0_devnetDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow) infra)
    (mkPreGenesisKeys7 pool token system rows.bytesRow).payer 5000
  initA :=
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    (devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envH0 metasOf bodyOf).postState
      (s0_devnetDeploy ks infra) ⟨.terminal cInit, ans, own⟩
  initOk :=
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    (stepTx pool
      (devnetExecRunner infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envH0 metasOf bodyOf)
      (s0_devnetDeploy ks infra) ⟨.terminal cInit, ans, own⟩).1.1.committed
  initBody :=
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    (bodyOf (s0_devnetDeploy ks infra) ⟨.terminal cInit, ans, own⟩).toExec
  hInitEq := rfl
  hInitProg := hInitPool
  hInitMagic := by rw [vecOfSlice_slice]; exact hInitMagic
  hInitBody := by
    intro initEnv hEp rent log hRent hTr
    rw [vecOfSlice_slice] at hTr
    exact hInitBody initEnv hEp rent log hRent hTr
  hInitMasterKey := ⟨mInitAcc, hInitIdx0, hInitMaster⟩

/-- Concrete rejected Pool call (`[0, 0, 0, 0]` magic): retained as a refutation utility. -/
def rejectedCallCond (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (slot : U64) (rent : solana_rent.Rent) : TerminalCall Unit where
  inst := solana
  pool := pool
  accounts := accounts
  data := rejectedPayload
  slot := slot
  rent := rent
  runtime := ()
  host := ()
  initial := []

/-! ## 8. Formal Obstruction for `SourceStart` `O-ref` Binders (`BoxArrayFromVec8 Lane12` & `hInitBody`) -/

/-- Parametric form of `BoxArrayFromVec8 T` over the two opaque `AspisX2` Rust stdlib externals
`alloc.vec.Vec.into_boxed_slice` and `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`. -/
def BoxArrayFromVec8ParamCond (T : Type)
    (intoBox : alloc.vec.Vec T → Result (Slice T))
    (boxTryFrom : Slice T → Result (core.result.Result (Array T 8#usize) (Slice T))) : Prop :=
  ∀ (v : alloc.vec.Vec T) (s : Slice T) (arr : Array T 8#usize),
    intoBox v = .ok s → boxTryFrom s = .ok (.Ok arr) → arr.val = v.val

/-- **Formal Obstruction (Audit B11 Finding B11-1 / Progress Rule)**:
Proves in Lean (using only `[propext, choice, Quot.sound]`) why NEITHER of the two universal
`SourceStart` `O-ref` fields required by frozen `theoremA5` and `theoremB6_inMemory` can be
derived from the owner-adopted runtime rows (13 December 2026) and concrete-history facts alone:
1. **`BoxArrayFromVec8 T`** (required by `SourceStart.boxFromVec` at `T = Lane12`): for any
   inhabited type `T`, total non-failing interpretations of `Vec::into_boxed_slice` and
   `Box<[T; 8]>::try_from` violate `BoxArrayFromVec8ParamCond T`, and neither opaque external is
   constrained by any owner-adopted runtime row.
2. **`hInitBody` (`indexedBodyRows` / `RuntimeCopyAt`)**: there exist `u`, `s`, `v`, `w`, `lp`,
   `execute`, and a 1-entry `invoke_signed_copy_owner_and_account_v1` log such that ALL of
   `CopyOwnerAndAccountFrame s`, `SignedCopyCpiReadbackRow32 execute u s v w lp`, and
   `AllocatePreservesOwnerRow` hold, yet for EVERY `body : Execution21`, whenever an
   `IndexedInitCopyRecord` occurs with `copy ≠ before key`, `indexedBodyRows u s before body log`
   is FALSE (because `CopyOwnerAndAccountFrame` constrains only non-writable keys and
   `SignedCopyCpiReadbackRow32` constrains only `invoke_signed_copy_v1`, not
   `invoke_signed_copy_owner_and_account_v1`).

Neither premise can be placed inside `ValidWithdrawalExecutes` because both are universal
statements (`∀ v s arr` and `∀ initEnv rent log`). Consequently, `nonvacuity_theoremA4_conditional`
and `nonvacuity_theoremB5_conditional` (which do not require `SourceStart`) carry ZERO non-adopted
binders, while `nonvacuity_theoremA5_conditional` and `nonvacuity_theoremB6_conditional` carry ONLY
these two formally obstructed `SourceStart` fields in addition to `ValidWithdrawalExecutes` and
the adopted rows. -/
theorem sourceStart_boxArray_and_initBody_obstruction
    {T : Type} (t0 : T)
    (system owner : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8)))
    (key : solana_pubkey.Pubkey)
    (acc1 : solana_account_info.AccountInfo)
    (hIdx1 : Slice.index_usize infos 1#usize = .ok acc1)
    (hAccKey : acc1.key = key) :
    -- 1. `BoxArrayFromVec8` obstruction:
    (∃ intoBox boxTryFrom,
      (∀ v, ∃ s, intoBox v = .ok s) ∧
      (∀ s, ∃ r, boxTryFrom s = .ok r) ∧
      ¬ BoxArrayFromVec8ParamCond T intoBox boxTryFrom) ∧
    -- 2. `indexedBodyRows` / `hInitBody` obstruction against adopted runtime rows:
    (∃ (u : InvocationPostState) (s : SignedInvocationPostState)
       (v : InvocationPostState) (w : WriteDataPostState)
       (lp : TransferLamportsPostState)
       (execute : SignedCopyOneSemantics)
       (before : PhysicalAccountState)
       (copy : account_write.AccountCopyV1),
      let rec0 : CallRecord Unit :=
        .invoke_signed_copy_owner_and_account_v1 () () ix infos seeds 0#usize 1#usize (.Ok (owner, copy))
      let log : List (Entry Unit) := [.pool rec0]
      let log32 : List (Entry32 Unit) := [.pool rec0]
      AspisE2E.PortH.L5.CopyOwnerAndAccountFrame s ∧
      SignedCopyCpiReadbackRow32 execute u s v w lp before log32 ∧
      AspisE2E.PortH.L5.AllocatePreservesOwnerRow system u s v w before log ∧
      (IndexedInitCopyRecord key copy rec0 →
        ∀ body : Execution21, ¬ indexedBodyRows u s before body log)) := by
  refine ⟨?_, ?_⟩
  · let intoBox : alloc.vec.Vec T → Result (Slice T) := fun v => .ok v.deref
    let arr0 : Array T 8#usize := Array.repeat 8#usize t0
    let boxTryFrom : Slice T → Result (core.result.Result (Array T 8#usize) (Slice T)) :=
      fun _ => .ok (.Ok arr0)
    refine ⟨intoBox, boxTryFrom, fun v => ⟨v.deref, rfl⟩, fun _ => ⟨.Ok arr0, rfl⟩, ?_⟩
    intro hBox
    have hEq := hBox (alloc.vec.Vec.new T) (alloc.vec.Vec.new T).deref arr0 rfl rfl
    have hLen := congrArg List.length hEq
    simp [arr0, Array.repeat_val, alloc.vec.Vec.new] at hLen
  · let u : InvocationPostState := fun _ _ st => st
    let s : SignedInvocationPostState := fun _ _ _ st => st
    let v : InvocationPostState := fun _ _ st => st
    let w : WriteDataPostState := fun _ _ _ _ st => st
    let lp : TransferLamportsPostState := fun _ _ _ st => st
    let execute : SignedCopyOneSemantics := fun _ _ _ _ => .ok (.Err .InvalidAccountData)
    let copy0 : account_write.AccountCopyV1 :=
      { copied_owner := owner, copied_lamports := 0#u64, copied_data := emptyVec5 }
    let copy1 : account_write.AccountCopyV1 :=
      { copied_owner := owner, copied_lamports := 1#u64, copied_data := emptyVec5 }
    let before : PhysicalAccountState := fun _ => copy0
    refine ⟨u, s, v, w, lp, execute, before, copy1, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _; rfl
    · exact ⟨trivial, trivial⟩
    · refine ⟨?_, trivial⟩
      intro _ _ _ _ _ hOwn; exact hOwn
    · intro hIdxRec body hBody
      obtain ⟨hSteps, hNeutral, hMatched, hCopies⟩ := hBody
      have hThread := AspisE2E.PortH.L5.thread_of_prior_atoms hSteps hNeutral
      rw [AspisE2E.PortH.L5.Sat.directSteps_calls] at hThread
      obtain ⟨middle, hTh⟩ := hThread
      have hSplit : ([Entry.pool (.invoke_signed_copy_owner_and_account_v1 () () ix infos seeds 0#usize 1#usize (.Ok (owner, copy1)))] : List (Entry Unit)) =
          ([] : List (CallRecord Unit)).map Entry.pool ++
          Entry.pool (.invoke_signed_copy_owner_and_account_v1 () () ix infos seeds 0#usize 1#usize (.Ok (owner, copy1))) :: [] := rfl
      obtain ⟨child, hReach, hPost⟩ :=
        AspisE2E.PortH.L5.reached_init_copy (u := u) (s := s) (v := v) (w := w)
          [] (.invoke_signed_copy_owner_and_account_v1 () () ix infos seeds 0#usize 1#usize (.Ok (owner, copy1))) []
          hTh hMatched rfl
      have hCopyAt := hCopies [] _ [] key copy1 child hSplit hIdxRec hReach
      obtain ⟨_, _, _, _, _, _, hShape, hRet, _, _⟩ := hIdxRec
      cases hShape
      change AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
        (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
        _ 0 ix infos seeds 0#usize 1#usize child at hCopyAt
      have hObs := hCopyAt hReach owner copy1 acc1 hRet hIdx1
      rw [hAccKey, hPost] at hObs
      change copy0 = copy1 at hObs
      have hLam : (0 : Nat) = 1 := congrArg (fun c : account_write.AccountCopyV1 => c.copied_lamports.val) hObs
      exact absurd hLam (by decide)

/-! ## 8b. B12-1: Nodup Functional-to-Syntactic Depth Bridge & Exact `ProgReadsBounded` Obstruction -/

private def AgreeOnBytes (S : Finset Bytes) (f H : Bytes → State) : Prop :=
  ∀ q ∈ S, H q = f q

private theorem nodup_functional_bound_implies_progReadsBounded_aux {α : Type} :
    ∀ (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
      (N : Nat) (S : Finset Bytes) (f : Bytes → State),
      (∀ H : Bytes → State, AgreeOnBytes S f H →
        (AspisV8R19.MemoizedProgramLaw.eval H p).1.length ≤ N ∧
        ((AspisV8R19.MemoizedProgramLaw.eval H p).1.map Prod.fst).Nodup ∧
        ∀ q ∈ (AspisV8R19.MemoizedProgramLaw.eval H p).1.map Prod.fst, q ∉ S) →
      ProgReadsBounded N (toHonestProg p)
  | .done _, _, _, _, _ => by simp [toHonestProg, ProgReadsBounded]
  | .ask q0 k, N, S, f, h => by
    have hf : AgreeOnBytes S f f := fun _ _ => rfl
    have h0 := h f hf
    have hLen0 : 1 ≤ N := by
      have h1 := h0.1
      simp only [AspisV8R19.MemoizedProgramLaw.eval, List.length_cons] at h1
      omega
    have hq0NotIn : q0 ∉ S := by
      apply h0.2.2 q0
      simp [AspisV8R19.MemoizedProgramLaw.eval]
    cases N with
    | zero => omega
    | succ N' =>
      intro a
      let S' : Finset Bytes := insert q0 S
      let f' : Bytes → State := Function.update f q0 a
      apply nodup_functional_bound_implies_progReadsBounded_aux (k a) N' S' f'
      intro H hAgree
      have hAgreeS : AgreeOnBytes S f H := by
        intro q hq
        have hNe : q ≠ q0 := fun hEq => hq0NotIn (hEq ▸ hq)
        have hIn : q ∈ S' := Finset.mem_insert_of_mem hq
        rw [hAgree q hIn]
        exact Function.update_of_ne hNe a f
      have hHq0 : H q0 = a := by
        rw [hAgree q0 (Finset.mem_insert_self q0 S)]
        exact Function.update_self q0 a f
      have hH := h H hAgreeS
      simp only [AspisV8R19.MemoizedProgramLaw.eval, hHq0, List.length_cons,
        List.map_cons, List.nodup_cons] at hH
      refine ⟨by omega, hH.2.1.2, ?_⟩
      intro q hq hqInS'
      rcases Finset.mem_insert.mp hqInS' with rfl | hqInS
      · exact hH.2.1.1 hq
      · exact hH.2.2 q (List.mem_cons_of_mem q0 hq) hqInS

/-- **Nodup Functional-to-Syntactic Depth Bridge (B12-1)**:
For ANY `Program Bytes State α` whose functional oracle evaluations issue at most `N` pairwise
distinct queries (`Nodup`), `ProgReadsBounded N (toHonestProg p)` holds WITHOUT needing to inspect
the program's internal representation — even when `p` was selected by `Classical.choose`! -/
theorem nodup_functional_bound_implies_progReadsBounded {α : Type}
    (N : Nat) (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (hLen : ∀ H : Bytes → State, (AspisV8R19.MemoizedProgramLaw.eval H p).1.length ≤ N)
    (hNodup : ∀ H : Bytes → State, ((AspisV8R19.MemoizedProgramLaw.eval H p).1.map Prod.fst).Nodup) :
    ProgReadsBounded N (toHonestProg p) :=
  nodup_functional_bound_implies_progReadsBounded_aux p N ∅ (fun _ => fun _ => 0) (fun H _ =>
    ⟨hLen H, hNodup H, fun _ _ h => by simp at h⟩)

/-- Monotonicity of syntactic `ProgReadsBounded` in the query budget. -/
theorem progReadsBounded_mono {α : Type} {N M : Nat} (hNM : N ≤ M)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (h : ProgReadsBounded N (toHonestProg p)) :
    ProgReadsBounded M (toHonestProg p) := by
  induction p generalizing N M with
  | done _ => simp [toHonestProg, ProgReadsBounded]
  | ask _ k ih =>
    cases N with
    | zero => exact False.elim h
    | succ N' =>
      cases M with
      | zero => omega
      | succ M' =>
        intro a
        exact ih a (by omega) (h a)

/-- **Exact Obstruction for `ProgReadsBounded 1587` on Repeated-Query Programs Behind `Classical.choose` (B12-1)**:
When a program `p` issues some query `q0` twice on functional runs (as happens on `cWdr` / `cForged`
inside `stage2Reads` under constant oracles where Merkle siblings collide, AND whenever
`loadedProgram` / `stage2Reads` are specified only via functional `∀ H` equality behind
`Classical.choose`), there exists a program `p'` that agrees with `p` on **EVERY** functional oracle
`H : Bytes → State` (identical query history `(eval H p').1 = (eval H p).1` and identical result
`(eval H p').2 = (eval H p).2`, hence satisfying `Realizes p' 1587` and every functional conjunct of
`terminal_loaded_canonical_history`), yet `¬ ProgReadsBounded 1587 (toHonestProg p')`.
Therefore `ProgReadsBounded 1587` on `cWdr` and `cForged` cannot be derived from frozen
`E2EPortHNightCanonicalCall.loadedProgram` without changing the frozen upstream definition; it is
required strictly by `theoremB6_*`'s headline binder `hC : OwnInClass` (`E2ETheoremB6.lean:292-294`). -/
theorem loadedProgram_progReadsBounded_obstruction {α : Type}
    (q0 : Bytes) (val : α) :
    let p_clean : AspisV8R19.MemoizedProgramLaw.Program Bytes State α :=
      .ask q0 (fun _ => .ask q0 (fun _ => .done val))
    let p_dead : AspisV8R19.MemoizedProgramLaw.Program Bytes State α :=
      .ask q0 (fun a1 => .ask q0 (fun a2 => if a1 = a2 then .done val else askShaN 2000 val))
    (∀ H : Bytes → State, AspisV8R19.MemoizedProgramLaw.eval H p_dead =
      AspisV8R19.MemoizedProgramLaw.eval H p_clean) ∧
    (∀ H : Bytes → State, (AspisV8R19.MemoizedProgramLaw.eval H p_dead).1.length ≤ 2) ∧
    ProgReadsBounded 2 (toHonestProg p_clean) ∧
    ¬ ProgReadsBounded 1587 (toHonestProg p_dead) := by
  intro p_clean p_dead
  have hNotAsk : ∀ (m q : Nat), q < m → ¬ ProgReadsBounded q (toHonestProg (askShaN m val)) := by
    intro m
    induction m with
    | zero => intro q hq; omega
    | succ m ih =>
      intro q hq
      cases q with
      | zero => intro h; exact h
      | succ q' => intro h; exact ih q' (by omega) (h (fun _ => 0))
  refine ⟨fun H => by simp [p_clean, p_dead, AspisV8R19.MemoizedProgramLaw.eval],
    fun H => by simp [p_dead, AspisV8R19.MemoizedProgramLaw.eval],
    fun _ _ => trivial, ?_⟩
  intro hB
  let s0 : State := fun _ => 0
  let s1 : State := fun _ => 1
  have hNe : s0 ≠ s1 := fun hEq => absurd (congrArg (fun f : State => f 0) hEq) (by decide)
  have h2 := hB s0 s1
  change ProgReadsBounded 1585 (toHonestProg (if s0 = s1 then .done val else askShaN 2000 val)) at h2
  rw [ite_eq_right hNe] at h2
  exact hNotAsk 2000 1585 (by decide) h2

/-! ## 9. Honest Non-Tautology (Refutability) of Real `ValidWithdrawalExecutes` -/

/-- **Non-tautology of real `ValidWithdrawalExecutes`**:
On a malformed call (`cInit.data` carrying `[0, 0, 0, 0]` magic instead of `"AS8I"`), the REAL
`ValidWithdrawalExecutes` hypothesis is provably `False`. -/
theorem validWithdrawalExecutes_refutable
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State)
    (accounts : Slice solana_account_info.AccountInfo) (slot0 : U64) (rent0 : solana_rent.Rent)
    (cDep cCkpt cWdr cForged : TerminalCall Unit) :
    ¬ ValidWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 (rejectedCallCond pool accounts slot0 rent0) cDep cCkpt cWdr cForged := by
  intro hV
  have hMagic := hV.2.1
  have h0 := congrArg (fun l => l[0]?) hMagic
  simp [rejectedCallCond, rejectedPayload, magicAS8I_cond, Array.to_slice] at h0

#print axioms H0_in_campaignMass_support_cond
#print axioms s0_devnetDeploy_preInitClean
#print axioms s0_devnetDeploy_not_poolTreeStateInv
#print axioms s0_devnetDeploy_has_registry_and_blocks_pool_only_sizes
#print axioms verifierInfraDeploy_inhabited
#print axioms mkConcreteVerifierInfraDeploy_adapter_crossfield_checks
#print axioms uploadProofsCall_progReadsBounded_zero
#print axioms devnetExecRunner_direct_rejects_malformed_and_replay
#print axioms nodup_functional_bound_implies_progReadsBounded
#print axioms loadedProgram_progReadsBounded_obstruction
#print axioms sourceStart_boxArray_and_initBody_obstruction
#print axioms validWithdrawalExecutes_refutable

end AspisE2E.ValidWithdrawal
