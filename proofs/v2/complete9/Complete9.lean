import complete9.PoolSettleNK9
import complete9.StepBoundNK9
import complete9.ChoiceBridgeNK9

/-!
# Composed Per-Step V2-PIN-8 Completeness for Any Reachable Honest Wallet State (`complete9/Complete9.lean`)

Top-level headline module for `complete9` on V2-PIN-8 (`AspisV2Pin8` `a99cc563` / staged `e2a85355`,
`AspisV2ProverPin8` `4c82b27d`, `AspisV2ClientPin8` `d9787e0d`, `AspisV2Pool` `25c09b9f`
master format v5 with stored `vault_authority_bump` at byte 50, `AspisTree16` `69a40d87` R16
split-key tree).

Every payment statement, prover input, valid 139-link `baseNK` AIR trace, verifier statement,
and canonical public slice in the headlines below is defined explicitly as a function of the
honest wallet choice `ch : HonestPaymentChoice9` (`ch.toPublicPayment`, `ch.toArgsNK hReach`,
`ch.toInputPairNK hReach hNoColl`, `ch.toValidTraceNK hReach hNoColl`, `ch.toVerifierStatement`,
`ch.toVerifierSlices`), and every prover/verifier bridge hypothesis (`TransitionOK`, 2,037-byte
public encoding, column correspondence, `InputBytesMatch`, `StatementValid`, `StatementMatch`,
`Inputs8NK`) is derived from `ch`, `Reachable9`, and `HistoryNoCollision9` in `ChoiceBridgeNK9`.

Headline theorems exported:
1. `reachable_honest_payment_accepts_and_settles_pin8`: deterministic end-to-end prover,
   inner-verifier, verifier-adapter, and Pool settlement for `ch`'s own payment from any
   reachable state `S`, with no inner verifier-acceptance premise and no free payment/trace/
   prover-input/bridge hypotheses, closing reachability (`Reachable9 ch.postState`).
2. `reachable_step_completeness_pin8`: per-payment-step quantitative prover-to-verifier
   completeness for `ch`'s own payment from any reachable state `S`, with no inner
   verifier-acceptance premise and no free `pay`/`u`/`valid`/`pub_v`/`o` or bridge hypotheses,
   proving per-proof failure probability `< 42078 / 10^13 < 4208 / 10^12`.
3. `reachable_wallet_realOut_step_bound_pin8`: per-payment-step non-publication bound wired
   through `Client7NK.client7_nk` and `GuardSZ.failure12NK` directly onto the real translated
   PIN-8 wallet execution (`realOut`) for `ch.toPublicPayment` and `ch.toArgsNK hReach`,
   proving per-proof non-publication `< 42078 / 10^13 < 4208 / 10^12`.
4. `v2_pin8_sol_and_spl_realisable9`: concrete multi-step non-vacuity witnesses for both
   native SOL and legacy SPL deployments.

Zero `sorry`, zero new axioms outside the 86-name baseline (`auditfix/axioms-pin6.tsv`).
Allocation success (`HonestDeviceAllocationsNK`, `HonestDeviceAllocations10NK`,
`VerifierAllocations`, `HonestDeviceAllocations9`) is an explicit named premise, never an axiom.
-/

noncomputable section
namespace V2.Complete9

open Aeneas Aeneas.Std
open AspisV2Prover.f5w24_prover
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24 V2.KeysProof
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.ZK3.Honest V2.ZK3.Campaign.Seeded.Online
open V2.Coupling.NK V2.Coupling.NK.Fourteen V2.Coupling.NK.Fourteen.Adaptive V2.Coupling.NK.Fifteen V2.Coupling.NK.Seven
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term V2.Sound.GeomDec
open V2Model.NK V2Model.NK.Privacy
open V2.NKWallet.Arith V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.ArithDecisionBridgeNK
open V2.NKWallet.Join.Client7NK
open V2.ClientProof.NK V2.ClientProof.Runtime.NK V2.ClientProof.RealHooks.NK
open V2.Complete9.RevNK V2.Complete9.HonestNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Explicit named premise for bounded `Vec::try_reserve_exact` allocation success on the
honest device and on-chain verifier/adapter (matching `VerifierAllocations` at the exact
120, 64, 60 quintic sizes plus the 888-byte adapter return-data buffer). Always passed as a
named hypothesis, never declared as an axiom. -/
def HonestDeviceAllocations9 : Prop :=
  (∀ (v : alloc.vec.Vec (Array U32 5#usize)) (n : Usize), n.val ∈ ([120, 64, 60] : List ℕ) →
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n =
      Result.ok (core.result.Result.Ok (), v)) ∧
  (∀ (v : alloc.vec.Vec U8),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v 888#usize =
      Result.ok (core.result.Result.Ok (), v))

/-- **Headline Theorem 1 (`reachable_honest_payment_accepts_and_settles_pin8`)**:
Composed deterministic end-to-end prover, inner-verifier, verifier-adapter, and Pool settlement
for `ch`'s own payment (`ch.toPublicPayment`, `ch.toInputPairNK hReach hNoColl`,
`ch.toValidTraceNK hReach hNoColl`, `ch.toVerifierStatement`, `ch.toVerifierSlices`) from any
reachable state `S` (`Reachable9`), `HistoryNoCollision9`, and any honest payment choice `ch`.

Every bridge hypothesis (`TransitionOK`, 2,037-byte public encoding, 27-column AIR trace
correspondence, `InputBytesMatch`, `StatementValid`, `StatementMatch`) is derived from `ch`,
`hReach`, and `hNoColl`. Only the named allocation premises, standard Aeneas library rows
(`drop`, `chunks`, `slices`, `widen`, `factor`), SHA-256 agreement, single-run non-failure/
non-seed-rejection/non-collision for `ch`'s own trace, and the Solana syscall and buffer-staging
contexts (`ctxV`, `hStmtCtx`, `hSlicesCtx`, `hProofBuf`, `ctxP`, `ctxE`) remain. -/
theorem reachable_honest_payment_accepts_and_settles_pin8
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (_alloc9 : HonestDeviceAllocations9)
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    {verifierId : solana_pubkey.Pubkey}
    {vAccounts : Slice AspisV2.solana_account_info.AccountInfo}
    {vData : Slice U8}
    (ctxV : AdapterCallContext9 ch verifierId vAccounts vData)
    (hStmtCtx : ctxV.stmt = ch.toVerifierStatement)
    (hSlicesCtx : ({ pay_bytes := Array.to_slice ctxV.payBytes
                     live_tree_bytes := ctxV.liveTreeBytes
                     afterstate_bytes := ctxV.afterstateBytes } : CanonicalPublicSlices) =
      ch.toVerifierSlices)
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocationsNK lo hi)
    (allocV : VerifierAllocations)
    (drop : V2.Refine.Rev.DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (H_ro : V2.MultiRho3.Hash)
    (hSHA : V2.Refine.SHA (V2.Coupling.block ∘ H_ro))
    (s_master : V2.Sound.RO.Digest)
    (hf : V2.Retry5.NK.isFailure
      (V2.Coupling.NK.driver H_ro (ch.toInputPairNK hReach hNoColl).pub
        (ch.toInputPairNK hReach hNoColl).trace s_master) = false)
    (hs : ¬ SeedRejectedNK ch.toPublicPayment (ch.toValidTraceNK hReach hNoColl) H_ro s_master)
    (hnc : ¬ HonestCollisionNK ch.toPublicPayment (ch.toValidTraceNK hReach hNoColl) H_ro s_master)
    (hProofBuf : ∀ out ranks k,
      V2.Coupling.NK.driver H_ro (ch.toInputPairNK hReach hNoColl).pub
        (ch.toInputPairNK hReach hNoColl).trace s_master = .ok (.Ok (out, ranks, k)) →
      ctxV.proofSlice = alloc.vec.Vec.deref out)
    {poolProgramId : solana_pubkey.Pubkey}
    {accounts : Slice AspisV2Pool.solana_account_info.AccountInfo}
    {ixData : Slice U8}
    {clock : AspisV2Pool.solana_clock.Clock} {rent : solana_rent.Rent}
    (ctxP : PoolSettlementContext9 ch ctxV
      AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      poolProgramId accounts ixData clock.slot rent ())
    (ctxE : PoolEntrypointContext9 ixData clock rent) :
    let u := ch.toInputPairNK hReach hNoColl
    ChoiceValidBundle9 ch ∧
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate ch.toPaymentPublic24 =
      Result.ok (core.result.Result.Ok ()) ∧
    ctxV.stmt.payment = ch.toPaymentPublic24 ∧
    (∃ out ranks k,
      V2.Coupling.NK.driver H_ro u.pub u.trace s_master = .ok (.Ok (out, ranks, k)) ∧
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32
        ctxV.stmt
        (some { pay_bytes := Array.to_slice ctxV.payBytes
                live_tree_bytes := ctxV.liveTreeBytes
                afterstate_bytes := ctxV.afterstateBytes })
        ctxV.proofSlice () = Result.ok (core.result.Result.Ok ())) ∧
    AspisV2Pin8.r1_pool_adapter_w24.process_w24 verifierId vAccounts vData =
      Result.ok (core.result.Result.Ok ctxV.responseVec) ∧
    AspisV2Pool.processor.process_instruction poolProgramId accounts ixData =
      Result.ok (core.result.Result.Ok ()) ∧
    Reachable9 H dk enc40 cfg accountSeed ch.postState := by
  intro u
  have ⟨htrans, hpub_ex, hcols⟩ := ch.choice_built_clauses_nk hReach hNoColl
  have ⟨inputs0, hvalid0, hstmt0⟩ := ch.choice_commonCaller_nk
  have inputs : InputBytesMatch ctxV.stmt
      (some { pay_bytes := Array.to_slice ctxV.payBytes
              live_tree_bytes := ctxV.liveTreeBytes
              afterstate_bytes := ctxV.afterstateBytes })
      (Strict.Run.publicBytes ch.toPublicPayment.data ch.toPublicPayment.envelope) := by
    rw [hStmtCtx, hSlicesCtx]; exact inputs0
  have hvalid_v : StatementValid ctxV.stmt := by rw [hStmtCtx]; exact hvalid0
  have hstmt_v : StatementMatch ctxV.stmt ch.toPublicPayment.data.toStatement := by
    rw [hStmtCtx]; exact hstmt0
  obtain ⟨out, ranks, k, hdrv, hVerOut⟩ :=
    honest_prover_driver_verified_nk ch.toPublicPayment rfl (ch.toValidTraceNK hReach hNoColl)
      u htrans hpub_ex hcols lo hi allocP allocV drop chunks slices widen factor ctxV.stmt
      (some { pay_bytes := Array.to_slice ctxV.payBytes
              live_tree_bytes := ctxV.liveTreeBytes
              afterstate_bytes := ctxV.afterstateBytes })
      inputs hvalid_v hstmt_v H_ro hSHA s_master hf hs hnc
  have hBufEq := hProofBuf out ranks k hdrv
  have hVerify : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32
      ctxV.stmt
      (some { pay_bytes := Array.to_slice ctxV.payBytes
              live_tree_bytes := ctxV.liveTreeBytes
              afterstate_bytes := ctxV.afterstateBytes })
      ctxV.proofSlice () = Result.ok (core.result.Result.Ok ()) := by
    rw [hBufEq]; exact hVerOut
  have hBundle := choice_spend_relation_valid9 hReach hNoColl ch
  have hVal := choice_paymentPublic24_validate9 ch
  have hPayStmt : ctxV.stmt.payment = ch.toPaymentPublic24 := by
    rw [hStmtCtx]; exact ch.toVerifierStatement_payment_eq
  have ⟨hAdapter, hPool, _hFresh⟩ :=
    process_instruction_asq2_settles_nk9 hReach hNoColl ch ctxV hVerify ctxP ctxE
  have ⟨_hStep, hNextReach⟩ := choice_step_next_reachable9 hReach hNoColl ch
  exact ⟨hBundle, hVal, hPayStmt, ⟨out, ranks, k, hdrv, hVerify⟩, hAdapter, hPool, hNextReach⟩

/-- **Headline Theorem 2 (`reachable_step_completeness_pin8`)**:
Composed per-payment-step quantitative completeness on V2-PIN-8 from any reachable honest wallet
state `S` (`Reachable9`) for `ch`'s own payment (`pay := ch.toPublicPayment`,
`valid := ch.toValidTraceNK hReach hNoColl`, `u := ch.toInputPairNK hReach hNoColl`,
`pub_v := ch.toVerifierStatement`, `o := some ch.toVerifierSlices`).

No free `pay`, `u`, `valid`, `pub_v`, `o`, or bridge hypotheses (`htrans`, `hpub_ex`, `hcols`,
`inputs`, `hvalid_v`, `hstmt_v`) appear in the signature; all are derived from `ch`, `hReach`,
and `hNoColl`. Only `HonestDeviceAllocations9`, `HonestDeviceAllocationsNK`,
`VerifierAllocations`, `HistoryNoCollision9`, and the standard Aeneas library rows
(`drop`, `chunks`, `slices`, `widen`, `factor`) remain. -/
theorem reachable_step_completeness_pin8
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (_alloc9 : HonestDeviceAllocations9)
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocationsNK lo hi)
    (allocV : VerifierAllocations)
    (drop : V2.Refine.Rev.DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor) :
    let pay := ch.toPublicPayment
    let valid := ch.toValidTraceNK hReach hNoColl
    let u := ch.toInputPairNK hReach hNoColl
    let pub_v := ch.toVerifierStatement
    let o := some ch.toVerifierSlices
    let U := singleStepTable pay valid
    let H_ro := Adaptive.oracle (fun _ : Unit => U) (n := 1) ()
    ChoiceValidBundle9 ch ∧
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate ch.toPaymentPublic24 =
      Result.ok (core.result.Result.Ok ()) ∧
    pub_v.payment = ch.toPaymentPublic24 ∧
    Reachable9 H dk enc40 cfg accountSeed ch.postState ∧
    V2.ZK3.Honest.chance (coins U 1)
      (fun z => ¬ AcceptedPublicationNK u pub_v o (H_ro z) (z.2 0)) < 42078 / 10 ^ 13 ∧
    V2.ZK3.Honest.chance (coins U 1)
      (fun z => ¬ AcceptedPublicationNK u pub_v o (H_ro z) (z.2 0)) < 4208 / 10 ^ 12 := by
  intro pay valid u pub_v o U H_ro
  have hBundle := choice_spend_relation_valid9 hReach hNoColl ch
  have hVal := choice_paymentPublic24_validate9 ch
  have hPayStmt := ch.toVerifierStatement_payment_eq
  have ⟨_hStep, hNextReach⟩ := choice_step_next_reachable9 hReach hNoColl ch
  have ⟨htrans, hpub_ex, hcols⟩ := ch.choice_built_clauses_nk hReach hNoColl
  have ⟨inputs, hvalid_v, hstmt_v⟩ := ch.choice_commonCaller_nk
  have ⟨hB1, hB2⟩ := single_step_prover_verifier_completeness_nk pay rfl valid u htrans hpub_ex hcols
    lo hi allocP allocV drop chunks slices widen factor pub_v o inputs hvalid_v hstmt_v
  exact ⟨hBundle, hVal, hPayStmt, hNextReach, hB1, hB2⟩

/-- **Headline Theorem 3 (`reachable_wallet_realOut_step_bound_pin8`)**:
Composed per-payment-step non-publication bound wired directly through `Client7NK.client7_nk` and
`GuardSZ.failure12NK` onto the real translated PIN-8 wallet driver (`Runtime.NK.executionNK` /
`Client.drive` → `realOut`) for `ch`'s own payment (`ch.toPublicPayment`, `ch.toArgsNK hReach`,
and `ch.choice_inputs8NK hReach hNoColl`) from any reachable state `S` (`Reachable9`). Proves
per-proof non-publication probability `< 42078 / 10^13 < 4208 / 10^12`. -/
theorem reachable_wallet_realOut_step_bound_pin8
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (_alloc9 : HonestDeviceAllocations9)
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    (extra : Unit → Finset V2.Sound.RO.Exchange.Bytes)
    (lo hi : SharedLoPoints)
    (other : V2.Retry5.NK.Output → Wire.Result)
    (io : V2.ClientProof.Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (plans : ∀ x, V2.MultiRho3.Randomness
        (tableOfNK v2Geometry (fun _ _ : Unit => ch.toPublicPayment)
          (fun _ _ : Unit => ch.toArgsNK hReach) (ch.choice_inputs8NK hReach hNoColl)
          (fun _ : Unit => singleStepClient) extra x) 1 →
      Unit → V2.Sound.RO.Digest → V2.Coupling.NK.Fifteen.Client.Disk →
      PMF (Fin 8 → V2.Coupling.NK.Fourteen.Worker.Plan))
    (cb : ∀ x, V2.MultiRho3.Randomness
        (tableOfNK v2Geometry (fun _ _ : Unit => ch.toPublicPayment)
          (fun _ _ : Unit => ch.toArgsNK hReach) (ch.choice_inputs8NK hReach hNoColl)
          (fun _ : Unit => singleStepClient) extra x) 1 → CallbacksNK Unit)
    (alloc : HonestDeviceAllocations10NK w lo hi)
    (published : ∀ x z,
      publicationNK
        (Adaptive.oracle
          (tableOfNK v2Geometry (fun _ _ : Unit => ch.toPublicPayment)
            (fun _ _ : Unit => ch.toArgsNK hReach) (ch.choice_inputs8NK hReach hNoColl)
            (fun _ : Unit => singleStepClient) extra) (n := 1) x z)
        mode (supplyOf w) (cb x z)) :
    let pay := ch.toPublicPayment
    let args := ch.toArgsNK hReach
    let honest := ch.choice_inputs8NK hReach hNoColl
    let S_tbl := tableOfNK v2Geometry (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest
      (fun _ : Unit => singleStepClient) extra
    let realOut : PMF (Unit × Wire.Result) :=
      (coins (S_tbl ()) 1).bind fun z =>
        let Hx := Adaptive.oracle S_tbl (n := 1) () z
        let exec := executionNK Hx io mode (fun _ => args)
          (stOf (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest.toInputsR16NK ())
          (trOf (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest.toInputsR16NK ())
          (supplyOf w) (plans () z) (cb () z)
        (V2.Coupling.NK.Fifteen.Client.drive Hx exec other singleStepClient z.2 []).map fun v => ((), v)
    ChoiceValidBundle9 ch ∧
    Reachable9 H dk enc40 cfg accountSeed ch.postState ∧
    V2.ZK3.yes (realOut.bind fun p => PMF.pure (isNonPublishedNK p.2)) < 42078 / 10 ^ 13 ∧
    V2.ZK3.yes (realOut.bind fun p => PMF.pure (isNonPublishedNK p.2)) < 4208 / 10 ^ 12 := by
  intro pay args honest S_tbl realOut
  have hBundle := choice_spend_relation_valid9 hReach hNoColl ch
  have ⟨_hStep, hNextReach⟩ := choice_step_next_reachable9 hReach hNoColl ch
  have hle := single_step_wallet_realOut_nonpub_bound_nk pay args honest extra lo hi other io mode w
    plans cb alloc published
  have hnum : (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 +
      privacyLimitWithSeedNK < 42078 / 10 ^ 13 := by
    unfold privacyLimitWithSeedNK privacyLimitNK seedCollisionLossNK
    norm_num
  have hlt1 : V2.ZK3.yes (realOut.bind fun p => PMF.pure (isNonPublishedNK p.2)) < 42078 / 10 ^ 13 :=
    hle.trans_lt hnum
  exact ⟨hBundle, hNextReach, hlt1, hlt1.trans (by norm_num)⟩

/-- **Concrete Non-Vacuity (`v2_pin8_sol_and_spl_realisable9`)**:
Both native SOL and legacy SPL V2-PIN-8 Pool configurations admit concrete multi-step
reachable states (`deposit → checkpoint`) with master format v5, stored byte-50 bump,
positive vault solvency, and wallet-owned split-key notes. -/
theorem v2_pin8_sol_and_spl_realisable9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (poolBytes domainBytes accountSeed : B32)
    (hPoolNZ : poolBytes ≠ fun _ => ⟨0, by decide⟩)
    (hDomainNZ : domainBytes ≠ fun _ => ⟨0, by decide⟩)
    (mint : Array U8 32#usize) (dec splBump : U8) (assetId : M) (rentMin : ℕ) :
    let cfgSOL : PoolConfig9 :=
      { poolBytes := poolBytes
        domainBytes := domainBytes
        assetMode := .nativeSOL
        assetId := assetId
        rentMin := rentMin
        verifierProfile := AspisV2Pin8.r1_pool_adapter_w24.PROFILE_BINDING
        verifierRelease := AspisV2Pin8.r1_pool_adapter_w24.RELEASE_BINDING
        hProfile := rfl
        hRelease := rfl
        hPoolNZ := hPoolNZ
        hDomainNZ := hDomainNZ }
    let cfgSPL : PoolConfig9 :=
      { cfgSOL with assetMode := .legacySPL mint dec splBump }
    (∃ S : SystemState9 cfgSOL,
      Reachable9 H dk enc40 cfgSOL accountSeed S ∧
      StateInv9 H dk enc40 cfgSOL accountSeed S ∧
      S.pool.masterVersion = 5#u16 ∧ S.pool.storedBump = 0#u8) ∧
    (∃ S : SystemState9 cfgSPL,
      Reachable9 H dk enc40 cfgSPL accountSeed S ∧
      StateInv9 H dk enc40 cfgSPL accountSeed S ∧
      S.pool.masterVersion = 5#u16 ∧ S.pool.storedBump = splBump) := by
  intro cfgSOL cfgSPL
  obtain ⟨S1, hR1, hI1, _, _, _, hV1, hB1⟩ :=
    reachable_history_realisable9 H dk enc40 cfgSOL accountSeed
  obtain ⟨S2, hR2, hI2, _, _, _, hV2, hB2⟩ :=
    reachable_history_realisable9 H dk enc40 cfgSPL accountSeed
  exact ⟨⟨S1, hR1, hI1, hV1, hB1⟩, ⟨S2, hR2, hI2, hV2, hB2⟩⟩

#print axioms reachable_honest_payment_accepts_and_settles_pin8
#print axioms reachable_step_completeness_pin8
#print axioms reachable_wallet_realOut_step_bound_pin8
#print axioms v2_pin8_sol_and_spl_realisable9

end V2.Complete9
