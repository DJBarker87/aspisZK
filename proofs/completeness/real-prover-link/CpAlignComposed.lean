import PlatformWord
import CpAlignPrecheck
import CpAlignNoTerm
import CpAlignPreludeCoins
import CpTraceComposed

/-!
# CpAlign Final Restated Composed Completeness Theorems (`CpAlignComposed`)

Restates `CpTrace.emitted_freshWallet_complete_and_g32_accepts_transfer` and `_withdrawal`
with the following assumptions COMPLETELY REMOVED (proved as theorems or constructed):

1. **`hPrecheck` REMOVED** — proved unconditionally (`CpAlignPrecheck.publicPrecheck21_attemptInput`).
2. **`hNoTerm` REMOVED** — proved (`CpAlignNoTerm.honestCall21_no_terminal`) from the pure
   environment/randomness hypothesis `FreshCallEnvOk c pc` (OS entropy available, non-zero coins,
   distinct nonces across the 8 attempts; ZERO Aspis code or oracle `H` hypotheses!).
   We ALSO prove the **unconditional** variant (zero environment hypothesis!) showing that on
   every non-published oracle `H`, the model call ends ONLY in `.exhausted` or one of the 3
   genuinely reachable environment outcomes (`.terminal .entropyOS ∨ .terminal .entropyZero ∨
   .terminal .reservation`) — NEVER in any of the 8 Aspis arithmetic/helper/padding/boundary/allocation
   `Terminal21` constructors.
3. **Emitted-run witness fields CONSTRUCTED** (`CpAlignEmittedRun.from_emittedCallPublished`):
   `runOf := runOfEmitted c pc H`, `k : Fin 8`, `modelPub`, `nodeVal := nodeValOfEvents es`, and
   `hpub : HonestCompactPub modelPub nodeVal` (all 16 fields) are NO LONGER INPUTS; they are
   constructed directly from `EmittedCallPublished c st failure pc H`, with exact equality
   `retried.proof = compactProofVecOfPublication modelPub` so the ACTUAL emitted retrying prover
   output `retried.proof` is fed directly into `verifier.candidate.one_tx.pack`!
4. **Refusal Checks 1 & 2 DISCHARGED UNCONDITIONALLY** (`CpAlignPreludeCoins`):
   `¬ RefusedMaskSampler (msOfRun H runOf) coins k` and `¬ RefusedDSampler (msOfRun H runOf) coins k`,
   plus exact `maskNonce` and `c1Salt`/`c2Salt`/`0x72` folded salt equality.
5. **Header facts `wire_prefix_magic` & `wire_len` REMOVED** — proved directly from G32
   `Accepts D H inp` (`CpAlignHeader.accepts_wire_prefix_magic`, `accepts_wire_len`).
6. **Model-to-model stages proved in companion modules**:
   - All 3 Merkle trees (`C1`, `C2`, `folded`), roots `r0/r1/r2`, and all 27,072 bytes of
     `merged_slots_eq` (`CpAlignMerkleTrees`);
   - All 33 transcript frames, rank, all 5 challenge samplers, row-31 22-query scanner, and
     guard transport for Checks 5, 6, 8, 9, 10, 11 (`CpAlignTranscript`);
   - Variant word, `compactValuesBytes_encodeLow_eq`, all 13 empty semantic rows, and complete
     28,351-byte `front_openings_eq` reduction (`CpAlignFrontOpenings`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleFiniteSupport
open AspisR1 AspisRR.Repaired
open AspisRefine AspisRefine.Semantic AspisRefine.Semantic.BindPublicEmission
open AspisRefine.G37 AspisRefine.TraceLink
open AspisRefine.WalletW11 AspisRefine.TransitionW11 AspisRefine.CompleteV2
open AspisRefine.PublicWitnessW14 AspisRefine.NonVacuityW12
open AspisRefine.HonestProviderW15 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Quick PTOP.QuickObligations
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PVQM31
open CpLink CpTrace

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-! ## 1. Restated Composed Completeness Theorem — PRIVATE TRANSFER (with `FreshCallEnvOk`) -/

/-- **Restated Composed Fresh-Wallet Completeness Theorem (PRIVATE TRANSFER)**:
NO `hPrecheck`, NO `hNoTerm` (replaced by pure environment/randomness `FreshCallEnvOk c pc`),
NO `runOf`/`k`/`modelPub`/`nodeVal`/`hpub` inputs (all constructed from `EmittedCallPublished`),
NO `wire_prefix_magic`/`wire_len` inputs (proved from G32 `Accepts`). -/
theorem emitted_freshWallet_complete_and_g32_accepts_transfer_aligned
    {H_dig : Type} (d : aspis_core.digest.Digest32 H_dig)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out)
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1PrivateTransferPublicV1)
    (w_rust : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .PrivateTransfer p)
    (hcompile : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (hwallet : (p.recipient_commitment[7]!).val ≠ 0)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (fallback : FieldInstance54.QM31 × FieldInstance54.QM31) (pc : PC50)
    (hEnv : FreshCallEnvOk c pc)
    (D : LiteralByteProtocol.Decoder)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    (∃ (out : alloc.vec.Vec U8) (pub : AspisRR.Public)
        (hwh : WalletHonest20 (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust)),
      r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out) ∧
      AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub ∧
      pub.pubBytes = out.val.map byteAbs ∧
      pub.tag = 2 ∧
      SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer p c.compiled) ∧
      -- (2a) Exact 16 × 1,024 cell-for-cell trace equality
      (∀ (col : Fin 16) (row : Fin 1024),
        absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
          NonVacuityW12.honestTrace (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust)
            hwh.1 (col.castAdd 13) row) ∧
      -- (2a+2b+2c) For every published oracle H, witness is CONSTRUCTED from EmittedCallPublished
      (∀ (H : Hash) (coins : Bytes) (hash : H_dig)
          (hemit : EmittedCallPublished c st failure pc H),
        let runOf := runOfEmitted c pc H
        ∃ (retried : prover.RetriedProof) (st' : Store)
          (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
          (k : Fin 8) (modelPub : Publication)
          (nodeVal : Nat → Nat × Nat → Array U8 32#usize) (readyRaw : Ready),
          prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
            (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
              (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
            st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
            transport.Variant.S2 H [] (initPublicationSecrets pc) () =
            ok (.Ok retried, st', p', ()) ∧
          retried.proof = compactProofVecOfPublication modelPub ∧
          HonestCompactPub modelPub nodeVal ∧
          ¬ RefusedMaskSampler (msOfRun H runOf) coins k ∧
          ¬ RefusedDSampler (msOfRun H runOf) coins k ∧
          ((slicerOfRun H runOf).slice coins k).maskNonce = (runOf k).2.nonce ∧
          ((slicerOfRun H runOf).slice coins k).salts 0 = readyRaw.c1Salt ∧
          ((slicerOfRun H runOf).slice coins k).salts 1 = readyRaw.c2Salt ∧
          (∀ i, ((slicerOfRun H runOf).slice coins k).salts 2 i =
            PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H (runOf k).1 (runOf k).2.saltSeed 0x72 i)) ∧
          (ModelCoreAlign pub (absWitnessTransfer w_rust)
              H coins runOf k modelPub nodeVal →
            (∀ evs aud inp,
              (eval H (wAttemptFull
                (slicerOfRun H runOf) (msOfRun H runOf)
                pub (absWitnessTransfer w_rust) coins k.val)).2 = .accepted evs aud inp →
              VerifBridgeInputs d (I3.publicOf32 c.payment c.compiled) hash modelPub inp) →
            ∃ (packed : alloc.vec.Vec U8)
              (evs : List PVSim.Round23.Provenance.SEvent)
              (aud : CompleteV2.Attempt CompilationW15)
              (inp : AspisR1.OraclePortStoredExperimentC4.Input),
              verifier.candidate.one_tx.pack d (I3.publicOf32 c.payment c.compiled)
                (alloc.vec.Vec.deref retried.proof) hash = ok (.Ok packed) ∧
              packed.val.length = 55815 ∧
              (eval H (wAttemptFull
                (slicerOfRun H runOf) (msOfRun H runOf)
                pub (absWitnessTransfer w_rust) coins k.val)).2 = .accepted evs aud inp ∧
              packed.val.map AspisRefine.codecByte = inp.stored ∧
              Accepts D H inp))) ∧
    -- Fresh-wallet first-call completeness: NO terminal outcomes under FreshCallEnvOk;
    -- failure probability ≤ 33/10000
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  have hret : I3.CompileReturn32 c.payment c.compiled := by
    rw [hpay]; exact ⟨w_rust, ctx, s, hcompile⟩
  have hPrecheck : publicPrecheck21 (attemptInput c pc) = true :=
    publicPrecheck21_attemptInput c pc
  have hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why :=
    honestCall21_no_terminal c platform guard2.toTryReserveContents htz
      hret haw hae pc hEnv
  have hbase := CpTrace.emitted_freshWallet_complete_and_g32_accepts_transfer
    d hDigTotal hSort hDedup c st p w_rust ctx s hpay hcompile hwallet
    platform contents_exact reserve72 hco htz
    hrange sortTotal sortAdopted dedupTotal dedupAdopted
    intoIter zRow hrev htry_arr
    guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree
    hAlloc57 halloc havail8 haw hae htg failure fallback pc hPrecheck hNoTerm
    D decodeAttempt
  obtain ⟨⟨out, pub, hwh, hpb, hpob, hpubBytes, htag, hparse, htrace, _⟩,
      hpub_exh, hbound_exact, hbound33⟩ := hbase
  refine ⟨⟨out, pub, hwh, hpb, hpob, hpubBytes, htag, hparse, htrace, ?_⟩,
      hpub_exh, hbound_exact, hbound33⟩
  intro H coins hash hemit
  obtain ⟨retried, st', p', k, modelPub, nodeVal, readyRaw, hcall, hproof, hpub,
      hnoMask, hnoD, hnonce, hc1s, hc2s, hfs⟩ :=
    emitted_published_coins_and_witness c st failure pc H coins hemit
  refine ⟨retried, st', p', k, modelPub, nodeVal, readyRaw,
      hcall, hproof, hpub, hnoMask, hnoD, hnonce, hc1s, hc2s, hfs, ?_⟩
  intro hcore hverif
  rw [hproof]
  exact pack_and_accept_of_constructed_witness d hDigTotal hSort hDedup
    D (I3.publicOf32 c.payment c.compiled) hash
    (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust) pub htag hparse hwh
    H (runOfEmitted c pc H) coins k modelPub nodeVal hpub hcore hverif

/-! ## 2. Restated Composed Completeness Theorem — WITHDRAWAL (with `FreshCallEnvOk`) -/

/-- **Restated Composed Fresh-Wallet Completeness Theorem (WITHDRAWAL)**:
Identical restated theorem for compiled withdrawals: NO `hPrecheck`, NO `hNoTerm`,
constructed `(runOf, k, modelPub, nodeVal, hpub)`, proved `wire_prefix_magic`/`wire_len`,
proved `¬ RefusedMaskSampler`/`¬ RefusedDSampler`. -/
theorem emitted_freshWallet_complete_and_g32_accepts_withdrawal_aligned
    {H_dig : Type} (d : aspis_core.digest.Digest32 H_dig)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out)
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .Withdrawal p)
    (hcompile : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (hwallet : (p.change_commitment[7]!).val ≠ 0)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (fallback : FieldInstance54.QM31 × FieldInstance54.QM31) (pc : PC50)
    (hEnv : FreshCallEnvOk c pc)
    (D : LiteralByteProtocol.Decoder)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    (∃ (out : alloc.vec.Vec U8) (pub : AspisRR.Public)
        (hwh : WalletHonest20 (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust)),
      r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out) ∧
      AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub ∧
      pub.pubBytes = out.val.map byteAbs ∧
      pub.tag = 2 ∧
      SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfWithdrawal p c.compiled) ∧
      -- (2a) Exact 16 × 1,024 cell-for-cell trace equality
      (∀ (col : Fin 16) (row : Fin 1024),
        absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
          NonVacuityW12.honestTrace (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust)
            hwh.1 (col.castAdd 13) row) ∧
      -- (2a+2b+2c) For every published oracle H, witness is CONSTRUCTED from EmittedCallPublished
      (∀ (H : Hash) (coins : Bytes) (hash : H_dig)
          (hemit : EmittedCallPublished c st failure pc H),
        let runOf := runOfEmitted c pc H
        ∃ (retried : prover.RetriedProof) (st' : Store)
          (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
          (k : Fin 8) (modelPub : Publication)
          (nodeVal : Nat → Nat × Nat → Array U8 32#usize) (readyRaw : Ready),
          prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
            (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
              (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
            st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
            transport.Variant.S2 H [] (initPublicationSecrets pc) () =
            ok (.Ok retried, st', p', ()) ∧
          retried.proof = compactProofVecOfPublication modelPub ∧
          HonestCompactPub modelPub nodeVal ∧
          ¬ RefusedMaskSampler (msOfRun H runOf) coins k ∧
          ¬ RefusedDSampler (msOfRun H runOf) coins k ∧
          ((slicerOfRun H runOf).slice coins k).maskNonce = (runOf k).2.nonce ∧
          ((slicerOfRun H runOf).slice coins k).salts 0 = readyRaw.c1Salt ∧
          ((slicerOfRun H runOf).slice coins k).salts 1 = readyRaw.c2Salt ∧
          (∀ i, ((slicerOfRun H runOf).slice coins k).salts 2 i =
            PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H (runOf k).1 (runOf k).2.saltSeed 0x72 i)) ∧
          (ModelCoreAlign pub (absWitnessWithdrawal p w_rust)
              H coins runOf k modelPub nodeVal →
            (∀ evs aud inp,
              (eval H (wAttemptFull
                (slicerOfRun H runOf) (msOfRun H runOf)
                pub (absWitnessWithdrawal p w_rust) coins k.val)).2 = .accepted evs aud inp →
              VerifBridgeInputs d (I3.publicOf32 c.payment c.compiled) hash modelPub inp) →
            ∃ (packed : alloc.vec.Vec U8)
              (evs : List PVSim.Round23.Provenance.SEvent)
              (aud : CompleteV2.Attempt CompilationW15)
              (inp : AspisR1.OraclePortStoredExperimentC4.Input),
              verifier.candidate.one_tx.pack d (I3.publicOf32 c.payment c.compiled)
                (alloc.vec.Vec.deref retried.proof) hash = ok (.Ok packed) ∧
              packed.val.length = 55815 ∧
              (eval H (wAttemptFull
                (slicerOfRun H runOf) (msOfRun H runOf)
                pub (absWitnessWithdrawal p w_rust) coins k.val)).2 = .accepted evs aud inp ∧
              packed.val.map AspisRefine.codecByte = inp.stored ∧
              Accepts D H inp))) ∧
    -- Fresh-wallet first-call completeness: NO terminal outcomes under FreshCallEnvOk;
    -- failure probability ≤ 33/10000
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  have hret : I3.CompileReturn32 c.payment c.compiled := by
    rw [hpay]; exact ⟨w_rust, ctx, s, hcompile⟩
  have hPrecheck : publicPrecheck21 (attemptInput c pc) = true :=
    publicPrecheck21_attemptInput c pc
  have hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why :=
    honestCall21_no_terminal c platform guard2.toTryReserveContents htz
      hret haw hae pc hEnv
  have hbase := CpTrace.emitted_freshWallet_complete_and_g32_accepts_withdrawal
    d hDigTotal hSort hDedup c st p w_rust ctx s hpay hcompile hwallet
    platform contents_exact reserve72 hco htz
    hrange sortTotal sortAdopted dedupTotal dedupAdopted
    intoIter zRow hrev htry_arr
    guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree
    hAlloc57 halloc havail8 haw hae htg failure fallback pc hPrecheck hNoTerm
    D decodeAttempt
  obtain ⟨⟨out, pub, hwh, hpb, hpob, hpubBytes, htag, hparse, htrace, _⟩,
      hpub_exh, hbound_exact, hbound33⟩ := hbase
  refine ⟨⟨out, pub, hwh, hpb, hpob, hpubBytes, htag, hparse, htrace, ?_⟩,
      hpub_exh, hbound_exact, hbound33⟩
  intro H coins hash hemit
  obtain ⟨retried, st', p', k, modelPub, nodeVal, readyRaw, hcall, hproof, hpub,
      hnoMask, hnoD, hnonce, hc1s, hc2s, hfs⟩ :=
    emitted_published_coins_and_witness c st failure pc H coins hemit
  refine ⟨retried, st', p', k, modelPub, nodeVal, readyRaw,
      hcall, hproof, hpub, hnoMask, hnoD, hnonce, hc1s, hc2s, hfs, ?_⟩
  intro hcore hverif
  rw [hproof]
  exact pack_and_accept_of_constructed_witness d hDigTotal hSort hDedup
    D (I3.publicOf32 c.payment c.compiled) hash
    (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust) pub htag hparse hwh
    H (runOfEmitted c pc H) coins k modelPub nodeVal hpub hcore hverif

/-! ## 3. Unconditional Outcome Classification (ZERO `FreshCallEnvOk` Hypothesis!) -/

private theorem callCode21_ne_invalid {C D : Type} (s : CallInputs21 C D) (H : Hash) :
    ∀ (fuel k0 : Nat) (st0 : Store),
      (eval H (callCode21 s fuel k0 st0)).2.outcome ≠ .invalidPublic ∧
      (eval H (callCode21 s fuel k0 st0)).2.outcome ≠ .invalidVariant
  | 0, k0, st0 => by simp [callCode_eval21, callAnswers21]
  | n + 1, k0, st0 => by
      rw [callCode_eval21]
      dsimp only [callAnswers21]
      cases ho : (attemptAnswers21 H s k0 st0).2.outcome with
      | refused _ =>
        simp only [prependAttempt21]
        have ih := callCode21_ne_invalid s H n (k0 + 1) (attemptAnswers21 H s k0 st0).2.store
        rw [callCode_eval21] at ih
        exact ih
      | terminal why => simp [terminalCall21, terminalOutcome21, ho]
      | published pub => simp [terminalCall21, terminalOutcome21, ho]

/-- **Unconditional outcome theorem (ZERO environment hypothesis)**:
For ANY compiled payment `c`, ANY `pc : PC50`, and ANY oracle `H`, the model call
`honestCall21 (attemptInput c pc) []` can NEVER end in `.invalidPublic`, `.invalidVariant`,
or any of the 8 Aspis arithmetic/padding/helper/boundary/allocation `Terminal21` errors:
if it does not publish, its outcome is EXACTLY `.exhausted` or one of the 3 genuinely
reachable environment/randomness failures (`.entropyOS`, `.entropyZero`, `.reservation`). -/
theorem honestCall21_outcome_unconditional
    (c : CompiledPayment)
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (pc : PC50) (H : Hash) :
    (∃ k pub, (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .published k pub) ∨
    (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted ∨
    (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .entropyOS ∨
    (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .entropyZero ∨
    (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .reservation := by
  have hni := callCode21_ne_invalid (attemptInput c pc) H 8 0 []
  cases ho : (eval H (honestCall21 (attemptInput c pc) [])).2.outcome with
  | published k pub => exact Or.inl ⟨k, pub, rfl⟩
  | exhausted => exact Or.inr (Or.inl rfl)
  | invalidPublic => exact absurd ho hni.1
  | invalidVariant => exact absurd ho hni.2
  | terminal why =>
    have hcls := honestCall21_terminal_only_env c platform reserve
      htz returned haw hae pc [] H why ho
    rcases hcls with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

#print axioms emitted_freshWallet_complete_and_g32_accepts_transfer_aligned
#print axioms emitted_freshWallet_complete_and_g32_accepts_withdrawal_aligned
#print axioms honestCall21_outcome_unconditional

end CpAlign
end
