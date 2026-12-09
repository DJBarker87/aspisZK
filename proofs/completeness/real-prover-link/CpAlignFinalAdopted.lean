import PlatformWord
import CpAlignFinalComposed
import CpRowsDerivations

/-!
# CpAlign final adopted forms (`CpAlignFinalAdopted`)

Restatements of the four composed completeness theorems of `CpAlignFinalComposed` with the same
conclusions and the same hypotheses, except that hypotheses derivable from the others by an
existing lemma are removed (`ContractOpt` from `X1OptionEqU64`, and the prover-side rows listed in
each theorem's docstring). `hAny` stays: it equates two unrelated `Iterator.any.default` constants
and is not derivable from `PAIteratorAnyChunksExactU8` and `ContractAny` (see
`docs/completeness/COMPLETENESS-ROWS.md`, section hAny). No existing statement is edited.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open AspisRefine AspisRefine.Semantic AspisRefine.G37 AspisRefine.TraceLink AspisRefine.PublicWitnessW14
open AspisRefine.WalletW11 AspisRefine.TransitionW11 AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.HonestExplicitAcceptW17
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.AspisPrivacyCertificate50P
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Quick PTOP.QuickObligations
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open CpLink CpLink.VerifyBridge CpTrace CpVerif CpVerif.Reverse CpVerif.TerminalBridge

/-- Adopted form of `emitted_freshWallet_complete_and_x1_verifies_transfer`: same conclusion; `ContractOpt` derived from `hOptEqX1`, hClonePA, hOptEqPA, platform derived from other hypotheses. -/
theorem emitted_freshWallet_complete_and_x1_verifies_transfer_adopted
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (hSort : StdSortUnstableU32)
    (hDedup : StdVecDedupU32)
    (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1PrivateTransferPublicV1)
    (w_rust : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .PrivateTransfer p)
    (hcompile : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (hwallet : (p.recipient_commitment[7]!).val ≠ 0)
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
    (fallback : FieldInstance54.QM31 × FieldInstance54.QM31)
    (pc : PC50)
    (hEnv : FreshCallEnvOk c pc)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (entryCtx : AspisRefine.Stage2.EntryContext) :
    (∀ (H : Hash),
      DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () () →
      EmittedCallPublished c st failure pc H →
      ∃ (retried : prover.RetriedProof) (st' : Store)
        (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
        (published : RealR1_client.publication.Publication)
        (preBytes : Array U8 688#usize) (packed : alloc.vec.Vec U8),
        prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
          (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
          st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
          transport.Variant.S2 H [] (initPublicationSecrets pc) () =
          ok (.Ok retried, st', p', ()) ∧
        1 ≤ retried.attempts.val ∧ retried.attempts.val ≤ 8 ∧ p'.entered = retried.attempts ∧
        RealR1_client.publication.finish_publication (I3.publicOf32 c.payment c.compiled)
          c.compiled retried p'.entered = ok (.Ok published) ∧
        published.proof.val = preBytes.val ++ packed.val ∧
        preBytes.val.length = 688 ∧
        packed.val.length = 55815 ∧
        published.proof.val.length = 56503 ∧
        published.proof.val.drop 688 = packed.val ∧
        ProverAspis.verifier.candidate.one_tx.pack
          ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref retried.proof) () = ok (.Ok packed) ∧
        ProverAspis.verifier.candidate.one_tx.verify_unobserved
          ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
          (alloc.vec.Vec.deref packed) () = ok (.Ok ())) ∧
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  exact emitted_freshWallet_complete_and_x1_verifies_transfer D X hSort hDedup c st p w_rust ctx s hpay hcompile hwallet (platformWord_holds) contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae htg failure fallback pc hEnv ContractAny ContractReserve hAlloc hBox hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA entryCtx

/-- Adopted form of `emitted_freshWallet_complete_and_x1_verifies_withdrawal`: same conclusion; `ContractOpt` derived from `hOptEqX1`, hClonePA, hOptEqPA, platform derived from other hypotheses. -/
theorem emitted_freshWallet_complete_and_x1_verifies_withdrawal_adopted
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (hSort : StdSortUnstableU32)
    (hDedup : StdVecDedupU32)
    (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .Withdrawal p)
    (hcompile : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (hwallet : (p.change_commitment[7]!).val ≠ 0)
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
    (fallback : FieldInstance54.QM31 × FieldInstance54.QM31)
    (pc : PC50)
    (hEnv : FreshCallEnvOk c pc)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (entryCtx : AspisRefine.Stage2.EntryContext) :
    (∀ (H : Hash),
      DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () () →
      EmittedCallPublished c st failure pc H →
      ∃ (retried : prover.RetriedProof) (st' : Store)
        (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
        (published : RealR1_client.publication.Publication)
        (preBytes : Array U8 688#usize) (packed : alloc.vec.Vec U8),
        prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
          (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
          st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
          transport.Variant.S2 H [] (initPublicationSecrets pc) () =
          ok (.Ok retried, st', p', ()) ∧
        1 ≤ retried.attempts.val ∧ retried.attempts.val ≤ 8 ∧ p'.entered = retried.attempts ∧
        RealR1_client.publication.finish_publication (I3.publicOf32 c.payment c.compiled)
          c.compiled retried p'.entered = ok (.Ok published) ∧
        published.proof.val = preBytes.val ++ packed.val ∧
        preBytes.val.length = 688 ∧
        packed.val.length = 55815 ∧
        published.proof.val.length = 56503 ∧
        published.proof.val.drop 688 = packed.val ∧
        ProverAspis.verifier.candidate.one_tx.pack
          ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref retried.proof) () = ok (.Ok packed) ∧
        ProverAspis.verifier.candidate.one_tx.verify_unobserved
          ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
          (alloc.vec.Vec.deref packed) () = ok (.Ok ())) ∧
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  exact emitted_freshWallet_complete_and_x1_verifies_withdrawal D X hSort hDedup c st p w_rust ctx s hpay hcompile hwallet (platformWord_holds) contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae htg failure fallback pc hEnv ContractAny ContractReserve hAlloc hBox hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA entryCtx

/-- Adopted form of `prove_for_publication_freshWallet_complete_and_x1_verifies_transfer`: same conclusion; `ContractOpt` derived from `hOptEqX1`, hClonePA, hOptEqPA, platform derived from other hypotheses. -/
theorem prove_for_publication_freshWallet_complete_and_x1_verifies_transfer_adopted
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (hSort : StdSortUnstableU32)
    (hDedup : StdVecDedupU32)
    (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1PrivateTransferPublicV1)
    (w_rust : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .PrivateTransfer p)
    (hcompile : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (hwallet : (p.recipient_commitment[7]!).val ≠ 0)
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
    (fallback : FieldInstance54.QM31 × FieldInstance54.QM31)
    (pc : PC50)
    (hEnv : FreshCallEnvOk c pc)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (entryCtx : AspisRefine.Stage2.EntryContext) :
    (∀ (H : Hash),
      DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () () →
      HostDigestAttemptAgree H st (I3.publicOf32 c.payment c.compiled) c.compiled →
      EmittedCallPublished c st failure pc H →
      ∃ (published : RealR1_client.publication.Publication) (e' : Asm.CallEntropyState)
        (entered : Usize) (st' : Store)
        (preBytes : Array U8 688#usize) (packed : alloc.vec.Vec U8),
        RealR1_client.publication.prove_for_publication st
          (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure)
          (I3.publicOf32 c.payment c.compiled) c.compiled []
          (Asm.initialCallEntropy pc) (Asm.sourceCallerKeys pc) =
          ok ((.Ok published, e', entered), st') ∧
        published.proof.val = preBytes.val ++ packed.val ∧
        preBytes.val.length = 688 ∧
        packed.val.length = 55815 ∧
        published.proof.val.length = 56503 ∧
        published.proof.val.drop 688 = packed.val ∧
        ProverAspis.verifier.candidate.one_tx.verify_unobserved
          ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
          (alloc.vec.Vec.deref packed) () = ok (.Ok ())) ∧
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  exact prove_for_publication_freshWallet_complete_and_x1_verifies_transfer D X hSort hDedup c st p w_rust ctx s hpay hcompile hwallet (platformWord_holds) contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae htg failure fallback pc hEnv ContractAny ContractReserve hAlloc hBox hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA entryCtx

/-- Adopted form of `prove_for_publication_freshWallet_complete_and_x1_verifies_withdrawal`: same conclusion; `ContractOpt` derived from `hOptEqX1`, hClonePA, hOptEqPA, platform derived from other hypotheses. -/
theorem prove_for_publication_freshWallet_complete_and_x1_verifies_withdrawal_adopted
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (hSort : StdSortUnstableU32)
    (hDedup : StdVecDedupU32)
    (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .Withdrawal p)
    (hcompile : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (hwallet : (p.change_commitment[7]!).val ≠ 0)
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
    (fallback : FieldInstance54.QM31 × FieldInstance54.QM31)
    (pc : PC50)
    (hEnv : FreshCallEnvOk c pc)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (entryCtx : AspisRefine.Stage2.EntryContext) :
    (∀ (H : Hash),
      DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () () →
      HostDigestAttemptAgree H st (I3.publicOf32 c.payment c.compiled) c.compiled →
      EmittedCallPublished c st failure pc H →
      ∃ (published : RealR1_client.publication.Publication) (e' : Asm.CallEntropyState)
        (entered : Usize) (st' : Store)
        (preBytes : Array U8 688#usize) (packed : alloc.vec.Vec U8),
        RealR1_client.publication.prove_for_publication st
          (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure)
          (I3.publicOf32 c.payment c.compiled) c.compiled []
          (Asm.initialCallEntropy pc) (Asm.sourceCallerKeys pc) =
          ok ((.Ok published, e', entered), st') ∧
        published.proof.val = preBytes.val ++ packed.val ∧
        preBytes.val.length = 688 ∧
        packed.val.length = 55815 ∧
        published.proof.val.length = 56503 ∧
        published.proof.val.drop 688 = packed.val ∧
        ProverAspis.verifier.candidate.one_tx.verify_unobserved
          ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
          (alloc.vec.Vec.deref packed) () = ok (.Ok ())) ∧
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  exact prove_for_publication_freshWallet_complete_and_x1_verifies_withdrawal D X hSort hDedup c st p w_rust ctx s hpay hcompile hwallet (platformWord_holds) contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae htg failure fallback pc hEnv ContractAny ContractReserve hAlloc hBox hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA entryCtx

end CpAlign
end
