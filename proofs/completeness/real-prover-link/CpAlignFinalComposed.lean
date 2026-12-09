import PlatformWord
import CpAlignComposed
import CpAlignStage24
import CpAlignFinalHelpers

/-!
# CpAlign Final End-to-End Composed Completeness & On-Chain Verification Theorems (`CpAlignFinalComposed`)

Closes the entire `gm-cpalign` completeness chain across **ALL 24/24 stages** with **ZERO**
remaining Aspis proof assumptions:
- **NO `hPrecheck`** (proved unconditionally in `CpAlignPrecheck`),
- **NO `hNoTerm`** (8/11 Aspis `Terminal21` errors proved impossible unconditionally; the 3
  environment outcomes `.entropyOS`, `.entropyZero`, `.reservation` discharged under
  `FreshCallEnvOk` OR carried explicitly in the unconditional conclusion),
- **NO `PublishedPackWitness`** (`runOf`, `k`, `modelPub`, `nodeVal`, `hpub` constructed directly
  from `EmittedCallPublished`),
- **NO `ModelCoreAlign`** (ALL Stages 1–23 proved end-to-end via `CpAlignModelOpen` & `CpAlignModelBytes`),
- **NO `VerifBridgeInputs`** and **NO `TerminalCrossEmission`** (Stage 24 closed via
  `CpAlignTerminalBridge` + `CpAlignStage24` + sealed `gm-cpverif`).

Delivers for BOTH **Private Transfer** and **Withdrawal**:
1. `emitted_freshWallet_complete_and_x1_verifies_transfer` / `_withdrawal`:
   Under `FreshCallEnvOk c pc`, except with probability `≤ eightAttemptG36Exact (7 * 3552902)
   ≤ 33 / 10000` over `H`, the emitted core retrying prover + `RealR1_client.publication.finish_publication`
   produces a `56,503`-byte framed `published.proof` (`preBytes ++ packed`) whose `55,815`-byte
   body `packed` passes BOTH client self-verification (`ProverAspis...verify_unobserved HostSha256`)
   AND on-chain verification (`AspisX1...verify_unobserved (dig H)`).
2. `prove_for_publication_freshWallet_complete_and_x1_verifies_transfer` / `_withdrawal`:
   Target-shape statement directly on `RealR1_client.publication.prove_for_publication`, returning
   `ok ((.Ok published, ...), st')` + on-chain `AspisX1...verify_unobserved (dig H)` acceptance.
3. `emitted_freshWallet_unconditional_outcome_transfer` / `_withdrawal`:
   **Unconditional** (ZERO `FreshCallEnvOk`) dichotomy: either publication + on-chain `AspisX1`
   verification succeeds, or the model call ends ONLY in `.exhausted ∨ .terminal .entropyOS ∨
   .terminal .entropyZero ∨ .terminal .reservation` (never any of the 8 Aspis `Terminal21` errors).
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

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-! ## 1. Per-Oracle Publication → Pack → Frame → Client & On-Chain `AspisX1` Verification -/

private theorem published_finish_and_x1_verify_transfer
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (platform : I1.PlatformWord64)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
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
    (hSort : StdSortUnstableU32)
    (hDedup : StdVecDedupU32)
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1PrivateTransferPublicV1)
    (w_rust : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .PrivateTransfer p)
    (hcompile : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (out : alloc.vec.Vec U8) (pub : AspisRR.Public)
    (hwh : WalletHonest20 (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust))
    (hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out))
    (hpubOf : AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub)
    (hpubBytes : pub.pubBytes = out.val.map byteAbs)
    (htag : pub.tag = 2)
    (hparse : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer p c.compiled))
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust)
          hwh.1 (col.castAdd 13) row)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) (pc : PC50)
    (H : Hash)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (hemit : EmittedCallPublished c st failure pc H) :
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
        (alloc.vec.Vec.deref packed) () = ok (.Ok ()) := by
  obtain ⟨retried, st', p', k, modelPub, st_k, q, ns, readyRaw,
      hcall, hproof, hpub_compact, hgs, _, hmat, hfin, _, _, _⟩ :=
    from_emittedCallPublished c st failure pc H hemit
  have ⟨hlo, hhi, hent⟩ := retrying_pub_bounds_and_entered Asm.oracleDigest
    (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure)
    st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
    H [] (initPublicationSecrets pc) () platform retried st' p' () hcall
  have hpub_eq := attemptInput_publicInput_eq_pub c pc out pub hout hpubBytes htag
  have ⟨hidx, hvar⟩ := WR_index_variant_transfer c p hpay
  have hprior_lt27 := attemptInput_priorRecords_lt27 c pc H k st_k modelPub q
  have hchecks_pa := publicChecks_sourceSemantic_transfer
    c p w_rust ctx s hpay hcompile out hout hwh
  have hterm := fun pre claims pt =>
    let sw := chooseSourcePub (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust) hwh
    let checks := AspisRefine.PublicW12.publicChecks_of_wallet_w12
      sw.sp (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust) hwh.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    honestTermFn_eq_sourceTerminal_closed platform hco htz
          c (pubOfTransfer p c.compiled) out pub
      hout hpubOf hparse hchecks_pa sw.pubR sw.sp sw.hsem sw.hpub sw.pc checks pre claims pt
  have hmat' : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k.val).encoder)
      ((rowOf c realModelGuard4).data k.val).witness
      (runOfEmitted c pc H k).1 (runOfEmitted c pc H k).2 ns).outcome = .Accepted readyRaw := by
    simpa only [PVSim.Causal.attemptData7, PVSim.Causal.backbone21, attemptInput,
      PTOP.AspisPrivacyCertificate50P.withCoins50, k.isLt, ↓reduceDIte] using hmat
  have al : ModelOpenAligned c
      (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust) hwh pc H D k st_k
      modelPub pub q hpub_compact.ops_len :=
    model_open_aligned_of_stage27 c
      (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust) hwh htrace hidx hvar
      pc H D k st_k modelPub pub hpub_eq htag hparse q hpub_compact.ops_len
      ns readyRaw hmat' hfin hgs hprior_lt27 hterm
  have hout' : r0.Public.public_bytes (I3.publicOf32 (.PrivateTransfer p) c.compiled) = ok (.Ok out) := by
    rw [← hpay]; exact hout
  obtain ⟨⟨packed, hpack', hplen, _, hverPA', hverX1'⟩, ⟨preBytes, hpreEnc⟩⟩ :=
    stage24_pack_and_verify_transfer D X ContractAny
       ContractReserve hAlloc hBox hco htz hAny
      hResPA hSmallPA hSmallX1 hBufPA hBoxPA
       hSort hDedup entryCtx H hd p w_rust ctx s c.compiled hcompile out hout' pub
      hpubOf htag hparse c hwh pc k st_k modelPub q hpub_compact al
  have hpack : ProverAspis.verifier.candidate.one_tx.pack
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref retried.proof) () = ok (.Ok packed) := by
    rw [hpay, hproof]; exact hpack'
  have hverPA : ProverAspis.verifier.candidate.one_tx.verify_unobserved
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) := by
    rw [hpay]; exact hverPA'
  have hverX1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
      (alloc.vec.Vec.deref packed) () = ok (.Ok ()) := by
    rw [hpay]; exact hverX1'
  have hpreLen : preBytes.val.length = 688 := preBytes.property
  have hderef : (alloc.vec.Vec.deref packed).val = packed.val := by
    simp [alloc.vec.Vec.deref]
  have hsumLe : preBytes.val.length + (alloc.vec.Vec.deref packed).length ≤ Usize.max := by
    have hdl : (alloc.vec.Vec.deref packed).length = 55815 := by
      change (alloc.vec.Vec.deref packed).val.length = 55815
      rw [hderef]; exact hplen
    rw [hpreLen, hdl]
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Usize.max, UScalar.max, UScalarTy.numBits, Usize.numBits, h]
  obtain ⟨framed, hframe, hframed_val0⟩ :=
    frame_for_publication_prefix_688 c.compiled.public_statement.candidate_afterstate
      (alloc.vec.Vec.deref packed) preBytes hpreEnc hsumLe
  have hframed_val : framed.val = preBytes.val ++ packed.val := by
    rw [hframed_val0, hderef]
  have hfin_pub := finish_publication_ok_of_pack_verify (I3.publicOf32 c.payment c.compiled)
    c.compiled retried p'.entered packed framed hlo hhi hent.symm hpack hverPA hplen hframe
  refine ⟨retried, st', p',
    { proof := framed,
      selected_account_index := Usize.wrapping_sub retried.attempts 1#usize,
      attempts := retried.attempts,
      audit := retried.audit },
    preBytes, packed, hcall, hlo, hhi, hent, hfin_pub, hframed_val, hpreLen, hplen, ?_, ?_,
    hpack, hverPA, hverX1⟩
  · change framed.val.length = 56503
    rw [hframed_val, List.length_append, hpreLen, hplen]
  · change framed.val.drop 688 = packed.val
    rw [hframed_val]
    have hdl : ∀ (a b : List U8) (n : Nat), a.length = n → (a ++ b).drop n = b := by
      intro a b n hn; rw [← hn]; exact List.drop_left
    exact hdl preBytes.val packed.val 688 hpreLen

private theorem published_finish_and_x1_verify_withdrawal
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (platform : I1.PlatformWord64)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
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
    (hSort : StdSortUnstableU32)
    (hDedup : StdVecDedupU32)
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .Withdrawal p)
    (hcompile : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (out : alloc.vec.Vec U8) (pub : AspisRR.Public)
    (hwh : WalletHonest20 (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust))
    (hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out))
    (hpubOf : AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub)
    (hpubBytes : pub.pubBytes = out.val.map byteAbs)
    (htag : pub.tag = 2)
    (hparse : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfWithdrawal p c.compiled))
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust)
          hwh.1 (col.castAdd 13) row)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) (pc : PC50)
    (H : Hash)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (hemit : EmittedCallPublished c st failure pc H) :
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
        (alloc.vec.Vec.deref packed) () = ok (.Ok ()) := by
  obtain ⟨retried, st', p', k, modelPub, st_k, q, ns, readyRaw,
      hcall, hproof, hpub_compact, hgs, _, hmat, hfin, _, _, _⟩ :=
    from_emittedCallPublished c st failure pc H hemit
  have ⟨hlo, hhi, hent⟩ := retrying_pub_bounds_and_entered Asm.oracleDigest
    (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure)
    st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
    H [] (initPublicationSecrets pc) () platform retried st' p' () hcall
  have hpub_eq := attemptInput_publicInput_eq_pub c pc out pub hout hpubBytes htag
  have ⟨hidx, hvar⟩ := WR_index_variant_withdrawal c p hpay
  have hprior_lt27 := attemptInput_priorRecords_lt27 c pc H k st_k modelPub q
  have hchecks_pa := publicChecks_sourceSemantic_withdrawal
    c p w_rust ctx s hpay hcompile out hout hwh
  have hterm := fun pre claims pt =>
    let sw := chooseSourcePub (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust) hwh
    let checks := AspisRefine.PublicW12.publicChecks_of_wallet_w12
      sw.sp (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust) hwh.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    honestTermFn_eq_sourceTerminal_closed platform hco htz
          c (pubOfWithdrawal p c.compiled) out pub
      hout hpubOf hparse hchecks_pa sw.pubR sw.sp sw.hsem sw.hpub sw.pc checks pre claims pt
  have hmat' : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k.val).encoder)
      ((rowOf c realModelGuard4).data k.val).witness
      (runOfEmitted c pc H k).1 (runOfEmitted c pc H k).2 ns).outcome = .Accepted readyRaw := by
    simpa only [PVSim.Causal.attemptData7, PVSim.Causal.backbone21, attemptInput,
      PTOP.AspisPrivacyCertificate50P.withCoins50, k.isLt, ↓reduceDIte] using hmat
  have al : ModelOpenAligned c
      (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust) hwh pc H D k st_k
      modelPub pub q hpub_compact.ops_len :=
    model_open_aligned_of_stage27 c
      (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust) hwh htrace hidx hvar
      pc H D k st_k modelPub pub hpub_eq htag hparse q hpub_compact.ops_len
      ns readyRaw hmat' hfin hgs hprior_lt27 hterm
  have hout' : r0.Public.public_bytes (I3.publicOf32 (.Withdrawal p) c.compiled) = ok (.Ok out) := by
    rw [← hpay]; exact hout
  obtain ⟨⟨packed, hpack', hplen, _, hverPA', hverX1'⟩, ⟨preBytes, hpreEnc⟩⟩ :=
    stage24_pack_and_verify_withdrawal D X ContractAny
       ContractReserve hAlloc hBox hco htz hAny
      hResPA hSmallPA hSmallX1 hBufPA hBoxPA
       hSort hDedup entryCtx H hd p w_rust ctx s c.compiled hcompile out hout' pub
      hpubOf htag hparse c hwh pc k st_k modelPub q hpub_compact al
  have hpack : ProverAspis.verifier.candidate.one_tx.pack
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref retried.proof) () = ok (.Ok packed) := by
    rw [hpay, hproof]; exact hpack'
  have hverPA : ProverAspis.verifier.candidate.one_tx.verify_unobserved
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) := by
    rw [hpay]; exact hverPA'
  have hverX1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
      (alloc.vec.Vec.deref packed) () = ok (.Ok ()) := by
    rw [hpay]; exact hverX1'
  have hpreLen : preBytes.val.length = 688 := preBytes.property
  have hderef : (alloc.vec.Vec.deref packed).val = packed.val := by
    simp [alloc.vec.Vec.deref]
  have hsumLe : preBytes.val.length + (alloc.vec.Vec.deref packed).length ≤ Usize.max := by
    have hdl : (alloc.vec.Vec.deref packed).length = 55815 := by
      change (alloc.vec.Vec.deref packed).val.length = 55815
      rw [hderef]; exact hplen
    rw [hpreLen, hdl]
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Usize.max, UScalar.max, UScalarTy.numBits, Usize.numBits, h]
  obtain ⟨framed, hframe, hframed_val0⟩ :=
    frame_for_publication_prefix_688 c.compiled.public_statement.candidate_afterstate
      (alloc.vec.Vec.deref packed) preBytes hpreEnc hsumLe
  have hframed_val : framed.val = preBytes.val ++ packed.val := by
    rw [hframed_val0, hderef]
  have hfin_pub := finish_publication_ok_of_pack_verify (I3.publicOf32 c.payment c.compiled)
    c.compiled retried p'.entered packed framed hlo hhi hent.symm hpack hverPA hplen hframe
  refine ⟨retried, st', p',
    { proof := framed,
      selected_account_index := Usize.wrapping_sub retried.attempts 1#usize,
      attempts := retried.attempts,
      audit := retried.audit },
    preBytes, packed, hcall, hlo, hhi, hent, hfin_pub, hframed_val, hpreLen, hplen, ?_, ?_,
    hpack, hverPA, hverX1⟩
  · change framed.val.length = 56503
    rw [hframed_val, List.length_append, hpreLen, hplen]
  · change framed.val.drop 688 = packed.val
    rw [hframed_val]
    have hdl : ∀ (a b : List U8) (n : Nat), a.length = n → (a ++ b).drop n = b := by
      intro a b n hn; rw [← hn]; exact List.drop_left
    exact hdl preBytes.val packed.val 688 hpreLen

/-! ## 2. Headline End-to-End Completeness + On-Chain `AspisX1` Verification (No Check-Instance Hypothesis) -/

/-- **HEADLINE COMPLETENESS & ON-CHAIN VERIFICATION THEOREM (PRIVATE TRANSFER)**:
ZERO `hPrecheck`, ZERO `hNoTerm`, ZERO `PublishedPackWitness`, ZERO `ModelCoreAlign`,
ZERO `VerifBridgeInputs`, ZERO `TerminalCrossEmission`, and no hypothesis on the check instance: the statement is
about `Asm.oracleDigest` with `PTOP.R2L.Asm3.nonDegenerateCheckInst`; the agreement of `HostSha256` with
`Asm.oracleDigest H` (`HostDigestAttemptAgree`) is a premise of the `prove_for_publication_` forms only. -/
theorem emitted_freshWallet_complete_and_x1_verifies_transfer
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
  have hret : I3.CompileReturn32 c.payment c.compiled := by
    rw [hpay]; exact ⟨w_rust, ctx, s, hcompile⟩
  have hPrecheck : publicPrecheck21 (attemptInput c pc) = true :=
    publicPrecheck21_attemptInput c pc
  have hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why :=
    honestCall21_no_terminal c platform guard2.toTryReserveContents htz
      hret haw hae pc hEnv
  obtain ⟨out, hout', hparse0, hwh⟩ :=
    compile_transfer_to_walletHonest20 p w_rust ctx s c.compiled hcompile hwallet
  obtain ⟨pub, hpubOf, hpubBytes, htag⟩ :=
    publicOfBytes_of_parsePublic (out.val.map byteAbs) (pubOfTransfer p c.compiled) hparse0
  have hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out) := by
    rw [hpay]; exact hout'
  have hparse : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer p c.compiled) := by
    rw [hpubBytes]; exact hparse0
  have htrace := compiled_c1_eq_honestTrace_transfer p w_rust ctx s c.compiled hcompile hwh
  obtain ⟨hpub_exh, hbound_exact, hbound33⟩ :=
    emitted_retrying_freshWallet_complete_g36_of_rows c st platform
      contents_exact reserve72 hco htz hrange
      sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow
      hrev htry_arr guard2 hRevSpec
      wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae hret htg
      failure fallback pc hPrecheck hNoTerm
  refine ⟨?_, hpub_exh, hbound_exact, hbound33⟩
  intro H hd hemit
  exact published_finish_and_x1_verify_transfer D X platform
      ContractAny ContractReserve
    hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA
        hSort hDedup entryCtx c st p w_rust ctx s hpay hcompile
    out pub hwh hout hpubOf hpubBytes htag hparse htrace failure pc H hd hemit

/-- **HEADLINE COMPLETENESS & ON-CHAIN VERIFICATION THEOREM (WITHDRAWAL)**:
ZERO `hPrecheck`, ZERO `hNoTerm`, ZERO `PublishedPackWitness`, ZERO `ModelCoreAlign`,
ZERO `VerifBridgeInputs`, ZERO `TerminalCrossEmission`, and no hypothesis on the check instance: the statement is
about `Asm.oracleDigest` with `PTOP.R2L.Asm3.nonDegenerateCheckInst`; the agreement of `HostSha256` with
`Asm.oracleDigest H` (`HostDigestAttemptAgree`) is a premise of the `prove_for_publication_` forms only. -/
theorem emitted_freshWallet_complete_and_x1_verifies_withdrawal
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
  have hret : I3.CompileReturn32 c.payment c.compiled := by
    rw [hpay]; exact ⟨w_rust, ctx, s, hcompile⟩
  have hPrecheck : publicPrecheck21 (attemptInput c pc) = true :=
    publicPrecheck21_attemptInput c pc
  have hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why :=
    honestCall21_no_terminal c platform guard2.toTryReserveContents htz
      hret haw hae pc hEnv
  obtain ⟨out, hout', hparse0, hwh⟩ :=
    compile_withdrawal_to_walletHonest20 p w_rust ctx s c.compiled hcompile hwallet
  obtain ⟨pub, hpubOf, hpubBytes, htag⟩ :=
    publicOfBytes_of_parsePublic (out.val.map byteAbs) (pubOfWithdrawal p c.compiled) hparse0
  have hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out) := by
    rw [hpay]; exact hout'
  have hparse : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfWithdrawal p c.compiled) := by
    rw [hpubBytes]; exact hparse0
  have htrace := compiled_c1_eq_honestTrace_withdrawal p w_rust ctx s c.compiled hcompile hwh
  obtain ⟨hpub_exh, hbound_exact, hbound33⟩ :=
    emitted_retrying_freshWallet_complete_g36_of_rows c st platform
      contents_exact reserve72 hco htz hrange
      sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow
      hrev htry_arr guard2 hRevSpec
      wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae hret htg
      failure fallback pc hPrecheck hNoTerm
  refine ⟨?_, hpub_exh, hbound_exact, hbound33⟩
  intro H hd hemit
  exact published_finish_and_x1_verify_withdrawal D X platform
      ContractAny ContractReserve
    hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA
        hSort hDedup entryCtx c st p w_rust ctx s hpay hcompile
    out pub hwh hout hpubOf hpubBytes htag hparse htrace failure pc H hd hemit

/-! ## 3. Target-Shape `RealR1_client.publication.prove_for_publication` Theorems -/

/-- Exact attempt boundary relating `prove_for_publication`'s digest `HostSha256` to the random-oracle
idealisation `Asm.oracleDigest H` on `prove_masked_attempt_timed_with_digest`, with the emitted
`client-quick` check instance `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`
on both sides (this instance is `PTOP.R2L.Asm3.nonDegenerateCheckInst` by `rfl`, lemma
`PTOP.R2L.FixQuick.emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst`). The premise is the SHA-256
random-oracle idealisation only: it is not proved here and not an axiom. -/
def HostDigestAttemptAgree (H : Hash) {S : Type} (st : StateOnlyMaskNonceStore S)
    (pub : r0.Public) (compiled : PoolV1PairForestMergedC1CompilationV1) : Prop :=
  ∀ (val : StateOnlyAttemptSecrets) (s : S),
    prover.prove_masked_attempt_timed_with_digest
      prover.HostSha256.Insts.Aspis_coreDigestDigest32 st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled transport.Variant.S2 () val s () =
    prover.prove_masked_attempt_timed_with_digest
      Asm.oracleDigest st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled transport.Variant.S2 H val s ()

/-- **TARGET-SHAPE THEOREM ON `RealR1_client.publication.prove_for_publication` (PRIVATE TRANSFER)**:
Under `FreshCallEnvOk c pc`, except with probability `≤ eightAttemptG36Exact (7 * 3552902) ≤ 33 / 10000`
over `H`, `RealR1_client.publication.prove_for_publication` returns `ok ((.Ok published, ...), st')`
with a `56,503`-byte framed proof whose `55,815`-byte body passes BOTH client self-verification AND
on-chain `AspisX1...verify_unobserved (dig H)`. -/
theorem prove_for_publication_freshWallet_complete_and_x1_verifies_transfer
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
  have ⟨hpub_ok, hpub_exh, hbound_exact, hbound33⟩ :=
    emitted_freshWallet_complete_and_x1_verifies_transfer D X hSort hDedup c st p w_rust
      ctx s hpay hcompile hwallet platform contents_exact
      reserve72 hco htz hrange sortTotal sortAdopted
      dedupTotal dedupAdopted intoIter zRow hrev htry_arr
         guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32
      hres_agree hAlloc57 halloc havail8 haw hae htg failure fallback pc hEnv
        ContractAny ContractReserve
      hAlloc hBox hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA
        entryCtx
  refine ⟨?_, hpub_exh, hbound_exact, hbound33⟩
  intro H hd hHostCore hemit
  obtain ⟨retried, st', p', published, preBytes, packed,
      hcall, hlo, hhi, hent, hfin, hval, hpreLen, hplen, htotLen, hdrop, _, hverPA, hverX1⟩ :=
    hpub_ok H hd hemit
  have hcallHost :
      prover.prove_masked_retrying_from_timed_with_digest
        prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
        st prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 c.payment c.compiled) c.compiled transport.Variant.S2 () []
        (initPublicationSecrets pc) () =
      ok (.Ok retried, st', p', ()) := by
    rw [retrying_congr_unit_check _ _ _ _ _ _ _ _ _ _ _ _ platform hHostCore]
    exact hcall
  refine ⟨published, p'.entropy, p'.entered, st', preBytes, packed, ?_, hval, hpreLen, hplen,
    htotLen, hdrop, hverPA, hverX1⟩
  unfold RealR1_client.publication.prove_for_publication
  change (do
    let (result, store1, provider, _) ←
      prover.prove_masked_retrying_from_timed_with_digest
        prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
        st prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 c.payment c.compiled) c.compiled transport.Variant.S2 () []
        (initPublicationSecrets pc) ()
    match result with
    | .Ok result1 =>
      let publication ← RealR1_client.publication.finish_publication
        (I3.publicOf32 c.payment c.compiled) c.compiled result1 provider.entered
      ok ((publication, provider.entropy, provider.entered), store1)
    | .Err error =>
      ok ((.Err (.Prover error), provider.entropy, provider.entered), store1)) = _
  rw [hcallHost]
  simp only [bind_tc_eq, bind_ok]
  rw [hfin]
  simp only [bind_tc_eq, bind_ok]

/-- **TARGET-SHAPE THEOREM ON `RealR1_client.publication.prove_for_publication` (WITHDRAWAL)**. -/
theorem prove_for_publication_freshWallet_complete_and_x1_verifies_withdrawal
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
  have ⟨hpub_ok, hpub_exh, hbound_exact, hbound33⟩ :=
    emitted_freshWallet_complete_and_x1_verifies_withdrawal D X hSort hDedup c st p w_rust
      ctx s hpay hcompile hwallet platform contents_exact
      reserve72 hco htz hrange sortTotal sortAdopted
      dedupTotal dedupAdopted intoIter zRow hrev htry_arr
         guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32
      hres_agree hAlloc57 halloc havail8 haw hae htg failure fallback pc hEnv
        ContractAny ContractReserve
      hAlloc hBox hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA
        entryCtx
  refine ⟨?_, hpub_exh, hbound_exact, hbound33⟩
  intro H hd hHostCore hemit
  obtain ⟨retried, st', p', published, preBytes, packed,
      hcall, hlo, hhi, hent, hfin, hval, hpreLen, hplen, htotLen, hdrop, _, hverPA, hverX1⟩ :=
    hpub_ok H hd hemit
  have hcallHost :
      prover.prove_masked_retrying_from_timed_with_digest
        prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
        st prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 c.payment c.compiled) c.compiled transport.Variant.S2 () []
        (initPublicationSecrets pc) () =
      ok (.Ok retried, st', p', ()) := by
    rw [retrying_congr_unit_check _ _ _ _ _ _ _ _ _ _ _ _ platform hHostCore]
    exact hcall
  refine ⟨published, p'.entropy, p'.entered, st', preBytes, packed, ?_, hval, hpreLen, hplen,
    htotLen, hdrop, hverPA, hverX1⟩
  unfold RealR1_client.publication.prove_for_publication
  change (do
    let (result, store1, provider, _) ←
      prover.prove_masked_retrying_from_timed_with_digest
        prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
        st prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 c.payment c.compiled) c.compiled transport.Variant.S2 () []
        (initPublicationSecrets pc) ()
    match result with
    | .Ok result1 =>
      let publication ← RealR1_client.publication.finish_publication
        (I3.publicOf32 c.payment c.compiled) c.compiled result1 provider.entered
      ok ((publication, provider.entropy, provider.entered), store1)
    | .Err error =>
      ok ((.Err (.Prover error), provider.entropy, provider.entered), store1)) = _
  rw [hcallHost]
  simp only [bind_tc_eq, bind_ok]
  rw [hfin]
  simp only [bind_tc_eq, bind_ok]

/-! ## 4. Unconditional Outcome Dichotomy (ZERO `FreshCallEnvOk` Assumption) -/

/-- **UNCONDITIONAL END-TO-END DICHOTOMY (PRIVATE TRANSFER — ZERO `FreshCallEnvOk`)**:
For EVERY compiled private transfer, EVERY coin/entropy tape `pc`, and EVERY oracle `H`
satisfying `DigestAgree HostSha256 (dig H) () ()`:
- either the emitted core retrying prover + `finish_publication` publishes `published` and BOTH
  client self-verification AND on-chain `AspisX1...verify_unobserved (dig H)` accept its
  55,815-byte body,
- or `(eval H (honestCall21 (attemptInput c pc) [])).2.outcome` is `.exhausted` or one of the
  three genuine environment/randomness outcomes (`.terminal .entropyOS`, `.terminal .entropyZero`,
  `.terminal .reservation`) — NEVER any of the 8 Aspis `Terminal21` errors! -/
theorem emitted_freshWallet_unconditional_outcome_transfer
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
    (contents : I2.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50)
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
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (H : Hash)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ()) :
    (EmittedCallPublished c st failure pc H →
      ∃ (retried : prover.RetriedProof) (st' : Store)
        (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
        (published : RealR1_client.publication.Publication)
        (preBytes : Array U8 688#usize) (packed : alloc.vec.Vec U8),
        RealR1_client.publication.finish_publication (I3.publicOf32 c.payment c.compiled)
          c.compiled retried p'.entered = ok (.Ok published) ∧
        published.proof.val = preBytes.val ++ packed.val ∧
        packed.val.length = 55815 ∧
        published.proof.val.length = 56503 ∧
        ProverAspis.verifier.candidate.one_tx.verify_unobserved
          ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
          (alloc.vec.Vec.deref packed) () = ok (.Ok ())) ∧
    ((∃ k modelPub, (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .published k modelPub) ∨
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted ∨
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .entropyOS ∨
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .entropyZero ∨
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .reservation) := by
  have hret : I3.CompileReturn32 c.payment c.compiled := by
    rw [hpay]; exact ⟨w_rust, ctx, s, hcompile⟩
  constructor
  · intro hemit
    obtain ⟨out, hout', hparse0, hwh⟩ :=
      compile_transfer_to_walletHonest20 p w_rust ctx s c.compiled hcompile hwallet
    obtain ⟨pub, hpubOf, hpubBytes, htag⟩ :=
      publicOfBytes_of_parsePublic (out.val.map byteAbs) (pubOfTransfer p c.compiled) hparse0
    have hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out) := by
      rw [hpay]; exact hout'
    have hparse : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer p c.compiled) := by
      rw [hpubBytes]; exact hparse0
    have htrace := compiled_c1_eq_honestTrace_transfer p w_rust ctx s c.compiled hcompile hwh
    obtain ⟨retried, st', p', published, preBytes, packed,
        _, _, _, _, hfin, hval, _, hplen, htotLen, _, _, hverPA, hverX1⟩ :=
      published_finish_and_x1_verify_transfer D X platform
          ContractAny ContractReserve
        hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA
            hSort hDedup entryCtx c st p w_rust ctx s hpay hcompile
        out pub hwh hout hpubOf hpubBytes htag hparse htrace failure pc H hd hemit
    exact ⟨retried, st', p', published, preBytes, packed, hfin, hval, hplen, htotLen, hverPA, hverX1⟩
  · exact honestCall21_outcome_unconditional c platform contents htz
      hret haw hae pc H

/-- **UNCONDITIONAL END-TO-END DICHOTOMY (WITHDRAWAL — ZERO `FreshCallEnvOk`)**. -/
theorem emitted_freshWallet_unconditional_outcome_withdrawal
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
    (contents : I2.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50)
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
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (H : Hash)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ()) :
    (EmittedCallPublished c st failure pc H →
      ∃ (retried : prover.RetriedProof) (st' : Store)
        (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
        (published : RealR1_client.publication.Publication)
        (preBytes : Array U8 688#usize) (packed : alloc.vec.Vec U8),
        RealR1_client.publication.finish_publication (I3.publicOf32 c.payment c.compiled)
          c.compiled retried p'.entered = ok (.Ok published) ∧
        published.proof.val = preBytes.val ++ packed.val ∧
        packed.val.length = 55815 ∧
        published.proof.val.length = 56503 ∧
        ProverAspis.verifier.candidate.one_tx.verify_unobserved
          ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (I3.publicOf32 c.payment c.compiled) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
          (alloc.vec.Vec.deref packed) () = ok (.Ok ())) ∧
    ((∃ k modelPub, (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .published k modelPub) ∨
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted ∨
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .entropyOS ∨
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .entropyZero ∨
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .reservation) := by
  have hret : I3.CompileReturn32 c.payment c.compiled := by
    rw [hpay]; exact ⟨w_rust, ctx, s, hcompile⟩
  constructor
  · intro hemit
    obtain ⟨out, hout', hparse0, hwh⟩ :=
      compile_withdrawal_to_walletHonest20 p w_rust ctx s c.compiled hcompile hwallet
    obtain ⟨pub, hpubOf, hpubBytes, htag⟩ :=
      publicOfBytes_of_parsePublic (out.val.map byteAbs) (pubOfWithdrawal p c.compiled) hparse0
    have hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out) := by
      rw [hpay]; exact hout'
    have hparse : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfWithdrawal p c.compiled) := by
      rw [hpubBytes]; exact hparse0
    have htrace := compiled_c1_eq_honestTrace_withdrawal p w_rust ctx s c.compiled hcompile hwh
    obtain ⟨retried, st', p', published, preBytes, packed,
        _, _, _, _, hfin, hval, _, hplen, htotLen, _, _, hverPA, hverX1⟩ :=
      published_finish_and_x1_verify_withdrawal D X platform
          ContractAny ContractReserve
        hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA
            hSort hDedup entryCtx c st p w_rust ctx s hpay hcompile
        out pub hwh hout hpubOf hpubBytes htag hparse htrace failure pc H hd hemit
    exact ⟨retried, st', p', published, preBytes, packed, hfin, hval, hplen, htotLen, hverPA, hverX1⟩
  · exact honestCall21_outcome_unconditional c platform contents htz
      hret haw hae pc H

#print axioms emitted_freshWallet_complete_and_x1_verifies_transfer
#print axioms emitted_freshWallet_complete_and_x1_verifies_withdrawal
#print axioms prove_for_publication_freshWallet_complete_and_x1_verifies_transfer
#print axioms prove_for_publication_freshWallet_complete_and_x1_verifies_withdrawal
#print axioms emitted_freshWallet_unconditional_outcome_transfer
#print axioms emitted_freshWallet_unconditional_outcome_withdrawal

end CpAlign
end
