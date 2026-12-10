import CpAlignFinalAdopted
import R1AllAddressFiatShamir

/-!
# E2ECompletenessExists (e2ef16g, seventh pass)

Existence of an oracle on which the emitted fresh-wallet call publishes, from the completeness bound `<= 33/10000 < 1`;
the consequence for the verifier statement is stated only at oracles with `DigestAgree` (see docs/end-to-end/E2E-F16-RESULT.md, seventh pass).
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


theorem exists_oracle_not_of_lazyMean_lt_one {I A O : Type} [DecidableEq I] [Inhabited A] [Fintype A]
    (p : Program I A O) (Q : View I A O → Prop)
    (h : lazyMean p (fun _ => none) (fun v => ind (Q v)) < 1) :
    ∃ H : I → A, ¬ Q (eval H p) := by
  by_contra hne
  have hne' : ∀ H : I → A, Q (eval H p) := fun H => by_contra fun hq => hne ⟨H, hq⟩
  have hmono : lazyMean p FS.emptyTable (fun _ => (1 : ℚ)) ≤ lazyMean p FS.emptyTable (fun v => ind (Q v)) :=
    AspisR1.AllAddressFiatShamir.lazyMean_mono_of_eval p _ _ (fun H => by simp [ind, hne' H])
  have hc : lazyMean p FS.emptyTable (fun _ => (1 : ℚ)) = 1 := FS.lazyMean_const p _ 1
  have : (1 : ℚ) ≤ lazyMean p (fun _ => none) (fun v => ind (Q v)) := hc ▸ hmono
  linarith

/-- Seventh pass: the fresh-wallet call publishes on SOME oracle (from the bound below 1), and at every oracle with `DigestAgree`
on which it publishes the `AspisX1` verifier accepts the packed proof.  The first conjunct does not mention `DigestAgree`; the second is
the `DigestAgree`-guarded conclusion restated at the non-exhausted oracles.  NO claim is made that an oracle satisfying both exists. -/
theorem freshWallet_published_oracle_exists_transfer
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
    (∃ H : Hash, EmittedCallPublished c st failure pc H) ∧
    (∀ H : Hash,
      DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () () →
      ¬ (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted →
      ∃ packed : alloc.vec.Vec U8,
        packed.val.length = 55815 ∧
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
          (alloc.vec.Vec.deref packed) () = ok (.Ok ())) := by
  obtain ⟨h1, h2, h3, h4⟩ := emitted_freshWallet_complete_and_x1_verifies_transfer_adopted D X hSort hDedup c st p w_rust ctx s hpay hcompile hwallet contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae htg failure fallback pc hEnv ContractAny ContractReserve hAlloc hBox hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA entryCtx
  have hpub : ∀ H : Hash, ¬ (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted →
      EmittedCallPublished c st failure pc H := fun H hne => by
    by_contra hn
    exact hne (h2 H hn)
  refine ⟨?_, ?_⟩
  · obtain ⟨H, hH⟩ := exists_oracle_not_of_lazyMean_lt_one (honestCall21 (attemptInput c pc) [])
      (fun v => v.2.outcome = .exhausted) (lt_of_le_of_lt h4 (by norm_num))
    exact ⟨H, hpub H hH⟩
  · intro H hd hne
    obtain ⟨_, _, _, _, _, packed, _, _, _, _, _, _, _, hlen, _, _, _, _, hx1⟩ := h1 H hd (hpub H hne)
    exact ⟨packed, hlen, hx1⟩

/-- Seventh pass: the fresh-wallet call publishes on SOME oracle (from the bound below 1), and at every oracle with `DigestAgree`
on which it publishes the `AspisX1` verifier accepts the packed proof.  The first conjunct does not mention `DigestAgree`; the second is
the `DigestAgree`-guarded conclusion restated at the non-exhausted oracles.  NO claim is made that an oracle satisfying both exists. -/
theorem freshWallet_published_oracle_exists_withdrawal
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
    (∃ H : Hash, EmittedCallPublished c st failure pc H) ∧
    (∀ H : Hash,
      DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () () →
      ¬ (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted →
      ∃ packed : alloc.vec.Vec U8,
        packed.val.length = 55815 ∧
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 c.payment c.compiled))
          (alloc.vec.Vec.deref packed) () = ok (.Ok ())) := by
  obtain ⟨h1, h2, h3, h4⟩ := emitted_freshWallet_complete_and_x1_verifies_withdrawal_adopted D X hSort hDedup c st p w_rust ctx s hpay hcompile hwallet contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae htg failure fallback pc hEnv ContractAny ContractReserve hAlloc hBox hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA entryCtx
  have hpub : ∀ H : Hash, ¬ (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted →
      EmittedCallPublished c st failure pc H := fun H hne => by
    by_contra hn
    exact hne (h2 H hn)
  refine ⟨?_, ?_⟩
  · obtain ⟨H, hH⟩ := exists_oracle_not_of_lazyMean_lt_one (honestCall21 (attemptInput c pc) [])
      (fun v => v.2.outcome = .exhausted) (lt_of_le_of_lt h4 (by norm_num))
    exact ⟨H, hpub H hH⟩
  · intro H hd hne
    obtain ⟨_, _, _, _, _, packed, _, _, _, _, _, _, _, hlen, _, _, _, _, hx1⟩ := h1 H hd (hpub H hne)
    exact ⟨packed, hlen, hx1⟩

#print axioms exists_oracle_not_of_lazyMean_lt_one
#print axioms freshWallet_published_oracle_exists_transfer
#print axioms freshWallet_published_oracle_exists_withdrawal

end CpAlign
