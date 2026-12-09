import PlatformWord
import CpLinkG37bBridge
import CpTraceBlocks
import CpTracePack
import CpTraceCoins

/-!
# CpTrace Final Composed Theorems (`CpTraceComposed`)

Combines:
- **G36 + G37b + CpLink**: `CpLinkG37bBridge.emitted_retrying_freshWallet_complete_g36_g37b_transfer` /
  `_withdrawal` (emitted retrying prover publishes on the first call of a fresh wallet except with
  probability `≤ eightAttemptG36Exact (7 * 3552902) ≤ 33/10000`, and compiled payment satisfies
  `WalletHonest20`),
- **Piece (2a)**: `CpTraceBlocks.compiled_c1_eq_honestTrace_transfer` / `_withdrawal` (cell-for-cell
  equality of all 16×1,024 = 16,384 base trace cells between `c.compiled.semantic_c1.c1` and G32's
  `NonVacuityW12.honestTrace`),
- **Piece (2c)**: `CpTracePack.emitted_one_tx_pack_of_honest_compact` (discharges `hplen = 57607`,
  `hqbound < 2^18`, `hslots`, `hf_len = 64`, `hrel_len = 64`),
- **Piece (2b)**: `CpTraceCoins.emitted_pack_matches_wAttemptFull_and_accepts` (explicit `CoinSlicer`
  `slicerOfRun H runOf` and `MaskSamplers` `msOfRun H runOf` derived from oracle `H` and the prelude
  run, giving `packed.val.map codecByte = inp.wire` and `AspisRefine.CompleteV2.Accepts D H inp`).

Two headline theorems:
- `emitted_freshWallet_complete_and_g32_accepts_transfer`
- `emitted_freshWallet_complete_and_g32_accepts_withdrawal`

Every remaining hypothesis (including `CoreAndStageDAlign`, `hvecs`, `hwallet`, `hNoTerm`,
`hPrecheck`, and the inherited stdlib / allocation rows) is explicit in the theorem signature
and disclosed on line 1 of `CPTRACE-RESULT.md`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpTrace

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleFiniteSupport
open AspisR1
open AspisRR.Repaired
open AspisRefine
open AspisRefine.Semantic AspisRefine.Semantic.BindPublicEmission
open AspisRefine.G37
open AspisRefine.TraceLink
open AspisRefine.WalletW11 AspisRefine.TransitionW11 AspisRefine.CompleteV2
open AspisRefine.PublicWitnessW14
open AspisRefine.NonVacuityW12
open AspisRefine.HonestProviderW15
open AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Quick PTOP.QuickObligations
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PVQM31
open CpLink

attribute [local instance] Classical.propDecidable

/-- Bundle packaging the per-published-oracle Stage-8 / `one_tx::pack` / G32 cross-emission
inputs for a given oracle `H` on which the emitted retrying prover published.
Explicitly separates the proved trace/pack/coin pieces from the remaining unproved
cross-emission (`ProverAspis ↔ AspisX1`, job `gm-cpverif`) and Stage-D value alignment. -/
structure PublishedPackWitness
    {H_dig : Type} (d : aspis_core.digest.Digest32 H_dig)
    (pubR : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H_dig)
    (pub : AspisRR.Public) (w : SpendRelation.Wspend)
    (H : Bytes → State) (coins : Bytes) where
  runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets
  k : Fin 8
  hnotRef : ¬ attemptRefusedFull
    (slicerOfRun H runOf) (msOfRun H runOf) pub w coins H k.val
  modelPub : PVSim.Causal.Publication
  nodeVal : Nat → Nat × Nat → Array U8 32#usize
  hpub : HonestCompactPub modelPub nodeVal
  prep : verifier.Prepared
  claim : aspis_core.field.wide_exact.WideExact
  rhs2 : aspis_core.field.wide_exact.WideExact
  f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  relation : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  query : alloc.vec.Vec aspis_core.field.QM31
  hvecs : verifier.candidate.one_tx.final_sumcheck_vectors d pubR
    (alloc.vec.Vec.deref (PTOP.R2L.S8.compactProofVecOfPublication modelPub)) hash =
    ok (.Ok (prep, claim, rhs2, f, relation, query))
  hq_eq : prep.queries.val.map UScalar.val = modelPub.queries
  hclaim_c : CanonWide claim
  hrhs2_c : CanonWide rhs2
  hq_len : query.val.length = 64
  hf_c : AllCanonWide f.val
  hrel_c : AllCanonWide relation.val
  hq_c : AllCanonQM31 query.val
  hAlign : ∀ (evs : List PVSim.Round23.Provenance.SEvent)
      (aud : CompleteV2.Attempt CompilationW15) (inp : AspisR1.OraclePortStoredExperimentC4.Input)
      (M0 M1 M2 : List Nat) (cert : alloc.vec.Vec U8),
    (eval H (wAttemptFull
      (slicerOfRun H runOf) (msOfRun H runOf) pub w coins k.val)).2 = .accepted evs aud inp →
    M0.Pairwise (· < ·) → M1.Pairwise (· < ·) → M2.Pairwise (· < ·) →
    (∀ q, q ∈ M0 ↔ ∃ u ∈ prep.queries.val, q = u.val) →
    (∀ q, q ∈ M1 ↔ ∃ u ∈ prep.queries.val, q = u.val) →
    (∀ q, q ∈ M2 ↔ ∃ u ∈ prep.queries.val, q = u.val / 4) →
    cert.val.length = 384 →
    CoreAndStageDAlign modelPub nodeVal M0 M1 M2 cert inp

/-- **Composed Fresh-Wallet First-Call Completeness Theorem (PRIVATE TRANSFER)**:
For any compiled private transfer meeting the wallet sentinel check:
1. **Base trace (2a)**: Every cell `(c, b)` (`16 × 1,024`) of `c.compiled.semantic_c1.c1` equals
   G32's `NonVacuityW12.honestTrace (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust) hwh.1`.
2. **Fresh-wallet publication probability (G36)**: The emitted retrying prover fails to publish
   only when `honestCall21` exhausts, which has probability
   `≤ eightAttemptG36Exact (7 * 3552902) ≤ 33/10000`.
3. **Emitted `one_tx::pack` → G32 `Accepts` (2b + 2c)**: For every oracle `H` and published
   run (`PublishedPackWitness`), emitted `one_tx::pack` succeeds and returns a 55,815-byte proof
   `packed` that equals `wAttemptFull`'s publication `inp.stored` on the explicit oracle-derived
   `CoinSlicer` `slicerOfRun H runOf`, and G32's verifier model accepts `inp` (`Accepts D H inp`). -/
theorem emitted_freshWallet_complete_and_g32_accepts_transfer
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
    (hPrecheck : publicPrecheck21 (attemptInput c pc) = true)
    (hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why)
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
      -- (2b + 2c) For any published oracle run with pack witness, emitted pack = G32 wire & Accepts
      (∀ (H : Hash) (coins : Bytes) (hash : H_dig)
          (pw : PublishedPackWitness d
            (I3.publicOf32 c.payment c.compiled) hash pub (absWitnessTransfer w_rust) H coins),
        ∃ (packed : alloc.vec.Vec U8)
          (evs : List PVSim.Round23.Provenance.SEvent)
          (aud : CompleteV2.Attempt CompilationW15)
          (inp : AspisR1.OraclePortStoredExperimentC4.Input),
          verifier.candidate.one_tx.pack d (I3.publicOf32 c.payment c.compiled)
            (alloc.vec.Vec.deref (compactProofVecOfPublication pw.modelPub)) hash = ok (.Ok packed) ∧
          packed.val.length = 55815 ∧
          (eval H (wAttemptFull
            (slicerOfRun H pw.runOf) (msOfRun H pw.runOf)
            pub (absWitnessTransfer w_rust) coins pw.k.val)).2 = .accepted evs aud inp ∧
          packed.val.map AspisRefine.codecByte = inp.stored ∧
          Accepts D H inp)) ∧
    -- Fresh-wallet first-call failure probability ≤ 33/10000
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  let dummySlicer : CoinSlicer := { slice := fun _ _ =>
    { maskNonce := fun _ => 0, m := fun _ _ => 0, gCol := fun _ => 0,
      dRaw := fun _ => 0, padDraws := fun _ => 0, salts := fun _ _ _ => 0 } }
  let dummyMs : MaskSamplers := { maskExhausted := fun _ _ => false, dExhausted := fun _ _ => false }
  have hbase := emitted_retrying_freshWallet_complete_g36_g37b_transfer
    c st p w_rust ctx s hpay hcompile hwallet platform
    contents_exact reserve72 hco htz hrange
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow
    hrev htry_arr guard2 hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae htg
    failure fallback pc hPrecheck hNoTerm D
    dummySlicer dummyMs decodeAttempt
  obtain ⟨⟨out, pub, hpb, hpob, hpubBytes, htag, hparse, hwh, _⟩, hpub_exh, hbound_exact, hbound33⟩ := hbase
  refine ⟨⟨out, pub, hwh, hpb, hpob, hpubBytes, htag, hparse, ?_, ?_⟩, hpub_exh, hbound_exact, hbound33⟩
  · exact compiled_c1_eq_honestTrace_transfer p w_rust ctx s c.compiled hcompile hwh
  · intro H coins hash pw
    exact emitted_pack_matches_wAttemptFull_and_accepts d hDigTotal hSort hDedup
      D (I3.publicOf32 c.payment c.compiled) hash
      (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust) pub htag hparse hwh
      H pw.runOf coins pw.k pw.hnotRef pw.modelPub pw.nodeVal pw.hpub
      pw.prep pw.claim pw.rhs2 pw.f pw.relation pw.query pw.hvecs pw.hq_eq
      pw.hclaim_c pw.hrhs2_c pw.hq_len pw.hf_c pw.hrel_c pw.hq_c pw.hAlign

/-- **Composed Fresh-Wallet First-Call Completeness Theorem (WITHDRAWAL)**:
Identical composed theorem for any compiled withdrawal meeting the wallet sentinel check. -/
theorem emitted_freshWallet_complete_and_g32_accepts_withdrawal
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
    (hPrecheck : publicPrecheck21 (attemptInput c pc) = true)
    (hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why)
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
      -- (2b + 2c) For any published oracle run with pack witness, emitted pack = G32 wire & Accepts
      (∀ (H : Hash) (coins : Bytes) (hash : H_dig)
          (pw : PublishedPackWitness d
            (I3.publicOf32 c.payment c.compiled) hash pub (absWitnessWithdrawal p w_rust) H coins),
        ∃ (packed : alloc.vec.Vec U8)
          (evs : List PVSim.Round23.Provenance.SEvent)
          (aud : CompleteV2.Attempt CompilationW15)
          (inp : AspisR1.OraclePortStoredExperimentC4.Input),
          verifier.candidate.one_tx.pack d (I3.publicOf32 c.payment c.compiled)
            (alloc.vec.Vec.deref (compactProofVecOfPublication pw.modelPub)) hash = ok (.Ok packed) ∧
          packed.val.length = 55815 ∧
          (eval H (wAttemptFull
            (slicerOfRun H pw.runOf) (msOfRun H pw.runOf)
            pub (absWitnessWithdrawal p w_rust) coins pw.k.val)).2 = .accepted evs aud inp ∧
          packed.val.map AspisRefine.codecByte = inp.stored ∧
          Accepts D H inp)) ∧
    -- Fresh-wallet first-call failure probability ≤ 33/10000
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  let dummySlicer : CoinSlicer := { slice := fun _ _ =>
    { maskNonce := fun _ => 0, m := fun _ _ => 0, gCol := fun _ => 0,
      dRaw := fun _ => 0, padDraws := fun _ => 0, salts := fun _ _ _ => 0 } }
  let dummyMs : MaskSamplers := { maskExhausted := fun _ _ => false, dExhausted := fun _ _ => false }
  have hbase := emitted_retrying_freshWallet_complete_g36_g37b_withdrawal
    c st p w_rust ctx s hpay hcompile hwallet platform
    contents_exact reserve72 hco htz hrange
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow
    hrev htry_arr guard2 hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae htg
    failure fallback pc hPrecheck hNoTerm D
    dummySlicer dummyMs decodeAttempt
  obtain ⟨⟨out, pub, hpb, hpob, hpubBytes, htag, hparse, hwh, _⟩, hpub_exh, hbound_exact, hbound33⟩ := hbase
  refine ⟨⟨out, pub, hwh, hpb, hpob, hpubBytes, htag, hparse, ?_, ?_⟩, hpub_exh, hbound_exact, hbound33⟩
  · exact compiled_c1_eq_honestTrace_withdrawal p w_rust ctx s c.compiled hcompile hwh
  · intro H coins hash pw
    exact emitted_pack_matches_wAttemptFull_and_accepts d hDigTotal hSort hDedup
      D (I3.publicOf32 c.payment c.compiled) hash
      (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust) pub htag hparse hwh
      H pw.runOf coins pw.k pw.hnotRef pw.modelPub pw.nodeVal pw.hpub
      pw.prep pw.claim pw.rhs2 pw.f pw.relation pw.query pw.hvecs pw.hq_eq
      pw.hclaim_c pw.hrhs2_c pw.hq_len pw.hf_c pw.hrel_c pw.hq_c pw.hAlign

#print axioms emitted_freshWallet_complete_and_g32_accepts_transfer
#print axioms emitted_freshWallet_complete_and_g32_accepts_withdrawal

end CpTrace
end
