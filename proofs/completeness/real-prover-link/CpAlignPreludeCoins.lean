import PlatformWord
import CpAlignEmittedRun
import CpAlignHeader
import CpTraceCoins

/-!
# CpAlign Part 2(a+b+c) Coupling Bridge (`CpAlignPreludeCoins`)

Combines:
- **Part 2(a)** (`CpAlignEmittedRun.from_emittedCallPublished`): constructs `(retried, k, modelPub,
  st_k, q, ns, readyRaw)` with `runOf := runOfEmitted c pc H` and `nodeVal := nodeValOfEvents es`
  directly from `EmittedCallPublished c st failure pc H`, proving
  `retried.proof = compactProofVecOfPublication modelPub` and `HonestCompactPub modelPub nodeVal`.
- **Part 2(b) Prelude / Coins** (`CpTraceCoins.slicerOfRun_of_material_accepted`): discharges
  Checks 1 & 2 of `attemptRefusedFull_iff` (`¬ RefusedMaskSampler` and `¬ RefusedDSampler`),
  exact `c1Salt` / `c2Salt` / folded `0x72` salt equality, and `maskNonce` equality UNCONDITIONALLY
  from `EmittedCallPublished`!
- **Part 2(c) Header** (`CpAlignHeader.accepts_wire_prefix_magic`, `accepts_wire_len`): discharges
  `wire_prefix_magic` and `wire_len` directly from G32's `Accepts D H inp`.
- **Reduced Witness Interfaces**:
  - `VerifBridgeInputs`: the ONLY `gm-cpverif` named inputs (`hvecs`, `hq_eq`, canonical bounds,
    and Stage-D `cert_eq` — ZERO `runOf/k/modelPub/nodeVal/hpub`, ZERO `wire_prefix_magic/wire_len`).
  - `ModelCoreAlign`: the remaining open model-to-model core alignment (`hnotRef3to11` — Checks 3..11
    only, Checks 1..2 already discharged! — plus `front_openings_eq` and `merged_slots_eq`, which
    `CpAlignMerkleTrees`, `CpAlignTranscript`, and `CpAlignFrontOpenings` reduce to the open
    C1/C2/folded/arithmetic leaf & logical-row value equalities).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Repaired
open AspisRefine AspisRefine.Semantic AspisRefine.CompleteV2
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open AspisRefine.HonestConcreteAttemptW17 AspisRefine.HonestConcreteFullG32
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Quick PTOP.QuickObligations
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open CpLink CpTrace

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Named inputs owned by parallel worker `gm-cpverif` (`final_sumcheck_vectors`, canonical bounds,
and Stage-D certificate equality). Contains ZERO emitted-run witness fields (`runOf`, `k`,
`modelPub`, `nodeVal`, `hpub` are all constructed!) and ZERO header facts (`wire_prefix_magic`,
`wire_len` are both proved!). -/
structure VerifBridgeInputs
    {H_dig : Type} (d : aspis_core.digest.Digest32 H_dig)
    (pubR : r0.Public) (hash : H_dig)
    (modelPub : Publication)
    (inp : AspisR1.OraclePortStoredExperimentC4.Input) where
  prep : verifier.Prepared
  claim : aspis_core.field.wide_exact.WideExact
  rhs2 : aspis_core.field.wide_exact.WideExact
  f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  relation : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  query : alloc.vec.Vec aspis_core.field.QM31
  hvecs : verifier.candidate.one_tx.final_sumcheck_vectors d pubR
    (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) hash =
    ok (.Ok (prep, claim, rhs2, f, relation, query))
  hq_eq : prep.queries.val.map UScalar.val = modelPub.queries
  hclaim_c : CanonWide claim
  hrhs2_c : CanonWide rhs2
  hq_len : query.val.length = 64
  hf_c : AllCanonWide f.val
  hrel_c : AllCanonWide relation.val
  hq_c : AllCanonQM31 query.val
  cert_eq : ∀ (cert : alloc.vec.Vec U8),
    cert.val.length = 384 →
    cert.val.map AspisRefine.codecByte = inp.stored.drop 55431

/-- Open model-to-model core alignment residual (PVSim model vs G32 model on `runOfEmitted c pc H`
and constructed `(k, modelPub, nodeVal)`):
- Checks 1 & 2 (`¬ RefusedMaskSampler`, `¬ RefusedDSampler`) are ALREADY PROVED unconditionally;
- `wire_prefix_magic` & `wire_len` are ALREADY PROVED unconditionally from G32 `Accepts`;
- `merged_slots_eq` (`27,072` B) is already reduced by `CpAlignMerkleTrees` to leaf + query equality;
- `front_openings_eq` (`28,351` B) is already reduced by `CpAlignFrontOpenings` to logical rows 14..31 + leaf equality;
- All 33 transcript frames, 5 challenge samplers, row-31 scanner, and guards 5,6,8,9,10,11 are already proved by `CpAlignTranscript`. -/
structure ModelCoreAlign
    (pub : AspisRR.Public) (w : SpendRelation.Wspend)
    (H : Bytes → State) (coins : Bytes)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (k : Fin 8)
    (modelPub : Publication)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize) : Prop where
  hnotRef : ¬ attemptRefusedFull
    (slicerOfRun H runOf) (msOfRun H runOf) pub w coins H k.val
  hCoreBytes : ∀ (evs : List PVSim.Round23.Provenance.SEvent)
      (aud : CompleteV2.Attempt CompilationW15)
      (inp : AspisR1.OraclePortStoredExperimentC4.Input)
      (M0 M1 M2 : List Nat),
    (eval H (wAttemptFull
      (slicerOfRun H runOf) (msOfRun H runOf) pub w coins k.val)).2 = .accepted evs aud inp →
    M0.Pairwise (· < ·) → M1.Pairwise (· < ·) → M2.Pairwise (· < ·) →
    (∀ q, q ∈ M0 ↔ ∃ u ∈ modelPub.queries, q = u) →
    (∀ q, q ∈ M1 ↔ ∃ u ∈ modelPub.queries, q = u) →
    (∀ q, q ∈ M2 ↔ ∃ u ∈ modelPub.queries, q = u / 4) →
    (((alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)).val.slice 0 28359).drop 8).map
        AspisRefine.codecByte = (inp.stored.drop 8).take 28351 ∧
      (paddedTreeSlot 0 M0 (nodeVal 0) ++ paddedTreeSlot 1 M1 (nodeVal 1) ++
        paddedTreeSlot 2 M2 (nodeVal 2)).map AspisRefine.codecByte =
        (inp.stored.drop 28359).take 27072

/-- **Unconditional prelude & coin extraction from `EmittedCallPublished`**:
Constructs `(retried, k, modelPub, nodeVal)` with `runOf := runOfEmitted c pc H`, proving:
1. `retried.proof = compactProofVecOfPublication modelPub` (actual emitted proof bytes!),
2. `HonestCompactPub modelPub nodeVal` (all 16 fields),
3. `¬ RefusedMaskSampler (msOfRun H runOf) coins k` (Check 1 discharged!),
4. `¬ RefusedDSampler (msOfRun H runOf) coins k` (Check 2 discharged!),
5. Exact `maskNonce`, `c1Salt`, `c2Salt`, and folded (`0x72`) salt equality on `slicerOfRun H runOf`,
6. All 3 post-query guards pass on `q.received`. -/
theorem emitted_published_coins_and_witness
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (H : Hash) (coins : Bytes)
    (hemit : EmittedCallPublished c st failure pc H) :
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
        PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H (runOf k).1 (runOf k).2.saltSeed 0x72 i)) := by
  dsimp only
  obtain ⟨retried, st', p', k, modelPub, st_k, q, ns, readyRaw, hcall, hproof, hpub, _hgs, _hres, hmat,
      _hfin, _htg_ok, _hg4_ok, _hnd_ok⟩ :=
    from_emittedCallPublished c st failure pc H hemit
  have hcoins := slicerOfRun_of_material_accepted H _ _ (runOfEmitted c pc H) ns coins k readyRaw hmat
  exact ⟨retried, st', p', k, modelPub, _, readyRaw,
    hcall, hproof, hpub, hcoins.1, hcoins.2.1, hcoins.2.2.1, hcoins.2.2.2.1,
    hcoins.2.2.2.2.1, hcoins.2.2.2.2.2⟩

/-- Plugs constructed `(runOf, k, modelPub, nodeVal, hpub)` + proved `wire_prefix_magic` & `wire_len`
into `CpTraceCoins.emitted_pack_matches_wAttemptFull_and_accepts`, consuming ONLY
`ModelCoreAlign` and `VerifBridgeInputs`! -/
theorem pack_and_accept_of_constructed_witness
    {H_dig : Type} (d : aspis_core.digest.Digest32 H_dig)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out)
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (D : LiteralByteProtocol.Decoder)
    (pubR : r0.Public) (hash : H_dig)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (pub : AspisRR.Public) (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k : Fin 8)
    (modelPub : Publication)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hpub : HonestCompactPub modelPub nodeVal)
    (hcore : ModelCoreAlign pub w H coins runOf k modelPub nodeVal)
    (hverif : ∀ (evs : List PVSim.Round23.Provenance.SEvent)
        (aud : CompleteV2.Attempt CompilationW15)
        (inp : AspisR1.OraclePortStoredExperimentC4.Input),
      (eval H (wAttemptFull
        (slicerOfRun H runOf) (msOfRun H runOf) pub w coins k.val)).2 = .accepted evs aud inp →
      VerifBridgeInputs d pubR hash modelPub inp) :
    ∃ (packed : alloc.vec.Vec U8)
      (evs : List PVSim.Round23.Provenance.SEvent)
      (aud : CompleteV2.Attempt CompilationW15)
      (inp : AspisR1.OraclePortStoredExperimentC4.Input),
      verifier.candidate.one_tx.pack d pubR
        (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) hash = ok (.Ok packed) ∧
      packed.val.length = 55815 ∧
      (eval H (wAttemptFull
        (slicerOfRun H runOf) (msOfRun H runOf) pub w coins k.val)).2 = .accepted evs aud inp ∧
      packed.val.map AspisRefine.codecByte = inp.stored ∧
      Accepts D H inp := by
  obtain ⟨evs, aud, inp, hacc, hAccepts⟩ :=
    wAttemptFull_accepts_on_slicerOfRun D
      x w pub htag hpubW hw H runOf coins k hcore.hnotRef
  have hv := hverif evs aud inp hacc
  exact emitted_pack_matches_wAttemptFull_and_accepts d hDigTotal hSort hDedup
    D pubR hash x w pub htag hpubW hw H runOf coins k
    hcore.hnotRef modelPub nodeVal hpub
    hv.prep hv.claim hv.rhs2 hv.f hv.relation hv.query hv.hvecs hv.hq_eq
    hv.hclaim_c hv.hrhs2_c hv.hq_len hv.hf_c hv.hrel_c hv.hq_c
    (fun evs' aud' inp' M0 M1 M2 cert hacc' hM0_pw hM1_pw hM2_pw hM0_mem hM1_mem hM2_mem hcert_len => by
      have huniq : evs' = evs ∧ aud' = aud ∧ inp' = inp := by
        rw [hacc] at hacc'; cases hacc'; exact ⟨rfl, rfl, rfl⟩
      rcases huniq with ⟨rfl, rfl, rfl⟩
      have hM0_q : ∀ q, q ∈ M0 ↔ ∃ u ∈ modelPub.queries, q = u := by
        intro q
        rw [hM0_mem, ← hv.hq_eq]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u.val, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨_, hu, rfl⟩; rcases List.mem_map.mp hu with ⟨u, hu', rfl⟩; exact ⟨u, hu', rfl⟩
      have hM1_q : ∀ q, q ∈ M1 ↔ ∃ u ∈ modelPub.queries, q = u := by
        intro q
        rw [hM1_mem, ← hv.hq_eq]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u.val, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨_, hu, rfl⟩; rcases List.mem_map.mp hu with ⟨u, hu', rfl⟩; exact ⟨u, hu', rfl⟩
      have hM2_q : ∀ q, q ∈ M2 ↔ ∃ u ∈ modelPub.queries, q = u / 4 := by
        intro q
        rw [hM2_mem, ← hv.hq_eq]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u.val, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨_, hu, rfl⟩; rcases List.mem_map.mp hu with ⟨u, hu', rfl⟩; exact ⟨u, hu', rfl⟩
      have hcb := hcore.hCoreBytes evs' aud' inp' M0 M1 M2 hacc hM0_pw hM1_pw hM2_pw hM0_q hM1_q hM2_q
      exact {
        wire_prefix_magic := accepts_wire_prefix_magic D H inp' hAccepts
        wire_len := accepts_wire_len D H inp' hAccepts
        front_openings_eq := hcb.1
        merged_slots_eq := hcb.2
        cert_eq := hv.cert_eq cert hcert_len
      })

end CpAlign
end
