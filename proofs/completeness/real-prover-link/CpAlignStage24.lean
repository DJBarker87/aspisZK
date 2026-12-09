import PlatformWord
import CpAlignStage24Pre
import CpAlignStage24Core

/-!
# CpAlign Stage 24 Complete Assembly (`CpAlignStage24`)

Closes **Stage 24/24** by combining `CpAlignStage24Pre` (discharging all 5 preconditions of
`AspisBlitzRustClean.verify_hooked_converse_off_clean` + `CpVerif.verify_unobserved_x1_to_pa`)
with `CpAlignStage24Core.stage24_pack_of_verified_wire`:

1. **`stage24_pack_and_verify_core`**: abstract over `(B, q22, pre, sem, rhoV, data, p)`.
2. **`stage24_pack_and_verify_of_aligned`**: instantiates on `ModelOpenAligned` + `HonestCompactPub`.
3. **`stage24_pack_and_verify_transfer`** & **`stage24_pack_and_verify_withdrawal`**:
   specializations for compiled private transfers and withdrawals, also supplying the 688-byte
   `encode_pool_v1_pair_verified_afterstate_v1` framing prefix.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result
open AspisV8R15.ExactTowerBase AspisWideTower AspisAcceptance AspisFuture.StageD
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 hiding childIndex
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisRefine AspisRefine.CompleteV2 AspisRefine.CompleteV2Row8 AspisRefine.NonVacuityW12 AspisRefine.G37
open AspisRefine.PublicWitnessW14 AspisRefine.HonestTranscriptW5 AspisRefine.HonestFieldsW5 AspisRefine.HonestFinalRowsW5
open AspisRefine.HonestFrontW5 AspisRefine.HonestStoredW5 AspisRefine.HonestSemanticReadW5
open AspisRefine.HonestRunW5 AspisRefine.HonestExistsW5 AspisRefine.HonestPackedOpenings
open AspisRefine.HonestSparseTree AspisRefine.HonestSparseRoot
open AspisRefine.HonestMerkleSlotW5 AspisRefine.HonestMerkleWireW5
open AspisRefine.HonestStoredOpening AspisRefine.HonestMergedWire
open AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningRows AspisRefine.HonestOpeningReadW5
open AspisRefine.HonestOpeningCausalW13 AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestOpeningCausalW15
open AspisRefine.HonestConcreteCompleteW17 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open AspisRefine.HonestAuthenticationAssembly
open AspisRefine.HonestCausalProgsW17 AspisRefine.HonestFrontCausalW13
open AspisRefine.HonestStoredRoots AspisRefine.HonestExplicitAcceptW17 AspisRefine.NodeMerkleW14
open AspisRefine.HonestCertificate AspisRefine.Messages
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.S8 PTOP.ComposeArithmetic27P PTOP.AspisPrivacyCertificate50P
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpLink.VerifyBridge CpTrace CpVerif CpVerif.Reverse

attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.transcriptR33 AspisR1.LiteralByteSampler.samp
  Compile.unissuedPublic CompileB.sourceTerminal
  NonVacuityW12.honestTrace honestReg baseRuleCausal prefixOf

/-! ## 1. Abstract Helpers -/

private theorem packedW10_result_eq_storedOpening_zeroPad
    (q22 : Fin 22 → Fin 262144) (r0 : State)
    (semF : SemanticPrefixCodec.Full) (oF : SelectedOpeningData.Payloads)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (vRule30 : LiteralTranscript.VWord) (salts : Nat → Nat → State)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) :
    PackedW10.result q22 r0 semF oF c1w c2w vRule30 salts n0 n1 n2 pairs =
      HonestStoredOpening.result r0 semF oF
        (c1Q q22 (HonestWordPacking.c1 c1w))
        (c2Q q22 (HonestWordPacking.c2 c2w))
        (vQ q22 (foldedZeroPad vRule30))
        (sQ q22 salts) n0 n1 n2 pairs := by
  have hvq : vQ q22 (foldedZeroPad vRule30) = vQ q22 (HonestWordPacking.folded vRule30) := by
    funext j; unfold vQ
    have hlt : qv q22 j < 262144 := (q22 ⟨j % 22, Nat.mod_lt j (by decide)⟩).isLt
    exact foldedZeroPad_eq_folded_of_lt _ _ (by omega)
  change HonestStoredOpening.result _ _ _ _ _ (vQ q22 (HonestWordPacking.folded _)) _ _ _ _ _ = _
  rw [hvq]

private theorem holds_transport_projections
    (ch : Choices) (x : R0P.Public HonestSpend.M31) (H : Bytes → State)
    (p pD : Parsed) (q22 : Fin 22 → Fin 262144) (data : MatchingSupport.Data EW)
    (hp : p = pD) (hwire : pD.wire = ch.S H data q22)
    (hh : Holds ch x H pD q22 (erased ch.D ch.E (ch.S H data q22) H ch.pub (ch.st data q22) 40) data) :
    queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (prefixOf p.wire H ch.pub (ch.st data q22) 40))) = some q22 ∧
    LiteralMatchingData.read ((typedRows p q22 (LiteralTranscript.erasePrefix (prefixOf p.wire H ch.pub (ch.st data q22) 40))).take 33) = some data ∧
    chalVal (chalAt p.wire H ch.pub (ch.st data q22) 32) = ch.rhoV := by
  subst hp
  rw [hwire]
  have he : erased ch.D ch.E (ch.S H data q22) H ch.pub (ch.st data q22) 40 =
      LiteralTranscript.erasePrefix (prefixOf (ch.S H data q22) H ch.pub (ch.st data q22) 40) := by
    unfold erased; rw [HonestTranscriptW5.transcript_eq]
  have h1 := hh.queries_eq; rw [he] at h1
  have h2 := read_core ch x H p q22 (erased ch.D ch.E (ch.S H data q22) H ch.pub (ch.st data q22) 40) data hh; rw [he] at h2
  exact ⟨h1, h2, hh.rho⟩

private theorem s24_transcriptR33_rounds_len (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n).rounds.length = n := by
  induction n with
  | zero => unfold AspisR33.transcriptR33; rfl
  | succ k ih => rw [AspisR33.transcriptR33.eq_def]; simp [FS.Prefix.ext, ih]

private theorem s24_transcriptR33_getElem_lt (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n i : Nat) (hi : i < n) :
    (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n).rounds[i]? =
      some ((AspisR33.pr D).msg stored pf i (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf i),
            (eval H ((AspisR33.pr D).samp i (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf i)
              ((AspisR33.pr D).msg stored pf i (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf i))).toProgram).2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [AspisR33.transcriptR33.eq_def]
    simp only [FS.Prefix.ext]
    by_cases hlt : i < n
    · rw [List.getElem?_append_left (by rw [s24_transcriptR33_rounds_len]; exact hlt)]
      exact ih hlt
    · have heq : i = n := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [s24_transcriptR33_rounds_len])]
      simp [s24_transcriptR33_rounds_len]

private theorem s24_pr_transcript_eq_prefixOf_le33
    (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (B : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message)
    (pf : LiteralByteProtocol.Proof)
    (hpf_lt33 : ∀ i < 33, pf i = B i (prefixOf [] H pub B i))
    (n : Nat) (hn : n ≤ 33) :
    AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n = prefixOf [] H pub B n := by
  induction n with
  | zero => unfold AspisR33.transcriptR33 prefixOf; rfl
  | succ k ih =>
    have hk33 : k < 33 := by omega
    have hne33 : k ≠ 33 := by omega
    rw [AspisR33.transcriptR33.eq_def, prefixOf.eq_def]
    dsimp only
    have hih : AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf k = prefixOf [] H pub B k := ih (by omega)
    rw [hih]
    have hmsg : (AspisR33.pr D).msg stored pf k (prefixOf [] H pub B k) =
        rowMsg [] B k (prefixOf [] H pub B k) := by
      simp only [AspisR33.pr, AspisR33.protocolR33, ite_eq_right hne33, rowMsg, hpf_lt33 k hk33]
    rw [hmsg]
    rfl

private theorem s24_causalBlock_sigma_eq_readChal_25_26
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (B : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message)
    (pf : LiteralByteProtocol.Proof) (p : Parsed)
    (hp : AspisOneTx.parseSummed p.wire = some p)
    (hpf_lt33 : ∀ i < 33, pf i = B i (prefixOf [] H pub B i))
    (htr : LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) p.wire H pub pf 40) =
      Messages.transcript D X pub p.wire p H 40)
    (i : Nat) (hlo : 0 < i) (hhi : i < 27) :
    SelectedChallengeMap.sigma i (causalBlock H pub p.wire p i) =
      readChal (prefixOf [] H pub B 27) i := by
  have hb := Messages.parsed_row_bounds p.wire p hp
  have hread := Messages.readRows_challenge D X pub p.wire p H (fun _ => ⟨0, by decide⟩) hb i hlo (by omega)
  have htr_i := congrArg (fun ep => ep.rounds[i]?) htr
  have hpref27 := s24_pr_transcript_eq_prefixOf_le33 D p.wire H pub B pf hpf_lt33 27 (by omega)
  have h40_i := s24_transcriptR33_getElem_lt D p.wire H pub pf 40 i (by omega)
  have h27_i : (prefixOf [] H pub B 27).rounds[i]? =
      (AspisR33.transcriptR33 (AspisR33.pr D) p.wire H pub pf 40).rounds[i]? := by
    rw [← hpref27, s24_transcriptR33_getElem_lt D p.wire H pub pf 27 i hhi, h40_i]
  have h_erase : (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) p.wire H pub pf 40)).rounds[i]? =
      ((AspisR33.transcriptR33 (AspisR33.pr D) p.wire H pub pf 40).rounds[i]?).map
        (fun r => (LiteralTranscript.erase r.1, r.2)) := by
    simp [LiteralTranscript.erasePrefix, List.getElem?_map]
  rw [h_erase, ← h27_i] at htr_i
  have hlen27 : (prefixOf [] H pub B 27).rounds.length = 27 := prefix_length [] H pub B 27
  have hget27 : (prefixOf [] H pub B 27).rounds[i]? =
      some ((prefixOf [] H pub B 27).rounds[i]'(by rw [hlen27]; exact hhi)) :=
    List.getElem?_eq_getElem (by rw [hlen27]; exact hhi)
  rw [hget27, Option.map_some] at htr_i
  unfold Messages.readRows OraclePortStoredDecisionDraftC4.typedRows LiteralChallengeRead.ordinaryAt at hread
  rw [List.getElem?_take, ite_eq_left (by omega : i < 33), List.getElem?_mapIdx, ← htr_i] at hread
  simp only [Option.map_some, Option.bind_some] at hread
  unfold readChal
  rw [hget27]
  dsimp only
  unfold chalVal
  cases hch : ((prefixOf [] H pub B 27).rounds[i]'(by rw [hlen27]; exact hhi)).2.1 with
  | ordinary v =>
    rw [hch] at hread
    exact (Option.some.inj hread).symm
  | queries _ =>
    rw [hch] at hread; cases hread

private theorem s24_proofOf_finalStep_lt33 (S : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (F : Nat → EW) (U : KQ → Nat → EW)
    (B : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message)
    (i : Nat) (hi : i < 33) :
    proofOf S H pub (finalStep F U B) i = B i (prefixOf [] H pub B i) := by
  unfold proofOf finalStep
  rw [ite_eq_right (by omega : ¬ (34 ≤ i ∧ i < 40))]
  exact congrArg (B i) (prefix_base S [] H pub (finalStep F U B) B
    (fun k hk P => by unfold finalStep; exact ite_eq_right (by omega : ¬ (34 ≤ k ∧ k < 40))) i (by omega))

/-! ## 2. Abstract Core Stage 24 Glue Theorem -/

theorem stage24_pack_and_verify_core
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (pubPA : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pub : AspisRR.Public)
    (hpre : AspisRefine.Join.PublicPre (VerifyBridge.trPublic pubPA))
    (hcons : ∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        (VerifyBridge.trPublic pubPA) = ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp)
    (habsPub : AspisRefine.Semantic.absPublic (VerifyBridge.trPublic pubPA) = ok (some pub))
    (modelPub : PVSim.Causal.Publication)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hpub_compact : HonestCompactPub modelPub nodeVal)
    (B : Step) (q22 : Fin 22 → Fin 262144)
    (pre : Bytes) (sem : List Bytes)
    (rhoV : EW) (data : MatchingSupport.Data EW) (p : Parsed)
    (hpre_len : pre.length = 55431)
    (hparse_pre : HonestParse pre sem)
    (hp_parsed : p = ⟨storedOf pre H pub (natVec data.f)
      (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B, sem⟩)
    (hqueries_model : modelPub.queries = List.ofFn (fun i : Fin 22 => (q22 i).val))
    (hqueries_tr : queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (prefixOf p.wire H pub (finalStep (natVec data.f)
        (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B) 40))) = some q22)
    (hread_data : LiteralMatchingData.read ((typedRows p q22 (LiteralTranscript.erasePrefix
      (prefixOf p.wire H pub (finalStep (natVec data.f)
        (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B) 40))).take 33) = some data)
    (hrho_tr : chalVal (chalAt p.wire H pub (finalStep (natVec data.f)
      (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B) 32) = rhoV)
    (hacc : Accepts D H ⟨pub, proofOf (storedOf pre H pub (natVec data.f)
      (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B) H pub
      (finalStep (natVec data.f) (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B), p.wire⟩)
    (hncoll : ¬ AspisRefine.Collision.LeafDupColl H p q22)
    (hnotEq : ¬ RefusedEqualCirclePoints (prefixOf [] H pub B 27))
    (hfront_bytes : (((alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)).val.slice 0 28359).drop 8).map
      AspisRefine.codecByte = (p.wire.drop 8).take 28351)
    (hslots_fn : ∀ (qVec : Array U32 22#usize) (_hq : qVec.val.map UScalar.val = modelPub.queries)
        (M0 M1 M2 : List Nat),
      M0.Pairwise (· < ·) → M1.Pairwise (· < ·) → M2.Pairwise (· < ·) →
      (∀ y, y ∈ M0 ↔ ∃ u ∈ qVec.val, y = u.val) →
      (∀ y, y ∈ M1 ↔ ∃ u ∈ qVec.val, y = u.val) →
      (∀ y, y ∈ M2 ↔ ∃ u ∈ qVec.val, y = u.val / 4) →
      (paddedTreeSlot 0 M0 (nodeVal 0) ++ paddedTreeSlot 1 M1 (nodeVal 1) ++
       paddedTreeSlot 2 M2 (nodeVal 2)).map AspisRefine.codecByte = (p.wire.drop 28359).take 27072) :
    ∃ packed : alloc.vec.Vec U8,
      ProverAspis.verifier.candidate.one_tx.pack
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA
        (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) () = ok (.Ok packed) ∧
      packed.val.length = 55815 ∧
      packed.val.map AspisRefine.codecByte = p.wire ∧
      ProverAspis.verifier.candidate.one_tx.verify_unobserved
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA
        (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        (AspisRefine.dig H) (VerifyBridge.trPublic pubPA) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) := by
  let E : LiteralByteProtocol.Extractor := fun _ _ => none
  let F := natVec data.f
  let U := uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)
  let pairs := pairsOf pre H pub F U B
  let pf := proofOf (storedOf pre H pub F U B) H pub (finalStep F U B)
  have hp_wire : p.wire = storedOf pre H pub F U B := congrArg Parsed.wire hp_parsed
  have hp_parse_self : AspisOneTx.parseSummed p.wire = some p := by
    rw [hp_parsed]; exact hparse_pre pairs
  obtain ⟨p', hparse', _hwire', hmodel, htr_eq'⟩ :=
    modelAccepts_baseMsgs_of_accepts D X H pub pf p.wire hacc
  obtain rfl : p = p' := Option.some.inj (hp_parse_self.symm.trans hparse')
  have hlen : p.wire.length = 55815 := accepts_wire_len D H ⟨pub, pf, p.wire⟩ hacc
  let wire := wireSliceOfBytes p.wire hlen
  let inp : AspisR1.OraclePortStoredExperimentC4.Input := ⟨pub, Messages.baseMsgs p.wire p, p.wire⟩
  have hbytes : AspisRefine.codecModelBytes wire = p.wire := codecModelBytes_wireSliceOfBytes p.wire hlen
  have himg : AspisRefine.Stage2.InputImage (VerifyBridge.trPublic pubPA) wire inp :=
    ⟨pub, p, habsPub, by rw [hbytes]; exact hparse', hbytes.symm, rfl, fun _ _ => by rw [hbytes]⟩
  have htr_erased : LiteralTranscript.erasePrefix (prefixOf p.wire H pub (finalStep F U B) 40) =
      Messages.transcript D X pub p.wire p H 40 := by
    have h1 := HonestTranscriptW5.transcript_eq D (AspisRows40.Protocol.protocol D).extract p.wire H pub (finalStep F U B) 40
    have h2 : AspisR33.transcriptR33 (AspisR33.pr D) p.wire H pub pf 40 =
        prefixOf p.wire H pub (finalStep F U B) 40 := by
      dsimp only [pf]; rw [← hp_wire]; exact h1
    rw [← h2]; exact htr_eq'
  have hnbad : ¬ AspisRefine.Stage2.Bad D X entryCtx H inp := by
    rintro ⟨p2, q2, hparse2, hq2, hcoll2⟩
    have ep2 : p2 = p := Option.some.inj (hparse2.symm.trans hparse')
    subst ep2
    have hq_same : q2 = q22 := by
      have hq_hh := hqueries_tr; rw [htr_erased] at hq_hh
      exact Option.some.inj (hq2.symm.trans hq_hh)
    subst hq_same
    exact hncoll hcoll2
  have hncoinc : ∀ source, AspisRefine.Parser.packedBufferedParsePath wire source →
      ¬ AspisBlitzRustConvW15.CirclePointsCoincideAt H (VerifyBridge.trPublic pubPA) source.2 := by
    intro source hbuf
    have hpf_lt33 : ∀ i < 33, pf i = B i (prefixOf [] H pub B i) :=
      s24_proofOf_finalStep_lt33 (storedOf pre H pub F U B) H pub F U B
    exact not_circlePointsCoincideAt_of_notEqCirc H (VerifyBridge.trPublic pubPA) pub habsPub
      B p hlen hparse'
      (s24_causalBlock_sigma_eq_readChal_25_26 D X H pub B pf p hparse' hpf_lt33 htr_eq' 25 (by decide) (by decide))
      (s24_causalBlock_sigma_eq_readChal_25_26 D X H pub B pf p hparse' hpf_lt33 htr_eq' 26 (by decide) (by decide))
      hnotEq source hbuf
  have hx1_ver : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      (AspisRefine.dig H) (VerifyBridge.trPublic pubPA) wire () = ok (.Ok ()) :=
    AspisBlitzRustClean.verify_hooked_converse_off_clean D X
      ContractAny ContractReserve
      hAlloc hBox entryCtx H (VerifyBridge.trPublic pubPA) wire inp hpre hcons himg hnbad hncoinc hmodel
  have hpa_ver : ProverAspis.verifier.candidate.one_tx.verify_unobserved
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA wire () = ok (.Ok ()) :=
    CpVerif.verify_unobserved_x1_to_pa
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) pubPA wire () () hd
      hco htz hAny hResPA ContractReserve hSmallPA hSmallX1 hBufPA hBoxPA hx1_ver
  exact stage24_pack_of_verified_wire D X ContractReserve
    hco htz hResPA hSmallPA hSmallX1 hBufPA hBoxPA
    hSort hDedup entryCtx H hd pubPA pub habsPub modelPub nodeVal hpub_compact
    B q22 pre sem rhoV data p wire hpre_len hparse_pre hp_wire hparse' hbytes htr_erased
    hqueries_model hqueries_tr hread_data hrho_tr
    (accepts_wire_prefix_magic D H ⟨pub, pf, p.wire⟩ hacc)
    himg hnbad hmodel hx1_ver hpa_ver hfront_bytes hslots_fn

/-! ## 3. Generic `ModelOpenAligned` Instantiation -/

section Aligned

theorem stage24_pack_and_verify_of_aligned
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50)
    (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_compact : HonestCompactPub modelPub
      (nodeValOfEvents ((body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
        (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2.priorResult.priorCall.privateRun.events ++
        q.op.tree)))
    (al : ModelOpenAligned c x w hwh pc H D k8 st_k
      modelPub pub q hpub_compact.ops_len)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (pubPA : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hpre : AspisRefine.Join.PublicPre (VerifyBridge.trPublic pubPA))
    (hcons : ∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        (VerifyBridge.trPublic pubPA) = ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp)
    (habsPub : AspisRefine.Semantic.absPublic (VerifyBridge.trPublic pubPA) = ok (some pub)) :
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) al.notRef31)
    let c1D := HonestWordPacking.c1 (g32C1w c x w hwh pc H k8)
    let c2D := HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))
    let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
    let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let pre := preC (g32SemRule c x w hwh pc H k8)
      (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
      (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8) H pub
      (c1Q q22 c1D) (c2Q q22 c2D) (vQ q22 vD) (sQ q22 (g32Rand c pc H k8).salts) n0 n1 n2
    let sem := semC (g32SemRule c x w hwh pc H k8)
      (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
      (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8) H pub
    let o := oC (g32SemRule c x w hwh pc H k8)
      (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
      (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8) H pub
    let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
    let data := dataOf (S0 pre) H pub B o (g32SemRule c x w hwh pc H k8) ⟨S0 pre, sem⟩ q22
    let F := natVec data.f
    let U := uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)
    let pairs := pairsOf pre H pub F U B
    let p := PackedW10.result q22 (g32R0 c x w hwh pc H k8)
      (semOf Pf (g32SemRule c x w hwh pc H k8))
      (oOf Pf (g32OpenRule c x w hwh pc H k8))
      (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8 (Pf 2))
      (g32VRule c x w hwh pc H k8 (Pf 30)) (g32Rand c pc H k8).salts n0 n1 n2 pairs
    ∃ packed : alloc.vec.Vec U8,
      ProverAspis.verifier.candidate.one_tx.pack
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA
        (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) () = ok (.Ok packed) ∧
      packed.val.length = 55815 ∧
      packed.val.map AspisRefine.codecByte = p.wire ∧
      ProverAspis.verifier.candidate.one_tx.verify_unobserved
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA
        (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        (AspisRefine.dig H) (VerifyBridge.trPublic pubPA) (alloc.vec.Vec.deref packed) () = ok (.Ok ()) := by
  intro B Pf E q22 c1D c2D vD n0 n1 n2 pre sem o rhoV data F U pairs p
  let es := (body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
    (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2.priorResult.priorCall.privateRun.events ++
    q.op.tree
  have hq_spec : queries (AspisOneTx.take33 (erased D E [] H pub B 40)) = some q22 :=
    Classical.choose_spec (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) al.notRef31)
  have hq' : queries (AspisOneTx.take33 (erased D E (S0 pre) H pub B 40)) = some q22 := by
    rw [take33_base (S0 pre) [] H pub B B (fun _ _ _ => rfl) D E]; exact hq_spec
  have hb := base_front_causal
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8)
    (g32C2Rule c x w hwh pc H k8) (g32OpenRule c x w hwh pc H k8)
    (g32VRule c x w hwh pc H k8) H pub
    (c1Q q22 c1D) (c2Q q22 c2D) (vQ q22 vD) (sQ q22 (g32Rand c pc H k8).salts)
    n0 n1 n2 x htag hpubW al.notRef31
  let ch := mkChoices D E pre sem pub B
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8)
    (g32C2Rule c x w hwh pc H k8 (Pf 2)) o
    (g32VRule c x w hwh pc H k8) rhoMsg rhoV
  have hh := holds_mk D E pre sem pub B
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8)
    (g32C2Rule c x w hwh pc H k8 (Pf 2)) o
    (g32VRule c x w hwh pc H k8) rhoMsg H x hb q22 rhoV data hq' rfl rfl
  have hp_eq_pD : p = HonestStoredOpening.result (g32R0 c x w hwh pc H k8)
      (semOf Pf (g32SemRule c x w hwh pc H k8))
      (oOf Pf (g32OpenRule c x w hwh pc H k8))
      (c1Q q22 c1D) (c2Q q22 c2D) (vQ q22 vD) (sQ q22 (g32Rand c pc H k8).salts) n0 n1 n2 pairs :=
    packedW10_result_eq_storedOpening_zeroPad q22 (g32R0 c x w hwh pc H k8)
      (semOf Pf (g32SemRule c x w hwh pc H k8))
      (oOf Pf (g32OpenRule c x w hwh pc H k8))
      (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8 (Pf 2))
      (g32VRule c x w hwh pc H k8 (Pf 30)) (g32Rand c pc H k8).salts n0 n1 n2 pairs
  have hp_parsed : p = ⟨storedOf pre H pub F U B, sem⟩ := hp_eq_pD.trans hh.parsed
  obtain ⟨hq_tr, hread_tr, hrho_tr⟩ := holds_transport_projections ch x H p _ q22 data
    hp_eq_pD (congrArg Parsed.wire hh.parsed) hh
  have hp_roots := p_eq_honestStoredRoots_zeroPad c x w hwh pc H k8 pub q22 pairs
  dsimp only at hp_roots
  have hncoll : ¬ AspisRefine.Collision.LeafDupColl H p q22 := by
    have h0 := not_leafDupColl_honestStoredRoots H (g32R0 c x w hwh pc H k8)
      (root1OfN AspisRR.RoundKS23.node H c2D (g32Rand c pc H k8).salts)
      (root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts)
      (semOf Pf (g32SemRaw c x w hwh pc H k8))
      (oOf Pf (g32OpenRaw c x w hwh pc H k8))
      c1D c2D vD (g32Rand c pc H k8).salts q22 n0 n1 n2 pairs
    rwa [← hp_roots] at h0
  exact stage24_pack_and_verify_core D X ContractAny
    ContractReserve hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1
    hBufPA hBoxPA hSort hDedup entryCtx H hd
    pubPA pub hpre hcons habsPub modelPub (nodeValOfEvents es) hpub_compact B q22 pre sem rhoV data p
    hh.pre_len hh.parse hp_parsed al.queries_eq hq_tr hread_tr hrho_tr
    al.accepts hncoll al.notEqCirc
    (front_openings_eq_of_modelOpenAligned c x w hwh pc H D k8 st_k
      modelPub pub q (nodeValOfEvents es) hpub_compact al)
    (fun qVec hq M0 M1 M2 hM0_pw hM1_pw hM2_pw hM0_mem hM1_mem hM2_mem =>
      merged_slots_eq_of_modelOpenAligned c x w hwh pc H D k8 st_k
        modelPub pub q hpub_compact.ops_len al qVec hq M0 M1 M2 hM0_pw hM1_pw hM2_pw hM0_mem hM1_mem hM2_mem)

/-! ## 4. Transfer & Withdrawal Specializations -/

/-- **Stage 24/24 (Private Transfer)**: packs the emitted 57,607-byte compact proof into a
55,815-byte wire equal byte-for-byte to `p.wire`, accepted by BOTH the client self-verifier
and the on-chain verifier, AND produces the 688-byte `candidate_afterstate` framing prefix. -/
theorem stage24_pack_and_verify_transfer
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (pPay : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (wPay : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestPrivateTransferWitnessV1)
    (ctxPay : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PaymentRelationContextV1)
    (sPay : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (hcompile : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
      pPay wPay ctxPay sPay = ok (.Ok compiled))
    (out : alloc.vec.Vec U8)
    (hout : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (I3.publicOf32 (.PrivateTransfer pPay) compiled) = ok (.Ok out))
    (pub : AspisRR.Public)
    (hpubOf : AspisRefine.Semantic.publicOfBytes (out.val.map AspisRefine.Semantic.byteAbs) = some pub)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer pPay compiled))
    (c : CompiledPayment)
    (hwh : WalletHonest20 (pubOfTransfer pPay compiled) (absWitnessTransfer wPay))
    (pc : PC50) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_compact : HonestCompactPub modelPub
      (nodeValOfEvents ((body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
        (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2.priorResult.priorCall.privateRun.events ++
        q.op.tree)))
    (al : ModelOpenAligned c
      (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H D k8 st_k
      modelPub pub q hpub_compact.ops_len) :
    let B := g32B c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8
    let Pf := g32Pf c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8 pub
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) al.notRef31)
    let c1D := HonestWordPacking.c1 (g32C1w c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
    let c2D := HonestWordPacking.c2 (g32C2Rule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8 (Pf 2))
    let vD := foldedZeroPad (g32VRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8 (Pf 30))
    let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let pre := preC (g32SemRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32R0 c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32C1w c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32C2Rule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32OpenRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32VRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8) H pub
      (c1Q q22 c1D) (c2Q q22 c2D) (vQ q22 vD) (sQ q22 (g32Rand c pc H k8).salts) n0 n1 n2
    let sem := semC (g32SemRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32R0 c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32C1w c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32C2Rule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32OpenRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32VRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8) H pub
    let o := oC (g32SemRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32R0 c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32C1w c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32C2Rule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32OpenRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32VRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8) H pub
    let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
    let data := dataOf (S0 pre) H pub B o (g32SemRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8) ⟨S0 pre, sem⟩ q22
    let F := natVec data.f
    let U := uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)
    let pairs := pairsOf pre H pub F U B
    let p := PackedW10.result q22 (g32R0 c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (semOf Pf (g32SemRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8))
      (oOf Pf (g32OpenRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8))
      (g32C1w c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8)
      (g32C2Rule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8 (Pf 2))
      (g32VRule c (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H k8 (Pf 30))
      (g32Rand c pc H k8).salts n0 n1 n2 pairs
    (∃ packed : alloc.vec.Vec U8,
      ProverAspis.verifier.candidate.one_tx.pack
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (I3.publicOf32 (.PrivateTransfer pPay) compiled)
        (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) () = ok (.Ok packed) ∧
      packed.val.length = 55815 ∧
      packed.val.map AspisRefine.codecByte = p.wire ∧
      ProverAspis.verifier.candidate.one_tx.verify_unobserved
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (I3.publicOf32 (.PrivateTransfer pPay) compiled)
        (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 (.PrivateTransfer pPay) compiled))
        (alloc.vec.Vec.deref packed) () = ok (.Ok ())) ∧
    ∃ preBytes : Array U8 688#usize,
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
        compiled.public_statement.candidate_afterstate = ok (.Ok preBytes) := by
  have ⟨hpre, hcons, hpa_after⟩ := compile_transfer_publicPre_and_consistent
    pPay wPay ctxPay sPay compiled hcompile out hout hwh
  have habs := absPublic_trPublic_of_public_bytes (I3.publicOf32 (.PrivateTransfer pPay) compiled) out pub hout hpubOf
  exact ⟨stage24_pack_and_verify_of_aligned D X ContractAny
    ContractReserve hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1
    hBufPA hBoxPA hSort hDedup entryCtx H hd c
    (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc k8 st_k modelPub pub q hpub_compact al
    htag hpubW (I3.publicOf32 (.PrivateTransfer pPay) compiled) hpre hcons habs, hpa_after⟩

/-- **Stage 24/24 (Withdrawal)**: packs the emitted 57,607-byte compact proof into a 55,815-byte
wire equal byte-for-byte to `p.wire`, accepted by BOTH the client self-verifier and the on-chain
verifier, AND produces the 688-byte `candidate_afterstate` framing prefix. -/
theorem stage24_pack_and_verify_withdrawal
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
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
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (pPay : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (wPay : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestWithdrawalWitnessV1)
    (ctxPay : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PaymentRelationContextV1)
    (sPay : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (hcompile : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1
      pPay wPay ctxPay sPay = ok (.Ok compiled))
    (out : alloc.vec.Vec U8)
    (hout : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (I3.publicOf32 (.Withdrawal pPay) compiled) = ok (.Ok out))
    (pub : AspisRR.Public)
    (hpubOf : AspisRefine.Semantic.publicOfBytes (out.val.map AspisRefine.Semantic.byteAbs) = some pub)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfWithdrawal pPay compiled))
    (c : CompiledPayment)
    (hwh : WalletHonest20 (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay))
    (pc : PC50) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_compact : HonestCompactPub modelPub
      (nodeValOfEvents ((body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
        (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2.priorResult.priorCall.privateRun.events ++
        q.op.tree)))
    (al : ModelOpenAligned c
      (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H D k8 st_k
      modelPub pub q hpub_compact.ops_len) :
    let B := g32B c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8
    let Pf := g32Pf c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8 pub
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) al.notRef31)
    let c1D := HonestWordPacking.c1 (g32C1w c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
    let c2D := HonestWordPacking.c2 (g32C2Rule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8 (Pf 2))
    let vD := foldedZeroPad (g32VRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8 (Pf 30))
    let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let pre := preC (g32SemRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32R0 c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32C1w c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32C2Rule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32OpenRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32VRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8) H pub
      (c1Q q22 c1D) (c2Q q22 c2D) (vQ q22 vD) (sQ q22 (g32Rand c pc H k8).salts) n0 n1 n2
    let sem := semC (g32SemRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32R0 c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32C1w c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32C2Rule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32OpenRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32VRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8) H pub
    let o := oC (g32SemRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32R0 c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32C1w c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32C2Rule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32OpenRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32VRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8) H pub
    let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
    let data := dataOf (S0 pre) H pub B o (g32SemRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8) ⟨S0 pre, sem⟩ q22
    let F := natVec data.f
    let U := uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)
    let pairs := pairsOf pre H pub F U B
    let p := PackedW10.result q22 (g32R0 c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (semOf Pf (g32SemRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8))
      (oOf Pf (g32OpenRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8))
      (g32C1w c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8)
      (g32C2Rule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8 (Pf 2))
      (g32VRule c (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H k8 (Pf 30))
      (g32Rand c pc H k8).salts n0 n1 n2 pairs
    (∃ packed : alloc.vec.Vec U8,
      ProverAspis.verifier.candidate.one_tx.pack
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (I3.publicOf32 (.Withdrawal pPay) compiled)
        (alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)) () = ok (.Ok packed) ∧
      packed.val.length = 55815 ∧
      packed.val.map AspisRefine.codecByte = p.wire ∧
      ProverAspis.verifier.candidate.one_tx.verify_unobserved
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (I3.publicOf32 (.Withdrawal pPay) compiled)
        (alloc.vec.Vec.deref packed) () = ok (.Ok ()) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        (AspisRefine.dig H) (VerifyBridge.trPublic (I3.publicOf32 (.Withdrawal pPay) compiled))
        (alloc.vec.Vec.deref packed) () = ok (.Ok ())) ∧
    ∃ preBytes : Array U8 688#usize,
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
        compiled.public_statement.candidate_afterstate = ok (.Ok preBytes) := by
  have ⟨hpre, hcons, hpa_after⟩ := compile_withdrawal_publicPre_and_consistent
    pPay wPay ctxPay sPay compiled hcompile out hout hwh
  have habs := absPublic_trPublic_of_public_bytes (I3.publicOf32 (.Withdrawal pPay) compiled) out pub hout hpubOf
  exact ⟨stage24_pack_and_verify_of_aligned D X ContractAny
    ContractReserve hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1
    hBufPA hBoxPA hSort hDedup entryCtx H hd c
    (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc k8 st_k modelPub pub q hpub_compact al
    htag hpubW (I3.publicOf32 (.Withdrawal pPay) compiled) hpre hcons habs, hpa_after⟩

end Aligned

#print axioms stage24_pack_and_verify_core
#print axioms stage24_pack_and_verify_of_aligned
#print axioms stage24_pack_and_verify_transfer
#print axioms stage24_pack_and_verify_withdrawal

end CpAlign
end
