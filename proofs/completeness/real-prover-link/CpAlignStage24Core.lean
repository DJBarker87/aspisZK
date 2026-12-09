import PlatformWord
import CpTracePack
import CpAlignStage24Vecs
import AspisHonestFrontCausalW13

/-!
# CpAlign Stage 24 Core Assembly (`CpAlignStage24Core`)

Modular, low-memory core of Stage 24/24 (imports ONLY `CpTracePack`, `CpAlignStage24Vecs`,
and `AspisHonestFrontCausalW13` — NO `CpAlignModelBytes` or `AspisBlitzRustClean`):

Given any verified 55,815-byte G32 wire `wire` (`hx1_ver`, `hpa_ver`, `hmodel`, `himg`, `hnbad`)
whose magic (`[0, 8)`), front bytes (`[8, 28359)`), and merged tree slots (`[28359, 55431)`)
agree with a 57,607-byte `HonestCompactPub` compact proof:
1. **`causalPrefix_rounds_eq_prefixOf_erased`**: equates the erased `n`-round prefix of
   `prefixOf` with `FinalRows.causalPrefix`.
2. **`stage24_pack_of_verified_wire`**: runs `pa_final_sumcheck_vectors_of_model_accepts`,
   `CpTrace.emitted_one_tx_pack_of_honest_compact`, `FinalRows.causal_final_step` at rows `33..39`,
   and `cert_eq_of_stageD_rounds`, concluding:
   - `ProverAspis.verifier.candidate.one_tx.pack HostSha256 pubPA (Vec.deref compact) () = ok (.Ok packed)`,
   - `packed.val.length = 55815`,
   - `packed.val.map codecByte = p.wire`,
   - client `ProverAspis...verify_unobserved ... (Vec.deref packed) = ok (.Ok ())`,
   - on-chain `AspisX1...verify_unobserved ... (Vec.deref packed) = ok (.Ok ())`.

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
open AspisRefine AspisRefine.CompleteV2 AspisRefine.CompleteV2Row8 AspisRefine.Stage2
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFieldsW5 AspisRefine.HonestFinalRowsW5
open AspisRefine.HonestFrontW5 AspisRefine.HonestStoredW5
open AspisRefine.HonestCertificate AspisRefine.Messages
open AspisBlitzRustConv AspisBlitzRustConvW6 AspisBlitzRustConvW15
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.S8
open CpLink CpLink.VerifyBridge CpTrace CpVerif CpVerif.Reverse

attribute [local instance] Classical.propDecidable

private theorem prefixOf_succ_eq (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (step : Step) (n : Nat) :
    prefixOf stored H pub step (n + 1) =
      (prefixOf stored H pub step n).ext (msgAt stored H pub step n) (chalAt stored H pub step n) := rfl

private theorem messages_transcript_eq_erase_causalPrefix
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Bytes → State) (n : Nat) :
    Messages.transcript D X pub stored parsed H n =
      LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H n) := rfl

attribute [local irreducible] AspisR33.transcriptR33 AspisR1.LiteralByteSampler.samp
  prefixOf

/-! ## 1. Utility Lemmas -/

private theorem hostSha256_digest_total_of_agree (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ()) :
    ∀ (h : Unit) (parts : Slice (Slice U8)),
      ∃ out, ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest h parts = ok out := by
  intro h parts
  cases h
  exact ⟨_, hd.digest_eq parts⟩

private theorem list_u8_eq_of_map_codecByte {l1 l2 : List U8}
    (h : l1.map AspisRefine.codecByte = l2.map AspisRefine.codecByte) : l1 = l2 := by
  exact (List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq (Fin.mk.inj hab))) h

private theorem slice_front_eq_of_map_codecByte (compact wire : Slice U8)
    (hwire_map : wire.val.map AspisRefine.codecByte = AspisRefine.codecModelBytes wire)
    (hbytes : ((compact.val.slice 0 28359).drop 8).map AspisRefine.codecByte =
      ((AspisRefine.codecModelBytes wire).drop 8).take 28351) :
    (compact.val.slice 0 28359).drop 8 = (wire.val.slice 0 28359).drop 8 := by
  apply list_u8_eq_of_map_codecByte
  rw [hbytes, ← hwire_map]
  simp only [List.slice, List.drop_zero, List.map_drop, List.map_take, List.drop_take]

private theorem one_tx_magic_map_codecByte :
    ProverAspis.verifier.candidate.one_tx.format.MAGIC.val.map AspisRefine.codecByte =
      AspisOneTx.summedMagic := by
  unfold ProverAspis.verifier.candidate.one_tx.format.MAGIC AspisOneTx.summedMagic
  decide

private theorem list_append4_eq_of_slices (a b c d w : Bytes)
    (h1 : a = w.take 8)
    (h2 : b = (w.drop 8).take 28351)
    (h3 : c = (w.drop 28359).take 27072)
    (h4 : d = w.drop 55431) :
    a ++ b ++ c ++ d = w := by
  rw [h1, h2, h3, h4]
  have hA : w.take 8 ++ (w.drop 8).take 28351 = w.take 28359 := by
    rw [show (28359 : Nat) = 8 + 28351 from rfl, List.take_add]
  have hB : w.take 28359 ++ (w.drop 28359).take 27072 = w.take 55431 := by
    rw [show (55431 : Nat) = 28359 + 27072 from rfl, List.take_add]
  rw [hA, hB, List.take_append_drop]

private theorem rhoOf_semChal (s : State) :
    SelectedChallengeMap.rhoOf (R0P.SemSource.semChal s) = R0P.SemSource.qm31Sample s := by
  simp [SelectedChallengeMap.rhoOf, R0P.SemSource.semChal, QuadraticAlgebra.algebraMap_re]

theorem causalPrefix_rounds_eq_prefixOf_erased
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Bytes → State)
    (step : Step)
    (htr40 : LiteralTranscript.erasePrefix (prefixOf stored H pub step 40) =
      Messages.transcript D X pub stored parsed H 40)
    (n : Nat) (hn : n ≤ 40) :
    LiteralTranscript.erasePrefix (prefixOf stored H pub step n) =
      LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H n) := by
  have h1 : LiteralTranscript.erasePrefix (prefixOf stored H pub step n) =
      ⟨pub, (LiteralTranscript.erasePrefix (prefixOf stored H pub step 40)).rounds.take n⟩ := by
    have hst : (LiteralTranscript.erasePrefix (prefixOf stored H pub step n)).statement = pub := by
      simpa [LiteralTranscript.erasePrefix] using prefix_statement stored H pub step n
    have hlen : (LiteralTranscript.erasePrefix (prefixOf stored H pub step n)).rounds.length = n := by
      simpa [LiteralTranscript.erasePrefix] using prefix_length stored H pub step n
    have hlen40 : (LiteralTranscript.erasePrefix (prefixOf stored H pub step 40)).rounds.length = 40 := by
      simpa [LiteralTranscript.erasePrefix] using prefix_length stored H pub step 40
    cases hp : LiteralTranscript.erasePrefix (prefixOf stored H pub step n) with
    | mk st rs =>
      rw [hp] at hst hlen
      simp only at hst hlen
      subst hst
      congr 1
      apply List.ext_getElem (by rw [hlen, List.length_take, hlen40]; omega)
      intro k hk1 hk2
      have hkn : k < n := hlen ▸ hk1
      have he1 : (LiteralTranscript.erasePrefix (prefixOf stored H st step n)).rounds[k]? =
          some (LiteralTranscript.erase (msgAt stored H st step k), chalAt stored H st step k) := by
        simp only [LiteralTranscript.erasePrefix, List.getElem?_map,
          prefix_entry stored H st step n k hkn, Option.map_some]
      have he2 : (LiteralTranscript.erasePrefix (prefixOf stored H st step 40)).rounds[k]? =
          some (LiteralTranscript.erase (msgAt stored H st step k), chalAt stored H st step k) := by
        simp only [LiteralTranscript.erasePrefix, List.getElem?_map,
          prefix_entry stored H st step 40 k (by omega), Option.map_some]
      rw [hp] at he1
      have hget1 : rs[k]? = some (rs[k]'hk1) := List.getElem?_eq_getElem hk1
      have hget2 : ((LiteralTranscript.erasePrefix (prefixOf stored H st step 40)).rounds.take n)[k]? =
          some (((LiteralTranscript.erasePrefix (prefixOf stored H st step 40)).rounds.take n)[k]'hk2) :=
        List.getElem?_eq_getElem hk2
      rw [List.getElem?_take, ite_eq_left hkn, he2] at hget2
      rw [hget1] at he1
      exact Option.some.inj (he1.trans hget2)
  have hcp_len : ∀ j, (FinalRows.causalPrefix D X pub stored parsed H j).rounds.length = j := by
    intro j; induction j with
    | zero => unfold FinalRows.causalPrefix AspisR33.transcriptR33; rfl
    | succ j ihj =>
      unfold FinalRows.causalPrefix at ihj ⊢
      rw [AspisR33.transcriptR33.eq_def]; simp [FS.Prefix.ext, ihj]
  have hcp_st : ∀ j, (FinalRows.causalPrefix D X pub stored parsed H j).statement = pub := by
    intro j; induction j with
    | zero => unfold FinalRows.causalPrefix AspisR33.transcriptR33; rfl
    | succ j ihj =>
      unfold FinalRows.causalPrefix at ihj ⊢
      rw [AspisR33.transcriptR33.eq_def]; exact ihj
  have h2 : LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H n) =
      ⟨pub, (Messages.transcript D X pub stored parsed H 40).rounds.take n⟩ := by
    have htr_take : ∀ m, n ≤ m →
        LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H n) =
          ⟨pub, (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H m)).rounds.take n⟩ := by
      intro m hm
      induction m with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0
        unfold FinalRows.causalPrefix AspisR33.transcriptR33 LiteralTranscript.erasePrefix
        rfl
      | succ m ih =>
        by_cases hlt : n ≤ m
        · rw [ih hlt]
          congr 1
          have hstep : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H (m + 1))).rounds =
              (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H m)).rounds ++
              [(LiteralTranscript.erase ((AspisR33.protocolR33 D X).msg stored (Messages.msgsOf D X pub stored parsed H) m
                  (FinalRows.causalPrefix D X pub stored parsed H m)),
                (eval H ((AspisR33.protocolR33 D X).samp m (FinalRows.causalPrefix D X pub stored parsed H m)
                  ((AspisR33.protocolR33 D X).msg stored (Messages.msgsOf D X pub stored parsed H) m
                    (FinalRows.causalPrefix D X pub stored parsed H m))).toProgram).2)] := by
            unfold FinalRows.causalPrefix
            rw [AspisR33.transcriptR33.eq_def]
            simp [LiteralTranscript.erasePrefix, FS.Prefix.ext]
          have hlen_m : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H m)).rounds.length = m := by
            simpa [LiteralTranscript.erasePrefix] using hcp_len m
          rw [hstep, List.take_append_of_le_length (by omega)]
        · have hnm : n = m + 1 := by omega
          subst hnm
          have hlen_m1 : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H (m + 1))).rounds.length = m + 1 := by
            simpa [LiteralTranscript.erasePrefix] using hcp_len (m + 1)
          have hst_m1 : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H (m + 1))).statement = pub :=
            hcp_st (m + 1)
          cases hc : LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H (m + 1)) with
          | mk st rs =>
            rw [hc] at hlen_m1 hst_m1
            have hst_eq : st = pub := hst_m1
            have hlen_rs : rs.length = m + 1 := hlen_m1
            subst hst_eq
            congr 1
            exact (List.take_of_length_le (show rs.length ≤ m + 1 by omega)).symm
    exact htr_take 40 hn
  rw [h1, h2, htr40]

/-! ## 2. Stage-D Rows 33..39 Helpers (Abstract over `step`, `F`, `U`, `pairs`) -/

private theorem finalMessage_val_eq_framed (s : Slice U8)
    (hlen : (AspisRefine.codecModelBytes s).length = 64) :
    (AspisRows40.Protocol.finalMessage (AspisRefine.codecModelBytes s) hlen).val =
      FinalRows.framed s := by
  have hs : s.val.length = 64 := by simpa [AspisRefine.codecModelBytes] using hlen
  unfold AspisRows40.Protocol.finalMessage FinalRows.framed
  simp only [AspisRefine.codecModelBytes, hs]
  rfl

private theorem readChal_of_typed_step
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : AspisRR.Public) (step : Step)
    (q22 : Fin 22 → Fin 262144) (p : Parsed)
    (htr_erased : LiteralTranscript.erasePrefix (prefixOf p.wire H pub step 40) =
      Messages.transcript D X pub p.wire p H 40)
    (j : Nat) (hhi : j < 40)
    (m : SelectedTranscriptParams.Message) (s_out s_next : State)
    (hrow : (typedRows p q22 (Messages.transcript D X pub p.wire p H 40))[j]? =
      some (.payload m, (TranscriptView.Value.ordinary (R0P.SemSource.semChal s_out), s_next))) :
    SelectedChallengeMap.rhoOf (readChal (prefixOf p.wire H pub step 40) j) =
      R0P.SemSource.qm31Sample s_out := by
  rw [← htr_erased] at hrow
  have hpe : (LiteralTranscript.erasePrefix (prefixOf p.wire H pub step 40)).rounds[j]? =
      some (LiteralTranscript.erase (msgAt p.wire H pub step j), chalAt p.wire H pub step j) := by
    simp only [LiteralTranscript.erasePrefix, List.getElem?_map,
      prefix_entry p.wire H pub step 40 j hhi, Option.map_some]
  simp only [typedRows, List.getElem?_mapIdx, hpe, Option.map_some] at hrow
  have hch := (Prod.mk.inj (Option.some.inj hrow)).2
  have hrc : readChal (prefixOf p.wire H pub step 40) j = chalVal (chalAt p.wire H pub step j) :=
    readChal_prefix p.wire H pub step 40 j hhi
  rw [hrc, hch]
  exact rhoOf_semChal s_out

private theorem claimsMessage_eq_finalMessage (a b : EW) (bs : Bytes)
    (hlen : bs.length = 64) (heq : bs = AspisR33.claimsPayload a b) :
    AspisR33.claimsMessage a b = .payload (AspisRows40.Protocol.finalMessage bs hlen) := by
  subst heq; rfl

private theorem causalPrefix_take_eq
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Bytes → State)
    (n m : Nat) (hnm : n ≤ m) :
    LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H n) =
      ⟨pub, (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H m)).rounds.take n⟩ := by
  have hcp_len : ∀ j, (FinalRows.causalPrefix D X pub stored parsed H j).rounds.length = j := by
    intro j; induction j with
    | zero => unfold FinalRows.causalPrefix AspisR33.transcriptR33; rfl
    | succ j ihj =>
      unfold FinalRows.causalPrefix at ihj ⊢
      rw [AspisR33.transcriptR33.eq_def]; simp [FS.Prefix.ext, ihj]
  have hcp_st : ∀ j, (FinalRows.causalPrefix D X pub stored parsed H j).statement = pub := by
    intro j; induction j with
    | zero => unfold FinalRows.causalPrefix AspisR33.transcriptR33; rfl
    | succ j ihj =>
      unfold FinalRows.causalPrefix at ihj ⊢
      rw [AspisR33.transcriptR33.eq_def]; exact ihj
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    unfold FinalRows.causalPrefix AspisR33.transcriptR33 LiteralTranscript.erasePrefix
    rfl
  | succ m ih =>
    by_cases hlt : n ≤ m
    · rw [ih hlt]
      congr 1
      have hstep : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H (m + 1))).rounds =
          (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H m)).rounds ++
          [(LiteralTranscript.erase ((AspisR33.protocolR33 D X).msg stored (Messages.msgsOf D X pub stored parsed H) m
              (FinalRows.causalPrefix D X pub stored parsed H m)),
            (eval H ((AspisR33.protocolR33 D X).samp m (FinalRows.causalPrefix D X pub stored parsed H m)
              ((AspisR33.protocolR33 D X).msg stored (Messages.msgsOf D X pub stored parsed H) m
                (FinalRows.causalPrefix D X pub stored parsed H m))).toProgram).2)] := by
        unfold FinalRows.causalPrefix
        rw [AspisR33.transcriptR33.eq_def]
        simp [LiteralTranscript.erasePrefix, FS.Prefix.ext]
      have hlen_m : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H m)).rounds.length = m := by
        simpa [LiteralTranscript.erasePrefix] using hcp_len m
      rw [hstep, List.take_append_of_le_length (by omega)]
    · have hnm' : n = m + 1 := by omega
      subst hnm'
      have hlen_m1 : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H (m + 1))).rounds.length = m + 1 := by
        simpa [LiteralTranscript.erasePrefix] using hcp_len (m + 1)
      have hst_m1 : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H (m + 1))).statement = pub :=
        hcp_st (m + 1)
      cases hc : LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H (m + 1)) with
      | mk st rs =>
        rw [hc] at hlen_m1 hst_m1
        have hst_eq : st = pub := hst_m1
        have hlen_rs : rs.length = m + 1 := hlen_m1
        subst hst_eq
        congr 1
        exact (List.take_of_length_le (show rs.length ≤ m + 1 by omega)).symm

private theorem erasePrefix_statement (P : LiteralTranscript.Prefix) :
    (LiteralTranscript.erasePrefix P).statement = P.statement := rfl

private theorem causalPrefix_take33
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Bytes → State) :
    LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H 33) =
      AspisOneTx.take33 (Messages.transcript D X pub stored parsed H 40) := by
  have h1 := causalPrefix_take_eq D X pub stored parsed H 33 40 (by decide)
  have h40 : ∀ j, (FinalRows.causalPrefix D X pub stored parsed H j).statement = pub := by
    intro j; induction j with
    | zero => unfold FinalRows.causalPrefix AspisR33.transcriptR33; rfl
    | succ j ihj => unfold FinalRows.causalPrefix at ihj ⊢; rw [AspisR33.transcriptR33.eq_def]; exact ihj
  rw [messages_transcript_eq_erase_causalPrefix D X pub stored parsed H 40]
  unfold AspisOneTx.take33
  have hst : (LiteralTranscript.erasePrefix (FinalRows.causalPrefix D X pub stored parsed H 40)).statement = pub :=
    (erasePrefix_statement _).trans (h40 40)
  rw [hst]
  exact h1

private theorem stage24_g32_row33
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : AspisRR.Public) (step : Step)
    (q22 : Fin 22 → Fin 262144) (p : Parsed)
    (hreached : AspisOneTx.parseReachedS p.wire (Messages.transcript D X pub p.wire p H 40) = some p)
    (htr_erased : LiteralTranscript.erasePrefix (prefixOf p.wire H pub step 40) =
      Messages.transcript D X pub p.wire p H 40)
    (i_src : RecordedBinaryExperimentBin.SourceInputs)
    (hq_m : queries (AspisOneTx.take33 (Messages.transcript D X pub p.wire p H 40)) = some q22)
    (hi_src : OraclePortStoredDecisionDraftC4.input p q22 (AspisOneTx.take33 (Messages.transcript D X pub p.wire p H 40)) = some i_src)
    (cb : Array U8 64#usize)
    (hcb_claims : cb.val.map AspisRefine.codecByte =
      AspisR33.claimsPayload (i_src.data.p1.eval i_src.data.alpha1)
        (rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i_src.rho)
          (QueryResidualBridge.values i_src.data q22))) :
    SelectedChallengeMap.rhoOf (readChal (prefixOf p.wire H pub step 40) 33) =
      R0P.SemSource.qm31Sample (finalRoundDuplex H (FinalRows.causalState D X pub p.wire p H 33) 33#u8 (Array.to_slice cb)).1 ∧
    FinalRows.causalState D X pub p.wire p H 34 =
      (finalRoundDuplex H (FinalRows.causalState D X pub p.wire p H 33) 33#u8 (Array.to_slice cb)).2 := by
  have hcb_len : (AspisRefine.codecModelBytes (Array.to_slice cb)).length = 64 := by
    have := cb.property; simp [AspisRefine.codecModelBytes, Array.to_slice, this]
  let m33 : SelectedTranscriptParams.Message :=
    AspisRows40.Protocol.finalMessage (AspisRefine.codecModelBytes (Array.to_slice cb)) hcb_len
  have hread33 : AspisR33.read33 p.wire (FinalRows.causalPrefix D X pub p.wire p H 33) =
      some (i_src.data.p1.eval i_src.data.alpha1,
        rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i_src.rho)
          (QueryResidualBridge.values i_src.data q22)) := by
    unfold AspisR33.read33
    rw [causalPrefix_take33, AspisR33.read33Bytes_take33]
    exact AspisR33.read33Bytes_of_input p.wire _ p q22 i_src hreached hq_m hi_src
  have hcb_eq_claims : AspisRefine.codecModelBytes (Array.to_slice cb) =
      AspisR33.claimsPayload (i_src.data.p1.eval i_src.data.alpha1)
        (rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i_src.rho)
          (QueryResidualBridge.values i_src.data q22)) := by
    have h1 : AspisRefine.codecModelBytes (Array.to_slice cb) = cb.val.map AspisRefine.codecByte := by
      simp [AspisRefine.codecModelBytes, AspisRefine.codecByte, Array.to_slice]
    rw [h1, hcb_claims]
  have hm33 : (AspisR33.protocolR33 D X).msg p.wire (Messages.msgsOf D X pub p.wire p H) 33
      (FinalRows.causalPrefix D X pub p.wire p H 33) = .payload m33 := by
    rw [AspisR33.message_33, AspisR33.derived33_success _ _ _ _ hread33]
    exact claimsMessage_eq_finalMessage _ _ _ hcb_len hcb_eq_claims
  have hfr33 : m33.val = FinalRows.framed (Array.to_slice cb) :=
    finalMessage_val_eq_framed (Array.to_slice cb) hcb_len
  have hstep33 := FinalRows.causal_final_step D X pub p.wire p H q22 33 (le_refl _) (by decide)
    33#u8 rfl (Array.to_slice cb) m33 hm33 hfr33
  exact ⟨readChal_of_typed_step D X H pub step q22 p htr_erased 33 (by decide) m33 _ _ hstep33.1, hstep33.2⟩

private theorem stage24_g32_row_b
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : AspisRR.Public) (step : Step)
    (q22 : Fin 22 → Fin 262144) (p : Parsed)
    (htr_erased : LiteralTranscript.erasePrefix (prefixOf p.wire H pub step 40) =
      Messages.transcript D X pub p.wire p H 40)
    (pairs : Fin 6 → EW × EW)
    (hcert_read_all : ∀ b : Fin 6,
      slice p.wire (AspisOneTx.certificateStart + 64 * b.val) 64 =
        AspisR33.claimsPayload (pairs b).1 (pairs b).2)
    (b : Fin 6) (s4 : Slice U8)
    (hs4 : s4.val.map AspisRefine.codecByte = AspisR33.claimsPayload (pairs b).1 (pairs b).2) :
    SelectedChallengeMap.rhoOf (readChal (prefixOf p.wire H pub step 40) (34 + b.val)) =
      R0P.SemSource.qm31Sample (finalRoundDuplex H (FinalRows.causalState D X pub p.wire p H (34 + b.val))
        (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega)) s4).1 ∧
    FinalRows.causalState D X pub p.wire p H (34 + (b.val + 1)) =
      (finalRoundDuplex H (FinalRows.causalState D X pub p.wire p H (34 + b.val))
        (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega)) s4).2 := by
  have hs4_len : (AspisRefine.codecModelBytes s4).length = 64 := by
    have h1 : AspisRefine.codecModelBytes s4 = s4.val.map AspisRefine.codecByte := rfl
    rw [h1, hs4]; exact AspisR33.claimsPayload_length _ _
  let mb : SelectedTranscriptParams.Message :=
    AspisRows40.Protocol.finalMessage (AspisRefine.codecModelBytes s4) hs4_len
  have hmb : (AspisR33.protocolR33 D X).msg p.wire (Messages.msgsOf D X pub p.wire p H) (34 + b.val)
      (FinalRows.causalPrefix D X pub p.wire p H (34 + b.val)) = .payload mb := by
    rw [AspisR33.message_off33 D X p.wire _ (34 + b.val) _ (by omega),
      Messages.msgsOf_off33 D X pub p.wire p H (34 + b.val) (by omega)]
    simp only [Messages.baseMsgs, show ¬(34 + b.val = 0) by omega,
      show ¬(34 + b.val < 33) by omega, show ¬(34 + b.val = 33) by omega, ite_false]
    have hcert_read := hcert_read_all b
    apply congrArg LiteralTranscript.Message.payload
    apply Subtype.ext
    have hsub : 34 + b.val - 34 = b.val := by omega
    have hmb_val : mb.val = OraclePortCompactDraft.framed (AspisR33.claimsPayload (pairs b).1 (pairs b).2) := by
      simp only [mb, AspisRows40.Protocol.finalMessage, OraclePortCompactDraft.framed,
        Messages.le32_public, AspisR33.claimsPayload_length]
      have : AspisRefine.codecModelBytes s4 = AspisR33.claimsPayload (pairs b).1 (pairs b).2 := hs4
      simp only [this]
    have hcp_eq : Messages.certificatePayload p.wire b.val =
        slice p.wire (AspisOneTx.certificateStart + 64 * b.val) 64 := rfl
    have hcp_len : (Messages.certificatePayload p.wire b.val).length = 64 := by
      rw [hcp_eq, hcert_read]; exact AspisR33.claimsPayload_length _ _
    have hlen_fr : (OraclePortCompactDraft.framed (Messages.certificatePayload p.wire b.val)).length ≤
        SelectedTranscriptParams.D := by
      simp only [OraclePortCompactDraft.framed, Messages.le32_public,
        List.length_append, hcp_len, PublicInitFrame.lengthBytes_length]
      norm_num [SelectedTranscriptParams.D]
    have hbounded : (Messages.bounded (OraclePortCompactDraft.framed (Messages.certificatePayload p.wire b.val))).val =
        OraclePortCompactDraft.framed (Messages.certificatePayload p.wire b.val) :=
      Messages.bounded_exact _ hlen_fr
    rw [hmb_val, hsub, hbounded, hcp_eq, hcert_read]
  have hfrb : mb.val = FinalRows.framed s4 :=
    finalMessage_val_eq_framed s4 hs4_len
  have hstepb := FinalRows.causal_final_step D X pub p.wire p H q22 (34 + b.val) (by omega) (by omega)
    (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega))
    (by simp [U8.ofNatCore]) s4 mb hmb hfrb
  exact ⟨readChal_of_typed_step D X H pub step q22 p htr_erased (34 + b.val) (by omega) mb _ _ hstepb.1,
    by simpa only [Nat.add_assoc] using hstepb.2⟩

private theorem stage24_g32_pairs
    (H : Bytes → State) (pub : AspisRR.Public) (B : Step)
    (pre : Bytes) (sem : List Bytes) (F : Nat → EW) (U : KQ → Nat → EW) (p : Parsed)
    (hpre_len : pre.length = 55431)
    (hparse_pre : HonestParse pre sem)
    (hp_wire : p.wire = storedOf pre H pub F U B)
    (b : Fin 6) :
    pairsOf pre H pub F U B b =
      (((roundsFrom (List.ofFn (fun j : Fin 6 => SelectedChallengeMap.rhoOf (readChal (prefixOf p.wire H pub (finalStep F U B) 40) (34 + j.val))))
        F (U (SelectedChallengeMap.rhoOf (readChal (prefixOf p.wire H pub (finalStep F U B) 40) 33))))[b.val]?).map Prod.snd).getD (0, 0) := by
  let P40 := prefixOf p.wire H pub (finalStep F U B) 40
  let lam_g32 : KQ := SelectedChallengeMap.rhoOf (readChal P40 33)
  let cs_g32 : Fin 6 → KQ := fun j => SelectedChallengeMap.rhoOf (readChal P40 (34 + j.val))
  change pairsOf pre H pub F U B b =
    (((roundsFrom (List.ofFn cs_g32) F (U lam_g32))[b.val]?).map Prod.snd).getD (0, 0)
  unfold pairsOf finalPair
  have hps := HonestStoredW5.prefix_storedOf pre sem hpre_len hparse_pre H pub F U B (34 + b.val)
  rw [← hp_wire] at hps
  rw [← hps]
  have hrc33 : readChal (prefixOf p.wire H pub (finalStep F U B) (34 + b.val)) 33 = readChal P40 33 := by
    rw [readChal_prefix p.wire H pub (finalStep F U B) (34 + b.val) 33 (by omega),
      readChal_prefix p.wire H pub (finalStep F U B) 40 33 (by decide)]
  have htake_ch : (chalsUpTo (prefixOf p.wire H pub (finalStep F U B) (34 + b.val)) b.val).take b.val =
      (List.ofFn cs_g32).take b.val := by
    apply List.ext_getElem (by simp [chalsUpTo])
    intro j hj1 hj2
    have hjb : j < b.val := by simp [chalsUpTo] at hj1; omega
    simp only [List.getElem_take, chalsUpTo, List.getElem_ofFn, ite_eq_left hjb, cs_g32]
    rw [readChal_prefix p.wire H pub (finalStep F U B) (34 + b.val) (34 + j) (by omega),
      readChal_prefix p.wire H pub (finalStep F U B) 40 (34 + j) (by omega)]
  rw [hrc33, roundsFrom_pair_take _ (List.ofFn cs_g32) (by simp [chalsUpTo]) b.val htake_ch F (U lam_g32)]

private theorem stage24_extract_inputs
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : AspisRR.Public) (step : Step)
    (q22 : Fin 22 → Fin 262144) (rhoV : EW) (data : MatchingSupport.Data EW) (p : Parsed)
    (htr_erased : LiteralTranscript.erasePrefix (prefixOf p.wire H pub step 40) =
      Messages.transcript D X pub p.wire p H 40)
    (hread_data : LiteralMatchingData.read ((typedRows p q22 (LiteralTranscript.erasePrefix
      (prefixOf p.wire H pub step 40))).take 33) = some data)
    (hrho_tr : chalVal (chalAt p.wire H pub step 32) = rhoV)
    (i_src : RecordedBinaryExperimentBin.SourceInputs)
    (hi_src : OraclePortStoredDecisionDraftC4.input p q22
      (AspisOneTx.take33 (Messages.transcript D X pub p.wire p H 40)) = some i_src) :
    i_src.data = data ∧ i_src.rho = rhoV ∧
      i_src.state32 = FinalRows.causalState D X pub p.wire p H 33 := by
  obtain ⟨hfields_isrc, hread_isrc⟩ :=
    input_fields p q22 (AspisOneTx.take33 (Messages.transcript D X pub p.wire p H 40)) i_src hi_src
  have hdata_eq : i_src.data = data := by
    have hrc := hread_data; rw [htr_erased] at hrc
    rw [typedRows_take33] at hread_isrc
    exact Option.some.inj (hread_isrc.symm.trans hrc)
  have hchal32 : chalAt p.wire H pub step 32 = (TranscriptView.Value.ordinary i_src.rho, i_src.state32) := by
    have hr32 := hfields_isrc.2.2.1; rw [← htr_erased] at hr32
    have hpe32 := prefix_entry p.wire H pub step 40 32 (by decide)
    simp only [AspisOneTx.take33, List.getElem?_take, ite_eq_left (by decide : 32 < 33),
      LiteralTranscript.erasePrefix, List.getElem?_map, hpe32, Option.map_some] at hr32
    exact (Prod.mk.inj (Option.some.inj hr32)).2
  have hrho_isrc : i_src.rho = rhoV := by
    have hrho_hh := hrho_tr; rw [hchal32] at hrho_hh; exact hrho_hh
  have hstate32_eq : i_src.state32 = FinalRows.causalState D X pub p.wire p H 33 := by
    have hst_chal : (chalAt p.wire H pub step 32).2 = i_src.state32 := by rw [hchal32]
    have hcp33 := causalPrefix_rounds_eq_prefixOf_erased D X pub p.wire p H step htr_erased 33 (by omega)
    unfold FinalRows.causalState
    rw [← hcp33, prefixOf_succ_eq p.wire H pub step 32,
      LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext, hst_chal]
  exact ⟨hdata_eq, hrho_isrc, hstate32_eq⟩

private theorem stage24_cert_abstract_fn
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (csFn : Nat → State) (lam_g32 : KQ) (cs_g32 : Fin 6 → KQ)
    (p_state : Array U8 32#usize) (hp_s32 : p_state = AspisRefine.bytesOf (csFn 33))
    (F : Nat → EW) (U : KQ → Nat → EW)
    (f_pa rel_pa : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact)
    (query_pa : alloc.vec.Vec ProverAspis.aspis_core.field.QM31)
    (hf_eq : ∀ j : Fin 64, absWideVec f_pa j.val = F j.val)
    (hu_eq : ∀ (lam : KQ) (j : Fin 64),
      absWideSlice (alloc.vec.Vec.deref rel_pa) j.val +
        LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j.val * lam) = U lam j.val)
    (cert : alloc.vec.Vec U8) (cb : Array U8 64#usize)
    (lambda : ProverAspis.aspis_core.field.QM31) (t1 : ProverAspis.transcript.Transcript Unit)
    (cs : Fin 6 → ProverAspis.aspis_core.field.QM31) (ts : Fin 7 → ProverAspis.transcript.Transcript Unit)
    (rounds : List (KQ × EW × EW)) (hR : rounds.length = 6)
    (hsk33 : ProverAspis.transcript.Transcript.scalar_k
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      { state := p_state, hash := () } 33#u8 (Array.to_slice cb) = ok (lambda, t1))
    (hts0 : ts 0 = t1)
    (hsk_all : ∀ i : Fin 6, ∃ s4 : Slice U8,
      s4.val = (cert.val.drop (64 * i.val)).take 64 ∧
      ProverAspis.transcript.Transcript.scalar_k
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (ts i.castSucc)
        (U8.ofNatCore (34 + i.val) (by change 34 + i.val < 2 ^ 8; omega)) s4 =
        ok (cs i, ts i.succ))
    (hrounds_eq : rounds = roundsFrom (List.ofFn (fun i : Fin 6 => absKQ (cs i)))
      (absWideVec f_pa)
      (fun j => absWideSlice (alloc.vec.Vec.deref rel_pa) j +
        LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j * absKQ lambda)))
    (hcert_eq : cert.val.map AspisRefine.codecByte = HonestCertificate.certificate (roundsCertPairs rounds hR))
    (pairs : Fin 6 → HonestCertificate.Pair)
    (hrow33 : lam_g32 = R0P.SemSource.qm31Sample (finalRoundDuplex H (csFn 33) 33#u8 (Array.to_slice cb)).1 ∧
      csFn 34 = (finalRoundDuplex H (csFn 33) 33#u8 (Array.to_slice cb)).2)
    (hrow_b : ∀ (b : Fin 6) (s4 : Slice U8),
      s4.val.map AspisRefine.codecByte = AspisR33.claimsPayload (pairs b).1 (pairs b).2 →
      cs_g32 b = R0P.SemSource.qm31Sample (finalRoundDuplex H (csFn (34 + b.val))
        (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega)) s4).1 ∧
      csFn (34 + (b.val + 1)) = (finalRoundDuplex H (csFn (34 + b.val))
        (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega)) s4).2)
    (hpairs_g32 : ∀ b : Fin 6,
      pairs b = (((roundsFrom (List.ofFn cs_g32) F (U lam_g32))[b.val]?).map Prod.snd).getD (0, 0)) :
    cert.val.map AspisRefine.codecByte = HonestCertificate.certificate pairs :=
  cert_eq_of_stageD_rounds H hd (csFn 33) p_state hp_s32 F U f_pa rel_pa query_pa hf_eq hu_eq
    cert cb lambda t1 cs ts rounds hR hsk33 hts0 hsk_all hrounds_eq hcert_eq
    lam_g32 cs_g32 (fun j => csFn (34 + j.val)) pairs
    hrow33 (fun b s4 hs4 => hrow_b b s4 hs4) hpairs_g32

private theorem storedOf_cert_read
    (H : Bytes → State) (pub : AspisRR.Public) (B : Step)
    (pre : Bytes) (F : Nat → EW) (U : KQ → Nat → EW) (p : Parsed)
    (hpre_len : pre.length = 55431)
    (hp_wire : p.wire = storedOf pre H pub F U B) (b : Fin 6) :
    slice p.wire (AspisOneTx.certificateStart + 64 * b.val) 64 =
      AspisR33.claimsPayload (pairsOf pre H pub F U B b).1 (pairsOf pre H pub F U B b).2 := by
  rw [hp_wire]
  exact HonestCertificate.read (pairsOf pre H pub F U B) pre hpre_len b

private theorem storedOf_drop_55431
    (H : Bytes → State) (pub : AspisRR.Public) (B : Step)
    (pre : Bytes) (F : Nat → EW) (U : KQ → Nat → EW) (p : Parsed)
    (hpre_len : pre.length = 55431)
    (hp_wire : p.wire = storedOf pre H pub F U B) :
    HonestCertificate.certificate (pairsOf pre H pub F U B) = p.wire.drop 55431 := by
  rw [hp_wire, ← hpre_len]
  unfold storedOf
  exact List.drop_left.symm

private theorem stage24_cert_of_pack_abstract
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (pub : AspisRR.Public) (B : Step) (q22 : Fin 22 → Fin 262144)
    (pre : Bytes) (sem : List Bytes) (F : Nat → EW) (U : KQ → Nat → EW) (p : Parsed)
    (hpre_len : pre.length = 55431) (hparse_pre : HonestParse pre sem)
    (hp_wire : p.wire = storedOf pre H pub F U B)
    (hreachedD : AspisOneTx.parseReachedS p.wire (Messages.transcript D X pub p.wire p H 40) = some p)
    (htr_erased : LiteralTranscript.erasePrefix (prefixOf p.wire H pub (finalStep F U B) 40) =
      Messages.transcript D X pub p.wire p H 40)
    (i_src : RecordedBinaryExperimentBin.SourceInputs)
    (hq_m : queries (AspisOneTx.take33 (Messages.transcript D X pub p.wire p H 40)) = some q22)
    (hi_src : OraclePortStoredDecisionDraftC4.input p q22
      (AspisOneTx.take33 (Messages.transcript D X pub p.wire p H 40)) = some i_src)
    (p_state : Array U8 32#usize)
    (hp_s32 : p_state = AspisRefine.bytesOf (FinalRows.causalState D X pub p.wire p H 33))
    (f_pa rel_pa : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact)
    (query_pa : alloc.vec.Vec ProverAspis.aspis_core.field.QM31)
    (hf_eq : ∀ j : Fin 64, absWideVec f_pa j.val = F j.val)
    (hu_eq : ∀ (lam : KQ) (j : Fin 64),
      absWideSlice (alloc.vec.Vec.deref rel_pa) j.val +
        LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j.val * lam) = U lam j.val)
    (cert : alloc.vec.Vec U8) (cb : Array U8 64#usize)
    (lambda : ProverAspis.aspis_core.field.QM31) (t1 : ProverAspis.transcript.Transcript Unit)
    (cs : Fin 6 → ProverAspis.aspis_core.field.QM31) (ts : Fin 7 → ProverAspis.transcript.Transcript Unit)
    (rounds : List (KQ × EW × EW)) (hR : rounds.length = 6)
    (hcb_claims : cb.val.map AspisRefine.codecByte =
      AspisR33.claimsPayload (i_src.data.p1.eval i_src.data.alpha1)
        (rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i_src.rho)
          (QueryResidualBridge.values i_src.data q22)))
    (hsk33 : ProverAspis.transcript.Transcript.scalar_k
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      { state := p_state, hash := () } 33#u8 (Array.to_slice cb) = ok (lambda, t1))
    (hts0 : ts 0 = t1)
    (hsk_all : ∀ i : Fin 6, ∃ s4 : Slice U8,
      s4.val = (cert.val.drop (64 * i.val)).take 64 ∧
      ProverAspis.transcript.Transcript.scalar_k
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (ts i.castSucc)
        (U8.ofNatCore (34 + i.val) (by change 34 + i.val < 2 ^ 8; omega)) s4 =
        ok (cs i, ts i.succ))
    (hrounds_eq : rounds = roundsFrom (List.ofFn (fun i : Fin 6 => absKQ (cs i)))
      (absWideVec f_pa)
      (fun j => absWideSlice (alloc.vec.Vec.deref rel_pa) j +
        LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j * absKQ lambda)))
    (hcert_eq : cert.val.map AspisRefine.codecByte = HonestCertificate.certificate (roundsCertPairs rounds hR)) :
    cert.val.map AspisRefine.codecByte = p.wire.drop 55431 := by
  have hcert_g32 : cert.val.map AspisRefine.codecByte = HonestCertificate.certificate (pairsOf pre H pub F U B) :=
    stage24_cert_abstract_fn H hd
      (FinalRows.causalState D X pub p.wire p H)
      (SelectedChallengeMap.rhoOf (readChal (prefixOf p.wire H pub (finalStep F U B) 40) 33))
      (fun j : Fin 6 => SelectedChallengeMap.rhoOf (readChal (prefixOf p.wire H pub (finalStep F U B) 40) (34 + j.val)))
      p_state hp_s32 F U f_pa rel_pa query_pa hf_eq hu_eq
      cert cb lambda t1 cs ts rounds hR hsk33 hts0 hsk_all hrounds_eq hcert_eq
      (pairsOf pre H pub F U B)
      (stage24_g32_row33 D X H pub (finalStep F U B) q22 p hreachedD htr_erased i_src hq_m hi_src cb hcb_claims)
      (fun b s4 hs4 => stage24_g32_row_b D X H pub (finalStep F U B) q22 p htr_erased (pairsOf pre H pub F U B)
        (storedOf_cert_read H pub B pre F U p hpre_len hp_wire) b s4 hs4)
      (fun b => stage24_g32_pairs H pub B pre sem F U p hpre_len hparse_pre hp_wire b)
  exact hcert_g32.trans (storedOf_drop_55431 H pub B pre F U p hpre_len hp_wire)

/-! ## 3. Core Stage 24 Pack + Verification Transfer Theorem -/

/-- **Stage 24 Core Theorem**: given verified wire `wire` (`hx1_ver`, `hpa_ver`, `hmodel`, `himg`,
`hnbad`) whose magic, front bytes `[8, 28359)`, and merged tree slots `[28359, 55431)` match
`compactProofVecOfPublication modelPub`, emitted `one_tx.pack` succeeds and returns `packed` equal
byte-for-byte to `p.wire`, accepted by BOTH client `ProverAspis` and on-chain `AspisX1`. -/
theorem stage24_pack_of_verified_wire
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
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
    (habsPub : AspisRefine.Semantic.absPublic (VerifyBridge.trPublic pubPA) = ok (some pub))
    (modelPub : PVSim.Causal.Publication)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hpub_compact : HonestCompactPub modelPub nodeVal)
    (B : Step) (q22 : Fin 22 → Fin 262144)
    (pre : Bytes) (sem : List Bytes)
    (rhoV : EW) (data : MatchingSupport.Data EW) (p : Parsed)
    (wire : Slice U8)
    (hpre_len : pre.length = 55431)
    (hparse_pre : HonestParse pre sem)
    (hp_wire : p.wire = storedOf pre H pub (natVec data.f)
      (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B)
    (hparse' : AspisOneTx.parseSummed p.wire = some p)
    (hbytes : AspisRefine.codecModelBytes wire = p.wire)
    (htr_erased : LiteralTranscript.erasePrefix
      (prefixOf p.wire H pub (finalStep (natVec data.f)
        (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B) 40) =
      Messages.transcript D X pub p.wire p H 40)
    (hqueries_model : modelPub.queries = List.ofFn (fun i : Fin 22 => (q22 i).val))
    (hqueries_tr : queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (prefixOf p.wire H pub (finalStep (natVec data.f)
        (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B) 40))) = some q22)
    (hread_data : LiteralMatchingData.read ((typedRows p q22 (LiteralTranscript.erasePrefix
      (prefixOf p.wire H pub (finalStep (natVec data.f)
        (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B) 40))).take 33) = some data)
    (hrho_tr : chalVal (chalAt p.wire H pub (finalStep (natVec data.f)
      (uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)) B) 32) = rhoV)
    (hmagic_g32 : p.wire.take 8 = AspisOneTx.summedMagic)
    (himg : AspisRefine.Stage2.InputImage (VerifyBridge.trPublic pubPA) wire ⟨pub, Messages.baseMsgs p.wire p, p.wire⟩)
    (hnbad : ¬ AspisRefine.Stage2.Bad D X entryCtx H ⟨pub, Messages.baseMsgs p.wire p, p.wire⟩)
    (hmodel : AspisRefine.Transport.ModelAccepts D H ⟨pub, Messages.baseMsgs p.wire p, p.wire⟩)
    (hx1_ver : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      (AspisRefine.dig H) (VerifyBridge.trPublic pubPA) wire () = ok (.Ok ()))
    (hpa_ver : ProverAspis.verifier.candidate.one_tx.verify_unobserved
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA wire () = ok (.Ok ()))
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
  let F := natVec data.f
  let U := uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)
  let pairs := pairsOf pre H pub F U B
  let compact : Slice U8 := alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)
  have hfront_u8 : (compact.val.slice 0 28359).drop 8 = (wire.val.slice 0 28359).drop 8 :=
    slice_front_eq_of_map_codecByte compact wire
      (by rw [hbytes]; exact hbytes) (by rw [hbytes]; exact hfront_bytes)
  have hcompact_len57 : compact.val.length = 57607 := by
    have hl := (compactProofVec_length_eq_57607 modelPub nodeVal hpub_compact).1
    simpa only [compact, alloc.vec.Vec.deref, Slice.from_val] using hl
  have hshape_c : ProverAspis.verifier.candidate.parse_shape compact = ok (.Ok ProverAspis.transport.Variant.S2) :=
    compactProof_parse_shape_ok modelPub nodeVal hpub_compact
  obtain ⟨mpub, parsed, q_m, i_src, p_pa, cl1_pa, rhs2_pa, f_pa, rel_pa, query_pa,
      hmpub, hparsed, hq_m, hi_src, hvecs_ok, hqList, hcl1_c, hrhs2_c,
      hf_len, hrel_len, hq_len, hf_c, hrel_c, hq_c,
      hp_state, hrho_eq, hcl1_eq, hrhs2_eq, hf_eq, hrel_eq, hquery_eq⟩ :=
    pa_final_sumcheck_vectors_of_model_accepts D X ContractReserve
      hBufPA hBoxPA hco htz hResPA hSmallPA hSmallX1
      entryCtx H hd pubPA wire compact ⟨pub, Messages.baseMsgs p.wire p, p.wire⟩
      himg hnbad hmodel hx1_ver hpa_ver hshape_c (by omega) hfront_u8
  obtain rfl : pub = mpub := Option.some.inj (Result.ok_injective (habsPub.symm.trans hmpub))
  obtain rfl : p = parsed := Option.some.inj (hparse'.symm.trans (by rw [hbytes] at hparsed; exact hparsed : AspisOneTx.parseSummed p.wire = some parsed))
  rw [hbytes] at hq_m hi_src
  obtain rfl : q22 = q_m := by
    have hq_hh := hqueries_tr; rw [htr_erased] at hq_hh
    exact Option.some.inj (hq_hh.symm.trans hq_m)
  obtain ⟨mpubD, parsedD, hpubD, hpD, _, _, _, _, hreachedD, _, _, _, _⟩ :=
    model_accepts_details D X (VerifyBridge.trPublic pubPA) wire H
      ⟨pub, Messages.baseMsgs p.wire p, p.wire⟩ himg hmodel
  have hmpubD : mpubD = pub := Option.some.inj (Result.ok_injective (hpubD.symm.trans habsPub))
  have hparsedD : parsedD = p := Option.some.inj ((by rw [hbytes] at hpD; exact hpD : AspisOneTx.parseSummed p.wire = some parsedD).symm.trans hparse')
  rw [hmpubD, hparsedD, hbytes] at hreachedD
  obtain ⟨hdata_eq, hrho_isrc, hstate32_eq⟩ :=
    stage24_extract_inputs D X H pub (finalStep F U B) q22 rhoV data p
      htr_erased hread_data hrho_tr i_src hi_src
  have hq_eq_pub : p_pa.queries.val.map UScalar.val = modelPub.queries :=
    hqList.trans hqueries_model.symm
  obtain ⟨packed, cert, M0, M1, M2, cb, lambda, t1, cs, ts, rounds, hR,
      hpack_ok, hpacked_len, hcert_len, hM0_pw, hM1_pw, hM2_pw, hM0_mem, hM1_mem, hM2_mem,
      hpacked_val, hcb_bytes, hsk33, _hlam_c, hts0, _hcs_c, hsk_all, hrounds_eq, hcert_eq, _⟩ :=
    emitted_one_tx_pack_of_honest_compact
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (hostSha256_digest_total_of_agree H hd) hSort hDedup
      pubPA () modelPub nodeVal hpub_compact
      p_pa cl1_pa rhs2_pa f_pa rel_pa query_pa hvecs_ok hq_eq_pub
      hcl1_c hrhs2_c hq_len hf_c hrel_c hq_c
  have hcert_wire : cert.val.map AspisRefine.codecByte = p.wire.drop 55431 :=
    stage24_cert_of_pack_abstract D X H hd pub B q22 pre sem F U p hpre_len hparse_pre
      hp_wire hreachedD htr_erased i_src hq_m hi_src p_pa.state
      (hp_state.trans (congrArg AspisRefine.bytesOf hstate32_eq)) f_pa rel_pa query_pa
      (fun j => by rw [hf_eq j, hdata_eq])
      (fun lam j => by
        rw [hrel_eq j, hdata_eq]
        have hq_j := hquery_eq j
        have hrho_pa : absKQ p_pa.rho = SelectedChallengeMap.rhoOf rhoV := by rw [hrho_eq, hrho_isrc]
        have hmul : LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j.val * lam) =
            LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j.val) *
              LiteralOpeningView.eK lam := map_mul LiteralOpeningView.eK _ _
        rw [hmul, hq_j, hrho_pa]
        simp only [U, uvecg, natVec, j.isLt, mul_comm])
      cert cb lambda t1 cs ts rounds hR
      (by rw [hcb_bytes, hcl1_eq, hrhs2_eq, hrho_eq])
      hsk33 hts0 hsk_all hrounds_eq hcert_eq
  have hslots_g32 :
      (paddedTreeSlot 0 M0 (nodeVal 0) ++
       paddedTreeSlot 1 M1 (nodeVal 1) ++
       paddedTreeSlot 2 M2 (nodeVal 2)).map AspisRefine.codecByte =
      (p.wire.drop 28359).take 27072 :=
    hslots_fn p_pa.queries hq_eq_pub M0 M1 M2 hM0_pw hM1_pw hM2_pw hM0_mem hM1_mem hM2_mem
  have hpacked_eq_wire : packed.val.map AspisRefine.codecByte = p.wire := by
    have hpack_assoc : packed.val =
        ProverAspis.verifier.candidate.one_tx.format.MAGIC.val ++
        (compact.val.slice 0 28359).drop 8 ++
        (paddedTreeSlot 0 M0 (nodeVal 0) ++
         paddedTreeSlot 1 M1 (nodeVal 1) ++
         paddedTreeSlot 2 M2 (nodeVal 2)) ++ cert.val := by
      simpa only [List.append_assoc] using hpacked_val
    rw [hpack_assoc]
    simp only [List.map_append]
    exact list_append4_eq_of_slices _ _ _ _ p.wire
      (one_tx_magic_map_codecByte.trans hmagic_g32.symm)
      hfront_bytes (by simpa only [List.map_append] using hslots_g32) hcert_wire
  have hderef_eq : alloc.vec.Vec.deref packed = wire := by
    apply Slice.ext
    apply list_u8_eq_of_map_codecByte
    have h1 : (alloc.vec.Vec.deref packed).val.map AspisRefine.codecByte = p.wire := by
      rw [alloc.vec.Vec.deref, Slice.from_val]; exact hpacked_eq_wire
    exact h1.trans hbytes.symm
  refine ⟨packed, hpack_ok, hpacked_len, hpacked_eq_wire, ?_, ?_⟩
  · rw [hderef_eq]; exact hpa_ver
  · rw [hderef_eq]; exact hx1_ver

#print axioms stage24_pack_of_verified_wire

end CpAlign
end
