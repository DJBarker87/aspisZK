import AspisHonestAcceptedRun
import AspisDigMsgsAlignment
import R0P.EmptyRoots

/-! Step 1a (JOB nonvac): Transition-consistent concrete withdrawal statement `nvStmt d`
(`snapshotFrontier = R0P.emptyRootsNat`, nonzero `pool`/`domain`/`destination` at `nvData`),
concrete model input `nvInput d`, `nv_proof_erase_eq_baseMsgs`, `nv_queries_of_erased`,
and forward model acceptance `nv_model_accepted` at `HonestCausalSchedule.H`.
Pure model module (no `AspisX1` imports). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open AspisRefine
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortStoredDecisionDraftC4 OraclePortStoredExperimentC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open MixedLeafEncoding FoldedLeafCodec
open HonestAcceptedWitnessData HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

def nvPoolBytes : SemanticPublicWire.Bytes32 :=
  ⟨(1 : Fin 256) :: List.replicate 31 0, by simp⟩

def nvDomainBytes : SemanticPublicWire.Bytes32 :=
  ⟨(2 : Fin 256) :: List.replicate 31 0, by simp⟩

def nvDestBytes : SemanticPublicWire.Bytes32 :=
  ⟨(3 : Fin 256) :: List.replicate 31 0, by simp⟩

def nvData : HonestSpend.Data where
  asset := 0
  sk := fun _ => 0
  salt := fun _ => 0
  changeOwner := fun _ => 0
  changeSalt := fun _ => 0
  pool := nvPoolBytes
  domain := nvDomainBytes
  destination := nvDestBytes

def emptyRootsModel (level : Fin 20) (j : Fin 8) : HonestSpend.M31 :=
  (R0P.emptyRootsNat level.castSucc j : HonestSpend.M31)

def nvCommon (d : HonestSpend.Data) : SemanticPublicWire.Common where
  anchor := (HonestSpend.statement d).anchor
  nullifier := (HonestSpend.statement d).nullifier
  assetId := d.asset
  change := HonestSpend.change d
  nextPairIndex := ⟨0, by omega⟩
  snapshotFrontier := emptyRootsModel
  nextRoot := (HonestSpend.statement d).nextRoot
  nextFrontier := fun level =>
    if level.val = 0 then HonestSpend.outputPair d else emptyRootsModel level
  pool := d.pool
  deploymentDomain := d.domain
  destination := some d.destination
  fee_amount := 0
  fee_payout_token_account := fun _ => 0
  delivery_digest := fun _ => 0
  anchor_sequence := 0

def nvWire (d : HonestSpend.Data) : SemanticPublicWire.Wire := .withdrawal (nvCommon d) 1

def nvStmt (d : HonestSpend.Data) : R0P.Public HonestSpend.M31 :=
  SemanticPublicWire.toPublic (nvWire d)

theorem nvStmt_canonical (d : HonestSpend.Data) : PublicOptionShape.canonical (nvStmt d) := by
  simp [PublicOptionShape.canonical, nvStmt, nvWire, SemanticPublicWire.toPublic, nvCommon,
    PublicOptionShape.bindingLengths, PublicOptionShape.feeCanonical,
    d.pool.property, d.domain.property, d.destination.property]

def nvPubBytes (d : HonestSpend.Data) : List SemanticPublicWire.Byte :=
  SemanticPublicWire.encode (nvWire d)

theorem nvParseBytes (d : HonestSpend.Data) :
    SemanticPublicWire.parsePublic (nvPubBytes d) = some (nvStmt d) :=
  SemanticPublicWireRoundTrip.parsePublic_encode (nvWire d) (nvStmt_canonical d)

theorem nvPubBytes_length (d : HonestSpend.Data) : (nvPubBytes d).length = 1600 :=
  SemanticPublicWireRoundTrip.encode_length_canonical (nvWire d) (nvStmt_canonical d)

def nvPublic (d : HonestSpend.Data) : LiteralTranscript.Public :=
  SelectedTranscriptParams.publicStatement (nvPubBytes d) (nvStmt d) (nvParseBytes d)

theorem nvPublic_bytes (d : HonestSpend.Data) : (nvPublic d).pubBytes = nvPubBytes d := rfl
theorem nvPublic_tag (d : HonestSpend.Data) : (nvPublic d).tag = 2 := rfl

section Generic
variable (r0 r1 r2 : State) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (wordV : LiteralTranscript.VWord)

private abbrev gRes : Parsed :=
  HonestStoredRoots.result r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs

private abbrev gSem : SemanticPrefixCodec.Full := HonestStoredRoots.setRoot p r1
private abbrev gOpen : SelectedOpeningData.Payloads := HonestStoredRoots.setFoldedRoot o r2

private abbrev gProof : LiteralByteProtocol.Proof :=
  HonestCausalSchedule.proof (gSem r1 p) r0 word1 word2 wordV
    (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail (gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs)))

private theorem gRes_parse :
    AspisOneTx.parseSummed (gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs).wire =
      some (gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs) :=
  HonestStoredRun.stored_parse ..

private theorem gRes_wire_length :
    (gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs).wire.length = 55815 := by
  change (HonestStoredRun.preCertificate r0 r2 (gSem r1 p)
    (gOpen r2 o).row25 (gOpen r2 o).row26 (gOpen r2 o).row27
    (HonestStoredOpening.inactive (gOpen r2 o)) (HonestStoredOpening.polynomials (gOpen r2 o))
    c1 c2 v s n0 n1 n2 ++ HonestCertificate.certificate pairs).length = 55815
  rw [List.length_append, HonestStoredRun.preCertificate_length, HonestCertificate.certificate_length]

private theorem gProof_erase_eq_baseMsgs_core
    (stored : Bytes) (parsed : Parsed)
    (r0 : State) (p : SemanticPrefixCodec.Full)
    (pairs : Fin 6 → HonestCertificate.Pair)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (wordV : LiteralTranscript.VWord)
    (hwire : parsed.wire = stored)
    (hparse : AspisOneTx.parseSummed stored = some parsed)
    (hlen : stored.length = 55815)
    (hroot : bytes r0 = root0 parsed)
    (hrows : ∀ i : Fin 25, rowBytes parsed i.val = SemanticRecordCodec.encode (p i))
    (hcert : ∀ k : Fin 6, Messages.certificatePayload stored k.val = HonestCertificate.payload pairs k)
    (j : Nat) (hj : j ≠ 33) (hj40 : j < 40) :
    LiteralTranscript.erase (HonestCausalSchedule.proof p r0 word1 word2 wordV
        (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed)) j) =
      LiteralTranscript.erase (Messages.baseMsgs stored parsed j) := by
  have hbounds := Messages.parsed_row_bounds stored parsed hparse
  have hview : Messages.storedView stored parsed = parsed := by
    cases parsed; simp only [Messages.storedView]; congr; exact hwire.symm
  by_cases hj0 : j = 0
  · subst j
    rw [HonestCausalSchedule.proof_zero]
    simp only [Messages.baseMsgs, ite_true, LiteralTranscript.erase]
    congr 1
    apply List.ofFn_injective
    change bytes r0 = bytes (Messages.rootState stored)
    rw [Messages.rootState_bytes stored (by omega), hroot]
    unfold root0
    rw [hwire]
  · by_cases hj25 : j < 25
    · have h33 : j < 33 := by omega
      have hlhs : LiteralTranscript.erase (HonestCausalSchedule.proof p r0 word1 word2 wordV
            (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed)) j) =
          .payload (HonestSemanticReader.rowBytes ⟨j, hj25⟩ (p ⟨j, hj25⟩)) := by
        unfold HonestCausalSchedule.proof
        rw [dite_eq_left hj25]
        exact HonestStoredAlignment.semantic_erasure p r0 word1 word2 ⟨j, hj25⟩ hj0
      rw [hlhs]
      have hrhs : LiteralTranscript.erase (Messages.baseMsgs stored parsed j) =
          .payload (Messages.bounded (rowBytes (Messages.storedView stored parsed) j)) := by
        unfold Messages.baseMsgs
        rw [ite_eq_right hj0, ite_eq_left h33]
        by_cases h2 : j = 2
        · simp only [ite_eq_left h2, LiteralTranscript.erase]
        · by_cases h30 : j = 30
          · simp only [ite_eq_right h2, ite_eq_left h30, LiteralTranscript.erase]
          · simp only [ite_eq_right h2, ite_eq_right h30, LiteralTranscript.erase]
      rw [hrhs]
      congr 1
      apply Subtype.ext
      have hb : (rowBytes (Messages.storedView stored parsed) j).length ≤ SelectedTranscriptParams.D :=
        hbounds j (by omega) h33
      rw [Messages.bounded_exact _ hb, hview, hrows ⟨j, hj25⟩]
      rfl
    · by_cases hj33 : j < 33
      · have hlhs : LiteralTranscript.erase (HonestCausalSchedule.proof p r0 word1 word2 wordV
              (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed)) j) =
            .payload (HonestStoredAlignment.rowTail parsed j) := by
          unfold HonestCausalSchedule.proof
          rw [dite_eq_right hj25]
          have hnotcert : ¬ (34 ≤ j ∧ j < 40) := by omega
          simp only [HonestCertificate.tail, dite_eq_right hnotcert]
          by_cases h30 : j = 30
          · simp only [ite_eq_left h30, LiteralTranscript.erase]
          · simp only [ite_eq_right h30, LiteralTranscript.erase]
        have hrhs : LiteralTranscript.erase (Messages.baseMsgs stored parsed j) =
            .payload (Messages.bounded (rowBytes (Messages.storedView stored parsed) j)) := by
          unfold Messages.baseMsgs
          rw [ite_eq_right hj0, ite_eq_left hj33]
          by_cases h2 : j = 2
          · simp only [ite_eq_left h2, LiteralTranscript.erase]
          · by_cases h30 : j = 30
            · simp only [ite_eq_right h2, ite_eq_left h30, LiteralTranscript.erase]
            · simp only [ite_eq_right h2, ite_eq_right h30, LiteralTranscript.erase]
        rw [hlhs, hrhs, hview]
        rfl
      · have hj34 : 34 ≤ j ∧ j < 40 := by omega
        have hlhs : LiteralTranscript.erase (HonestCausalSchedule.proof p r0 word1 word2 wordV
              (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed)) j) =
            .payload (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed) j) := by
          unfold HonestCausalSchedule.proof
          rw [dite_eq_right hj25, ite_eq_right (by omega : j ≠ 30)]
          rfl
        have hrhs : LiteralTranscript.erase (Messages.baseMsgs stored parsed j) =
            .payload (Messages.bounded (framed (Messages.certificatePayload stored (j - 34)))) := by
          unfold Messages.baseMsgs
          rw [ite_eq_right hj0, ite_eq_right hj33, ite_eq_right hj]
          rfl
        rw [hlhs, hrhs]
        congr 1
        apply Subtype.ext
        simp only [HonestCertificate.tail, dite_eq_left hj34]
        change (AspisRows40.Protocol.finalMessage
            (AspisR33.claimsPayload (pairs ⟨j - 34, by omega⟩).1 (pairs ⟨j - 34, by omega⟩).2)
            (AspisR33.claimsPayload_length ..)).val = _
        rw [HonestCertificate.framed_payload, hcert ⟨j - 34, by omega⟩]
        have hflen : (framed (HonestCertificate.payload pairs ⟨j - 34, by omega⟩)).length ≤
            SelectedTranscriptParams.D := by
          rw [Messages.framed_length, HonestCertificate.payload, AspisR33.claimsPayload_length]
          change 4 + 64 ≤ 3717
          omega
        rw [Messages.bounded_exact _ hflen]
        rfl

private theorem gAligned_33_core
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (oracle : Bytes → State) (stored : Bytes) (parsed : Parsed)
    (r0 : State) (p : SemanticPrefixCodec.Full)
    (pairs : Fin 6 → HonestCertificate.Pair)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (wordV : LiteralTranscript.VWord)
    (pub : LiteralTranscript.Public) (decoded : R0P.Public SemanticPublicWire.M31)
    (htag : pub.tag = 2) (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded)
    (n : Nat) (hn : n = 33)
    (bounds : ∀ i, 0 < i → i < 33 → (rowBytes parsed i).length ≤ SelectedTranscriptParams.D)
    (root : bytes r0 = root0 parsed) (tag : parsed.wire[8]? = some 2)
    (rows : ∀ i : Fin 25, rowBytes parsed i.val = SemanticRecordCodec.encode (p i)) :
    Aligned parsed (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored oracle pub
        (HonestCausalSchedule.proof p r0 word1 word2 wordV
          (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed))) n)) := by
  let rest := HonestStoredAlignment.rowTail parsed
  let pf := HonestCausalSchedule.proof p r0 word1 word2 wordV (HonestCertificate.tail pairs rest)
  generalize hP : AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored oracle pub pf n = P
  have hs := AspisR33.transcript_statement (AspisR33.protocolR33 D E) stored oracle pub pf n
  rw [hP] at hs
  have hl := AspisR33.transcript_length (AspisR33.protocolR33 D E) stored oracle pub pf n
  rw [hP] at hl
  have entries (i : Nat) (hi : i < 33) : ∃ c, P.rounds[i]? = some (pf i, c) := by
    have he := transcript_entry (AspisR33.protocolR33 D E) stored oracle pub pf n i (by omega)
    dsimp only at he
    rw [hP, AspisR33.message_off33 D E stored pf i _ (by omega)] at he
    exact ⟨_, he⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change P.statement.tag = parsed.wire[8]?.getD 0
    rw [hs, tag]
    exact htag
  · change ∃ d', SemanticPublicWire.parsePublic P.statement.pubBytes = some d'
    rw [hs]
    exact ⟨decoded, hpub⟩
  · simpa only [LiteralTranscript.erasePrefix, List.length_map] using hl.trans hn
  · obtain ⟨c, he⟩ := entries 0 (by omega)
    rw [show pf 0 = .initial r0 word1 from proof_zero ..] at he
    refine ⟨r0, c, ?_, root⟩
    simp only [LiteralTranscript.erasePrefix, List.getElem?_map, he, Option.map_some, LiteralTranscript.erase]
  · intro i lo hi
    obtain ⟨c, he⟩ := entries i hi
    by_cases h25 : i < 25
    · have hm := HonestStoredAlignment.semantic_erasure p r0 word1 word2 ⟨i, h25⟩ (by exact Nat.ne_of_gt lo)
      have hb := rows ⟨i, h25⟩
      refine ⟨HonestSemanticReader.rowBytes ⟨i, h25⟩ (p ⟨i, h25⟩), c, ?_, hb.symm⟩
      simp only [LiteralTranscript.erasePrefix, List.getElem?_map, he, Option.map_some,
        pf, HonestCausalSchedule.proof, dite_eq_left h25, hm]
    · have hb : (rowBytes parsed i).length ≤ SelectedTranscriptParams.D := bounds i lo hi
      have hm : (rest i).val = rowBytes parsed i := Messages.bounded_exact _ hb
      refine ⟨rest i, c, ?_, hm⟩
      simp only [LiteralTranscript.erasePrefix, List.getElem?_map, he, Option.map_some,
        pf, HonestCausalSchedule.proof, dite_eq_right h25]
      simp only [HonestCertificate.tail, dite_eq_right (by omega : ¬ (34 ≤ i ∧ i < 40))]
      split <;> rfl

private theorem gProof_erase_eq_baseMsgs (j : Nat) (hj : j ≠ 33) (hj40 : j < 40) :
    LiteralTranscript.erase (gProof r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV j) =
      LiteralTranscript.erase (Messages.baseMsgs
        (gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs).wire
        (gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs) j) :=
  gProof_erase_eq_baseMsgs_core _ _ r0 (gSem r1 p) pairs word1 word2 wordV rfl
    (gRes_parse r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs)
    (gRes_wire_length r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs)
    (HonestStoredAlignment.physical r0 r2 (gSem r1 p)
      (gOpen r2 o).row25 (gOpen r2 o).row26 (gOpen r2 o).row27
      (HonestStoredOpening.inactive (gOpen r2 o)) (HonestStoredOpening.polynomials (gOpen r2 o))
      c1 c2 v s n0 n1 n2 pairs).1.symm
    (HonestStoredAlignment.semantic_row r0 r2 (gSem r1 p)
      (gOpen r2 o).row25 (gOpen r2 o).row26 (gOpen r2 o).row27
      (HonestStoredOpening.inactive (gOpen r2 o)) (HonestStoredOpening.polynomials (gOpen r2 o))
      c1 c2 v s n0 n1 n2 pairs)
    (fun k => HonestCertificate.read pairs _ (HonestStoredRun.preCertificate_length ..) k)
    j hj hj40

private theorem gAligned_33
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (decoded : R0P.Public SemanticPublicWire.M31)
    (htag : pub.tag = 2) (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded) :
    let res := gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs
    let pf := gProof r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
    Aligned res (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) res.wire H pub pf 33)) :=
  gAligned_33_core D E H _ _ r0 (gSem r1 p) pairs word1 word2 wordV pub decoded htag hpub 33 rfl
    (Messages.parsed_row_bounds _ _ (gRes_parse r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs))
    (HonestStoredAlignment.physical r0 r2 (gSem r1 p)
      (gOpen r2 o).row25 (gOpen r2 o).row26 (gOpen r2 o).row27
      (HonestStoredOpening.inactive (gOpen r2 o)) (HonestStoredOpening.polynomials (gOpen r2 o))
      c1 c2 v s n0 n1 n2 pairs).1.symm
    (HonestStoredAlignment.physical r0 r2 (gSem r1 p)
      (gOpen r2 o).row25 (gOpen r2 o).row26 (gOpen r2 o).row27
      (HonestStoredOpening.inactive (gOpen r2 o)) (HonestStoredOpening.polynomials (gOpen r2 o))
      c1 c2 v s n0 n1 n2 pairs).2
    (HonestStoredAlignment.semantic_row r0 r2 (gSem r1 p)
      (gOpen r2 o).row25 (gOpen r2 o).row26 (gOpen r2 o).row27
      (HonestStoredOpening.inactive (gOpen r2 o)) (HonestStoredOpening.polynomials (gOpen r2 o))
      c1 c2 v s n0 n1 n2 pairs)

private theorem gParseReachedS
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (decoded : R0P.Public SemanticPublicWire.M31)
    (htag : pub.tag = 2) (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded) :
    let res := gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs
    let pf := gProof r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
    AspisOneTx.parseReachedS res.wire (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) res.wire H pub pf 40)) = some res := by
  dsimp only
  let res := gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs
  let pf := gProof r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
  have hp : AspisOneTx.parseSummed res.wire = some res :=
    gRes_parse r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs
  have ha : Aligned res (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) res.wire H pub pf 40))) := by
    rw [show AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) res.wire H pub pf 40)) =
      LiteralTranscript.erasePrefix
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) res.wire H pub pf 33) from
          HonestStoredAlignment.erased_take (AspisR33.protocolR33 D E) res.wire H pub pf 33 7]
    exact gAligned_33 r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV D E pub decoded htag hpub
  have hc : AspisOneTx.AlignedCert res (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) res.wire H pub pf 40)) :=
    HonestCertificate.aligned D E _ (HonestStoredRun.preCertificate_length ..)
      pub (gSem r1 p) r0 word1 word2 wordV pairs (HonestStoredAlignment.rowTail res) _
  rw [AspisOneTx.parseReachedS, hp]
  exact ite_eq_left (And.intro ha hc)

private theorem gQueries_of_erased
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) :
    let res := gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs
    let pf := gProof r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
    let tr := LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) res.wire H pub pf 40)
    queries (AspisOneTx.take33 tr) = some HonestMergedOrder.queries := by
  dsimp only
  let res := gRes r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs
  apply HonestAuthenticatedReadRun.queries_of_entry _ _ (challenge pub 31)
    (HonestQueryScan.queryPrefix 22)
  · exact HonestRestoredOpening.erased_entry D E res.wire pub (gSem r1 p) r0
      word1 word2 wordV pairs res 31 (by omega) (by omega)
  · exact query_value ⟨pub, []⟩ (HonestStoredAlignment.rowTail res 31)
  · exact HonestQueryDecode.decode_chosen

private theorem gSourceInput
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (r0 : State) (pub : LiteralTranscript.Public) (decoded : R0P.Public SemanticPublicWire.M31)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded)
    (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (q : Fin 22 → Fin 262144)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (wordV : LiteralTranscript.VWord) :
    ∃ i, input (HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs) q
        (HonestRestoredInput.erased D E r0 pub p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV) = some i ∧
      i.data = HonestRestoredMatching.data r0 p o c1 c2 v s n0 n1 n2 pairs q ∧
      D0InstanceAdmission.Fields
        (HonestRestoredInput.erased D E r0 pub p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV) i := by
  apply HonestInputAssembly.input_of_fields
  · apply HonestInputAssembly.fields_query _ decoded
      (HonestRestoredMatching.data r0 p o c1 c2 v s n0 n1 n2 pairs q)
      (HonestStoredAlignment.rowTail (HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs) 31)
      (HonestStoredAlignment.rowTail (HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs) 32)
      (HonestQueryScan.queryPrefix 22) queryChallenge 0 0
    · rw [HonestInputAssembly.statement]; exact hpub
    · have he := HonestRestoredOpening.erased_entry D E
        (HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs).wire pub p r0
        word1 word2 wordV pairs
        (HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs) 31 (by omega) (by omega)
      simpa only [challenge, Nat.reduceEqDiff, ite_false, ite_true] using he
    · exact query_value ⟨pub, []⟩
        (HonestStoredAlignment.rowTail (HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs) 31)
    · have he := HonestRestoredOpening.erased_entry D E
        (HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs).wire pub p r0
        word1 word2 wordV pairs
        (HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs) 32 (by omega) (by omega)
      simpa only [challenge, Nat.reduceEqDiff, ite_false, ite_true] using he
  · exact HonestRestoredMatching.matching_read D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q
      word1 word2 wordV

private theorem gDerivedReadRun
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (decoded : R0P.Public SemanticPublicWire.M31)
    (htag : pub.tag = 2) (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded) :
    let root := HonestFrozenRoots.roots H c1 c2 v s
    let sem := HonestStoredRoots.setRoot p (root 1)
    let opening := HonestStoredRoots.setFoldedRoot o (root 2)
    ∃ (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256),
      let res := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
      let P := HonestRestoredOpening.run D E (root 0) pub sem opening c1 c2 v s n0 n1 n2 pairs
        word1 word2 wordV
      let tr := LiteralTranscript.erasePrefix P
      AspisOneTx.parseReachedS res.wire tr = some res ∧
      queries (AspisOneTx.take33 tr) = some HonestMergedOrder.queries ∧
      (eval H (AspisOneTx.verifyMergedAll res HonestMergedOrder.queries)).2 = true ∧
      ∃ i, input res HonestMergedOrder.queries (AspisOneTx.take33 tr) = some i ∧
        i.data = HonestRestoredMatching.data (root 0) sem opening c1 c2 v s n0 n1 n2 pairs HonestMergedOrder.queries ∧
        D0InstanceAdmission.Fields (AspisOneTx.take33 tr) i ∧
        P.rounds[33]? = some (AspisR33.claimsMessage (i.data.p1.eval i.data.alpha1)
          (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data HonestMergedOrder.queries)),
          challenge pub 33) := by
  dsimp only
  let root := HonestFrozenRoots.roots H c1 c2 v s
  obtain ⟨n0, n1, n2, _, _, hall'⟩ := HonestFrozenRoots.authenticated H p o c1 c2 v s pairs
  let res := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
  let sem := HonestStoredRoots.setRoot p (root 1)
  let opening := HonestStoredRoots.setFoldedRoot o (root 2)
  let P := HonestRestoredOpening.run D E (root 0) pub sem opening c1 c2 v s n0 n1 n2 pairs
    word1 word2 wordV
  let tr := LiteralTranscript.erasePrefix P
  have hparse : AspisOneTx.parseReachedS res.wire tr = some res :=
    gParseReachedS (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
      D E pub decoded htag hpub
  have hq : queries (AspisOneTx.take33 tr) = some HonestMergedOrder.queries :=
    gQueries_of_erased (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
      D E pub
  obtain ⟨i, hi, hd, hf⟩ := gSourceInput D E (root 0) pub decoded hpub sem opening
    c1 c2 v s n0 n1 n2 pairs HonestMergedOrder.queries word1 word2 wordV
  have hr : AspisR33.read33 res.wire P = some (i.data.p1.eval i.data.alpha1,
      AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
        (QueryResidualBridge.values i.data HonestMergedOrder.queries)) :=
    AspisR33.read33Bytes_of_input res.wire tr res HonestMergedOrder.queries i hparse hq hi
  have hpref := (AspisR33.read33_end (AspisR33.protocolR33 D E) res.wire H pub
    (proof sem (root 0) word1 word2 wordV (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail res)))).symm.trans hr
  have he := entry D E res.wire pub sem (root 0) word1 word2 wordV
    (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail res)) 40 33 (by omega) (by omega)
  rw [message, AspisR33.message_33, AspisR33.derived33_success _ _ _ _ hpref] at he
  exact ⟨n0, n1, n2, hparse, hq, hall', i, hi, hd, hf, he⟩

end Generic

abbrev nvStored (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) : Parsed :=
  HonestAcceptedWitnessData.stored d n0 n1 n2

def nvProof (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    LiteralByteProtocol.Proof := fun j =>
  if j < 40 then HonestAcceptedWitnessData.proof d n0 n1 n2 j
  else Messages.baseMsgs (nvStored d n0 n1 n2).wire (nvStored d n0 n1 n2) j

def nvInput (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) : Input :=
  ⟨nvPublic d, nvProof d n0 n1 n2, (nvStored d n0 n1 n2).wire⟩

theorem nv_parseSummed (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    AspisOneTx.parseSummed (nvStored d n0 n1 n2).wire = some (nvStored d n0 n1 n2) :=
  gRes_parse ..

theorem nv_wire_length (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    (nvStored d n0 n1 n2).wire.length = 55815 :=
  gRes_wire_length ..

theorem nv_transcript_pr_eq_of_lt
    (D : LiteralByteProtocol.Decoder) (stored : Bytes) (oracle : Bytes → State)
    (pub : LiteralTranscript.Public) (a b : LiteralByteProtocol.Proof) (n : Nat)
    (h : ∀ k, k < n → a k = b k) :
    AspisR33.transcriptR33 (AspisR33.pr D) stored oracle pub a n =
      AspisR33.transcriptR33 (AspisR33.pr D) stored oracle pub b n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have ihm := ih (fun k hk => h k (by omega))
    have hm : a m = b m := h m (by omega)
    simp only [AspisR33.transcriptR33]
    rw [ihm]
    have hmsg : (AspisR33.pr D).msg stored a m
          (AspisR33.transcriptR33 (AspisR33.pr D) stored oracle pub b m) =
        (AspisR33.pr D).msg stored b m
          (AspisR33.transcriptR33 (AspisR33.pr D) stored oracle pub b m) := by
      by_cases hm33 : m = 33
      · simp only [AspisR33.pr, AspisR33.protocolR33, ite_eq_left hm33]
      · simp only [AspisR33.pr, AspisR33.protocolR33, ite_eq_right hm33, hm]
    rw [hmsg]

theorem nv_proof_erase_eq_baseMsgs (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (j : Nat) (hj : j ≠ 33) :
    LiteralTranscript.erase (nvProof d n0 n1 n2 j) =
      LiteralTranscript.erase (Messages.baseMsgs (nvStored d n0 n1 n2).wire (nvStored d n0 n1 n2) j) := by
  by_cases hj40 : j < 40
  · simp only [nvProof, ite_eq_left hj40]
    exact gProof_erase_eq_baseMsgs (roots d 0) (roots d 1) (roots d 2)
      (HonestSemanticTerminal.payloads d 0)
      (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
      (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d)
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d)
      (HonestRestoredFoldChecks.wV d) j hj hj40
  · simp only [nvProof, ite_eq_right hj40]

theorem nv_queries_of_erased (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.pr D) (nvStored d n0 n1 n2).wire H (nvPublic d)
        (HonestAcceptedWitnessData.proof d n0 n1 n2) 40))) = some HonestMergedOrder.queries :=
  gQueries_of_erased (roots d 0) (roots d 1) (roots d 2)
    (HonestSemanticTerminal.payloads d 0)
    (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d)
    (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d)
    (HonestRestoredFoldChecks.wV d) D (AspisRows40.Protocol.protocol D).extract (nvPublic d)

/-- Forward model acceptance for the transition-consistent withdrawal `nvInput d`. -/
theorem nv_model_accepted (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data) :
    ∃ (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256),
      Transport.ModelAccepts D H (nvInput d n0 n1 n2) := by
  let E := (AspisRows40.Protocol.protocol D).extract
  obtain ⟨n0, n1, n2, hparse, hq, hall', i, hi, hd, hfields, h33⟩ :=
    gDerivedReadRun (HonestSemanticTerminal.payloads d 0)
      (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
      (c1 d) (c2 d) (folded d) salts (HonestFinalPairs.pairs d)
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d)
      (HonestRestoredFoldChecks.wV d) D E (nvPublic d) (nvStmt d)
      (nvPublic_tag d) (nvParseBytes d)
  let p := nvStored d n0 n1 n2
  let pf := HonestAcceptedWitnessData.proof d n0 n1 n2
  let P := AspisR33.transcriptR33 (AspisR33.pr D) p.wire H (nvPublic d) pf 40
  let tr := LiteralTranscript.erasePrefix P
  let rs := typedRows p HonestMergedOrder.queries tr
  have hmatch : LiteralMatchingData.read (rs.take 33) = some i.data := by
    rw [show rs.take 33 = typedRows p HonestMergedOrder.queries (AspisOneTx.take33 tr) from
      HonestDecisionAssembly.typed_take p HonestMergedOrder.queries tr 33]
    exact (input_fields p HonestMergedOrder.queries (AspisOneTx.take33 tr) i hi).2
  have he32 := HonestRestoredOpening.erased_entry D E p.wire (nvPublic d)
    (semantic d) (roots d 0)
    (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d)
    (HonestRestoredFoldChecks.wV d) (HonestFinalPairs.pairs d) p 32 (by omega) (by omega)
  have hrho : i.rho = 0 := HonestDecisionAssembly.fields_rho_zero _ i hfields _ 0 he32
  have hboundary : AspisOneTx.Boundaries i.data :=
    hd.symm ▸ HonestWitnessEquations.boundaries d n0 n1 n2
  have hsemantic : R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data := by
    rw [hd, HonestDecisionAssembly.typed_take]
    change R3SemanticRemainingJoins.EquationEndpoint i.decoded
      (HonestRestoredMatching.rows D E (roots d 0) (nvPublic d) (semantic d) (opening d)
        (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d)
        HonestMergedOrder.queries (HonestRestoredFoldChecks.w1 d)
        (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)) _
    rw [HonestAcceptedWitnessData.semantic_eq, HonestAcceptedWitnessData.opening_eq]
    exact HonestSemanticEquations.restored D E d (roots d 2) (roots d 1)
      (roots d 0) (nvPublic d) (c1 d) (c2 d) (folded d) salts n0 n1 n2
      (HonestFinalPairs.pairs d) HonestMergedOrder.queries
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d)
      (HonestRestoredFoldChecks.wV d) i.decoded
  have hfirst : AspisAcceptance.FirstBatch LiteralOpeningView.eK 0 i.data HonestMergedOrder.queries :=
    hd.symm ▸ HonestWitnessEquations.first_batch d n0 n1 n2 0
  have hfinal : AspisAcceptance.FinalCheck LiteralOpeningView.eK (HonestFinalPairs.rounds d)
      (i.data.p1.eval i.data.alpha1)
      (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0
        (QueryResidualBridge.values i.data HonestMergedOrder.queries))
      0 0 i.data HonestMergedOrder.queries :=
    hd.symm ▸ HonestWitnessEquations.final_check d n0 n1 n2
  have h33typed := HonestDecisionAssembly.typed_claims_entry p HonestMergedOrder.queries P _ _ _ h33
  have hz : SelectedChallengeMap.rhoOf (0 : AspisWideTower.WideExact) = 0 := rfl
  simp only [hrho, hz] at h33typed
  have hcert (j : Fin 6) : ∃ mb, rs[34 + j.val]? =
      some (mb, ((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact), 0)) ∧
      AspisOneTx.decodePairS mb = some (HonestFinalPairs.pairs d j) :=
    HonestFinalPartAssembly.certificate_entry D E p.wire (nvPublic d) (semantic d) (roots d 0)
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d)
      (HonestRestoredFoldChecks.wV d) (HonestFinalPairs.pairs d)
      (HonestStoredAlignment.rowTail p) p HonestMergedOrder.queries j
  have hpart := HonestFinalPartAssembly.of_pairs d rs i.data HonestMergedOrder.queries
    (i.data.p1.eval i.data.alpha1)
    (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0
      (QueryResidualBridge.values i.data HonestMergedOrder.queries))
    h33typed rfl rfl hcert hfinal
  have hverify : AspisR33.verifySR33 rs i = true := by
    apply HonestVerifyAssembly.verify rs i hmatch hboundary hsemantic
    intro q hdecode
    have hsame : q = HonestMergedOrder.queries := Option.some.inj
      (hdecode.symm.trans ((HonestDecisionAssembly.fields_queries _ i hfields).symm.trans hq))
    subst q
    simp only [hrho, hz]
    exact ⟨hfirst, hpart⟩
  have haligned := (AspisOneTx.parsedS p.wire tr p hparse).2.2.1
  have hguard : OraclePortAdmission.Guard (AspisOneTx.take33 tr) := by
    refine ⟨?_, HonestDecisionAssembly.aligned_schedule p _ haligned, i, hfields⟩
    change P.statement.tag = 2
    rw [AspisR33.transcript_statement]
    rfl
  have hlen : tr.rounds.length = 40 := by
    simp only [tr, LiteralTranscript.erasePrefix, List.length_map, P, AspisR33.transcript_length]
  have htr_eq : AspisR33.transcriptR33 (AspisR33.pr D) p.wire H (nvPublic d) (nvProof d n0 n1 n2) 40 = P :=
    nv_transcript_pr_eq_of_lt D p.wire H (nvPublic d) (nvProof d n0 n1 n2) pf 40
      (fun k hk => by simp only [nvProof, ite_eq_left hk]; rfl)
  have hdecision : (eval H (AspisR33.dV_aspisR33 p.wire tr
      (LiteralTranscript.erase (nvProof d n0 n1 n2 40)))).2 = true :=
    HonestDecisionAssembly.forward H p.wire tr _ p HonestMergedOrder.queries i
      hguard hlen hparse hq hall' hi hverify
  refine ⟨n0, n1, n2, ?_⟩
  unfold Transport.ModelAccepts AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  change (eval H (AspisR33.dV_aspisR33 p.wire
    (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) p.wire H (nvPublic d) (nvProof d n0 n1 n2) 40))
    (LiteralTranscript.erase (nvProof d n0 n1 n2 40)))).2 = true
  rw [htr_eq]
  exact hdecision

#check @nv_model_accepted
#check @nv_proof_erase_eq_baseMsgs
#check @nv_queries_of_erased
#print axioms nv_model_accepted
#print axioms nv_proof_erase_eq_baseMsgs
end AspisBlitzRustNV
end
