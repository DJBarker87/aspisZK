import PlatformWord
import CpAlignStage24Pub
import CpAlignModelBytes
import CpVerifMain

/-!
# CpAlign Stage 24Pre: Discharging All 5 Preconditions of `CpVerif.model_accepted_implies_client_self_verify_ok` (`CpAlignStage24Pre`)

Bridges the zero-padded G32 accepted wire `p.wire` (from `CpAlignModelOpen.ModelOpenAligned` and
`CpAlignModelBytes`) and compiled public statement (`CpAlignStage24Pub`) to `CpVerif`'s Liveness Half
(`CpVerif.model_accepted_implies_client_self_verify_ok`), obtaining:

  `ProverAspis.verifier.candidate.one_tx.verify_unobserved HostSha256 pubPA (wireSliceOfBytes p.wire hlen) () = ok (.Ok ())`

for BOTH Private Transfer and Withdrawal, with ZERO new assumptions:
1. **`oldNode_eq_ks23`** / **`modelAccepts_iff_accepts`**: proves `AspisRR.RoundKS14.oldNode = AspisRR.RoundKS23.node`,
   hence `ModelAccepts D H i ↔ Accepts D H i`.
2. **`modelAccepts_baseMsgs_of_accepts`**: from ANY `Accepts D H ⟨pub, pf, stored⟩`, extracts `p` with
   `AspisOneTx.parseSummed stored = some p`, equates the 40-round erased transcript of `pf` with
   `Messages.baseMsgs stored p` (and `Messages.transcript D X pub stored p H 40`), and proves
   `ModelAccepts D H ⟨pub, Messages.baseMsgs stored p, stored⟩`.
3. **`wireSliceOfBytes`**: canonical `Slice U8` realization of `p.wire` with `codecModelBytes (wireSliceOfBytes p.wire hlen) = p.wire`.
4. **`not_circlePointsCoincideAt_of_notEqCirc`**: discharges `¬ CirclePointsCoincideAt H (trPublic pubPA) source.2`
   directly from `al.notEqCirc` (`¬ RefusedEqualCirclePoints (Pf 27)`) via `public_transcript_value`,
   `begin_success`, `semantic_rounds_success`, `circle_row_value`, `circle_success`, `recordBlock_fold`,
   and `recordChallenge_causal`.
5. **`stage24_client_self_verify_ok_of_aligned`**, **`stage24_client_self_verify_ok_transfer`**, and
   **`stage24_client_self_verify_ok_withdrawal`**: discharges all 5 preconditions of
   `CpVerif.model_accepted_implies_client_self_verify_ok` and returns both
   `verify_unobserved HostSha256 pubPA (wireSliceOfBytes p.wire hlen) () = ok (.Ok ())` and the 688-byte
   afterstate prefix `encode_pool_v1_pair_verified_afterstate_v1 ... = ok (.Ok pre)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 hiding childIndex
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisRefine AspisRefine.CompleteV2 AspisRefine.CompleteV2Row8 AspisRefine.G37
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
open AspisRefine.SemanticTranscript AspisRefine.Messages AspisRefine.CircleMap
open AspisBlitzRustConvW4 AspisBlitzRustConvW5 AspisBlitzRustConvW6 AspisBlitzRustConvW15
open AspisAcceptance
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.ComposeArithmetic27P PTOP.AspisPrivacyCertificate50P
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpLink.VerifyBridge CpTrace CpVerif CpVerif.Reverse

attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp prefixOf
  Compile.unissuedPublic CompileB.sourceTerminal NonVacuityW12.honestTrace baseRuleCausal
  pairsOf natVec uvecg merkleN0 merkleN1 merkleN2

/-! ## 1. `oldNode = RoundKS23.node` and `ModelAccepts ↔ Accepts` -/

private theorem bytes_len32 (s : State) : (bytes s).length = 32 := by
  unfold bytes; exact List.length_ofFn

private theorem bytes_get32 (s : State) (k : Nat) (hk : k < 32) :
    (bytes s)[k]'(by rw [bytes_len32]; exact hk) = s ⟨k, hk⟩ := by
  unfold bytes; exact List.getElem_ofFn _

/-- The binary Merkle internal node layout `oldNode` (`BinMerkle32Path.nodeInput`) is identical
byte-for-byte to `AspisRR.RoundKS23.node` (`[0x12] ++ bytes (c 0) ++ [0xFF] ++ bytes (c 1)`). -/
theorem oldNode_eq_ks23 : AspisRR.RoundKS14.oldNode = AspisRR.RoundKS23.node := by
  funext c
  have hlenL : (AspisRR.RoundKS14.oldNode c).length = 66 := BinMerkle32Path.nodeInput_length c
  have hlenR : (AspisRR.RoundKS23.node c).length = 66 := by
    simp only [AspisRR.RoundKS23.node, AspisRR.RoundKS9.nodeC, List.length_append,
      List.length_singleton, bytes_len32]
  apply List.ext_getElem (hlenL.trans hlenR.symm)
  intro i hi1 hi2
  have hi : i < 66 := hlenL ▸ hi1
  change (BinMerkle32Path.nodeInput c)[i]'hi1 =
    (([0x12] ++ bytes (c 0)) ++ [0xFF] ++ bytes (c 1))[i]'hi2
  cases i with
  | zero =>
    unfold BinMerkle32Path.nodeInput
    rw [List.getElem_cons_zero]
    rw [List.getElem_append_left (by simp [bytes_len32])]
    rw [List.getElem_append_left (by simp [bytes_len32])]
    rw [List.getElem_append_left (by decide)]
    rfl
  | succ j =>
    have hj65 : j < 65 := by omega
    have hL : (BinMerkle32Path.nodeInput c)[j + 1]'hi1 = BinMerkle32Path.childByte c ⟨j, hj65⟩ := by
      simp only [BinMerkle32Path.nodeInput, BinMerkle32Path.nodeBytes, List.getElem_cons_succ, List.getElem_ofFn]
    rw [hL]
    unfold BinMerkle32Path.childByte
    by_cases h32 : j = 32
    · subst h32
      simp only [↓reduceIte]
      rw [List.getElem_append_left (by simp [bytes_len32])]
      rw [List.getElem_append_right (by simp [bytes_len32])]
      simp [bytes_len32]
    · by_cases hlt : j < 32
      · simp only [h32, hlt, ↓reduceIte]
        rw [List.getElem_append_left (by simp [bytes_len32]; omega)]
        rw [List.getElem_append_left (by simp [bytes_len32]; omega)]
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_singleton, Nat.add_sub_cancel]
        exact (bytes_get32 (c 0) j hlt).symm
      · have hjgt : 32 < j := by omega
        have hj33 : j - 33 < 32 := by omega
        simp only [h32, hlt, ↓reduceIte]
        rw [List.getElem_append_right (by simp [bytes_len32]; omega)]
        have hsub : j + 1 - (([0x12] ++ bytes (c 0)) ++ [0xFF]).length = j - 33 := by
          simp only [List.length_append, List.length_singleton, bytes_len32]; omega
        have hR : (bytes (c 1))[j + 1 - (([0x12] ++ bytes (c 0)) ++ [0xFF]).length]'(by simp [bytes_len32]; omega) =
            (bytes (c 1))[j - 33]'(by rw [bytes_len32]; exact hj33) := by
          congr 1
        rw [hR]
        exact (bytes_get32 (c 1) (j - 33) hj33).symm

theorem modelAccepts_iff_accepts (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (i : OraclePortStoredExperimentC4.Input) :
    AspisRefine.Transport.ModelAccepts D H i ↔ Accepts D H i := by
  rw [← AspisRefine.CompleteV2.acceptsAt_old D H i, oldNode_eq_ks23]

/-! ## 2. Re-indexing an Accepted Proof to `Messages.baseMsgs` -/

private theorem state_eq_of_bytes_eq {s1 s2 : State} (h : bytes s1 = bytes s2) : s1 = s2 := by
  funext j
  have h1 := bytes_get32 s1 j.val j.isLt
  have h2 := bytes_get32 s2 j.val j.isLt
  rw [← h1, ← h2]
  simp only [h]

private theorem transcriptR33_rounds_len (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n).rounds.length = n := by
  induction n with
  | zero => unfold AspisR33.transcriptR33; rfl
  | succ n ih =>
    rw [AspisR33.transcriptR33.eq_def]
    simp only [FS.Prefix.ext, List.length_append, List.length_singleton, ih]

private theorem transcriptR33_getElem_lt (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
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
    · rw [List.getElem?_append_left (by rw [transcriptR33_rounds_len]; exact hlt)]
      exact ih hlt
    · have heq : i = n := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [transcriptR33_rounds_len])]
      simp [transcriptR33_rounds_len]

private theorem erasePrefix_rounds_getElem (P : LiteralTranscript.Prefix) (i : Nat) :
    (LiteralTranscript.erasePrefix P).rounds[i]? =
      (P.rounds[i]?).map (fun r => (LiteralTranscript.erase r.1, r.2)) := by
  simp [LiteralTranscript.erasePrefix, List.getElem?_map]

private theorem pr_transcript_eq_baseMsgs_of_aligned
    (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (p : Parsed)
    (hp : AspisOneTx.parseSummed stored = some p)
    (hwire : p.wire = stored)
    (hal : Aligned p (AspisOneTx.take33 (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 40))))
    (hcert : AspisOneTx.AlignedCert p (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 40)))
    (n : Nat) (hn : n ≤ 40) :
    LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n) =
    LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub (Messages.baseMsgs stored p) n) := by
  have hb := Messages.parsed_row_bounds stored p hp
  have hE : LiteralByteProtocol.Extractor := fun _ _ => none
  have hs_len : stored.length = 55815 := by
    have hacc := (AspisOneTx.parseSummed_header stored p hp).1
    exact ((AspisOneTx.acceptsSummed_iff stored).mp hacc).1
  have hmsg_eq : ∀ i, i < 40 → i ≠ 33 →
      LiteralTranscript.erase (pf i) = LiteralTranscript.erase (Messages.baseMsgs stored p i) := by
    intro i hi hne33
    have h40 := transcriptR33_getElem_lt D stored H pub pf 40 i hi
    have h40e := erasePrefix_rounds_getElem (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 40) i
    rw [h40, Option.map_some] at h40e
    have hpr_i : (AspisR33.pr D).msg stored pf i (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf i) = pf i := by
      simp [AspisR33.pr, AspisR33.protocolR33, hne33]
    rw [hpr_i] at h40e
    by_cases h0 : i = 0
    · subst h0
      obtain ⟨r, c, hr0, hbytes⟩ := hal.2.2.2.1
      simp only [AspisOneTx.take33, List.getElem?_take, ite_eq_left (by decide : 0 < 33)] at hr0
      rw [h40e] at hr0
      have he := (Prod.mk.inj (Option.some.inj hr0)).1
      rw [he]
      have hroot_eq : r = rootState stored := by
        apply state_eq_of_bytes_eq
        rw [hbytes]
        unfold root0 rootState
        rw [hwire]
        apply List.ext_getElem
        · simp only [slice, List.length_take, List.length_drop, bytes_len32, hs_len]; omega
        · intro k hk1 hk2
          have hk32 : k < 32 := by rw [bytes_len32] at hk2; exact hk2
          rw [bytes_get32 _ k hk32]
          simp only [slice, List.getElem_take, List.getElem_drop]
          rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop, hs_len]; omega),
            Option.getD_some, List.getElem_take, List.getElem_drop]
      rw [hroot_eq]
      rfl
    · by_cases hlt33 : i < 33
      · obtain ⟨b, c, hri, hbval⟩ := hal.2.2.2.2 i (Nat.pos_of_ne_zero h0) hlt33
        simp only [AspisOneTx.take33, List.getElem?_take, ite_eq_left hlt33] at hri
        rw [h40e] at hri
        have he := (Prod.mk.inj (Option.some.inj hri)).1
        rw [he]
        have hbase := Messages.early_bytes D hE pub stored p H hb i (Nat.pos_of_ne_zero h0) hlt33
        rw [Messages.msgsOf_off33 D hE pub stored p H i hne33] at hbase
        rw [hbase]
        congr 1
        apply Subtype.ext
        rw [hbval]
        show rowBytes p i = rowBytes (storedView stored p) i
        cases p; simp only [storedView] at hwire ⊢; subst hwire; rfl
      · have hge34 : 34 ≤ i := by omega
        obtain ⟨b, c, hri, hbval⟩ := hcert (i - 34) (by omega)
        have hidx34 : 34 + (i - 34) = i := by omega
        rw [hidx34] at hri
        rw [h40e] at hri
        have he := (Prod.mk.inj (Option.some.inj hri)).1
        rw [he]
        have hbase := Messages.certificate_bytes D hE pub stored p H (i - 34)
        rw [hidx34, Messages.msgsOf_off33 D hE pub stored p H i hne33] at hbase
        rw [hbase]
        congr 1
        apply Subtype.ext
        rw [hbval, hwire]
        rfl
  induction n with
  | zero => unfold AspisR33.transcriptR33; rfl
  | succ k ih =>
    have hk : k < 40 := by omega
    have ihk := ih (by omega)
    have hm : LiteralTranscript.erase ((AspisR33.pr D).msg stored pf k
        (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf k)) =
      LiteralTranscript.erase ((AspisR33.pr D).msg stored (Messages.baseMsgs stored p) k
        (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub (Messages.baseMsgs stored p) k)) := by
      by_cases h33 : k = 33
      · subst h33
        have h33_eq (pf' : LiteralByteProtocol.Proof) :
            (AspisR33.pr D).msg stored pf' 33
              (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf' 33) =
            match AspisR33.read33Bytes stored
                (LiteralTranscript.erasePrefix
                  (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf' 33)) with
            | some (a, b) => AspisR33.claimsMessage a b
            | none => AspisR33.claimsMessage 0 0 := rfl
        rw [h33_eq pf, h33_eq (Messages.baseMsgs stored p), ihk]
      · simp only [AspisR33.pr, AspisR33.protocolR33, ite_eq_right h33]
        exact hmsg_eq k hk h33
    have hs : LiteralByteSampler.samp k
        (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf k)
        ((AspisR33.pr D).msg stored pf k (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf k)) =
      LiteralByteSampler.samp k
        (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub (Messages.baseMsgs stored p) k)
        ((AspisR33.pr D).msg stored (Messages.baseMsgs stored p) k
          (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub (Messages.baseMsgs stored p) k)) := by
      unfold LiteralByteSampler.samp LiteralTranscript.samp
      rw [ihk, hm]
    rw [AspisR33.transcriptR33.eq_def, AspisR33.transcriptR33.eq_def]
    simp only [LiteralTranscript.erasePrefix_ext]
    rw [ihk, hm]
    exact congrArg (fun c => (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub (Messages.baseMsgs stored p) k)).ext
      (LiteralTranscript.erase ((AspisR33.pr D).msg stored (Messages.baseMsgs stored p) k
        (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub (Messages.baseMsgs stored p) k))) c)
      (congrArg (fun s => (eval H s.toProgram).2) hs)

/-- Any G32-accepted proof `(pub, pf, stored)` yields a parsed proof `p` such that
`ModelAccepts D H ⟨pub, Messages.baseMsgs stored p, stored⟩` holds AND the 40-round erased
transcript of `pf` equals `Messages.transcript D X pub stored p H 40`. -/
theorem modelAccepts_baseMsgs_of_accepts
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (stored : Bytes) (hacc : Accepts D H ⟨pub, pf, stored⟩) :
    ∃ p : Parsed,
      AspisOneTx.parseSummed stored = some p ∧
      p.wire = stored ∧
      AspisRefine.Transport.ModelAccepts D H ⟨pub, Messages.baseMsgs stored p, stored⟩ ∧
      LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 40) =
        Messages.transcript D X pub stored p H 40 := by
  have hm : AspisRefine.Transport.ModelAccepts D H ⟨pub, pf, stored⟩ :=
    (modelAccepts_iff_accepts D H _).mpr hacc
  unfold AspisRefine.Transport.ModelAccepts AspisR33.HitMass.verifier at hm
  rw [AspisR33.Decision.verifier_eval] at hm
  dsimp only at hm
  obtain ⟨_, _, p, _, _, hpr, _, _, _, _⟩ := AspisR33.accepted_detailsSR33 stored _ _ H hm
  obtain ⟨hparse, hwire, hal, hcert⟩ := AspisOneTx.parsedS stored _ p hpr
  have htr_base := pr_transcript_eq_baseMsgs_of_aligned D stored H pub pf p hparse hwire hal hcert 40 (le_refl _)
  have htr_msg : LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub (Messages.baseMsgs stored p) 40) =
      Messages.transcript D X pub stored p H 40 := by
    unfold Messages.transcript
    exact AspisRefine.Stage2.transcript_off33 D X stored H pub (Messages.baseMsgs stored p)
      (Messages.msgsOf D X pub stored p H) (fun j hj => by rw [Messages.msgsOf_off33 D X pub stored p H j hj]) 40
  refine ⟨p, hparse, hwire, ?_, htr_base.trans htr_msg⟩
  unfold AspisRefine.Transport.ModelAccepts AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  dsimp only
  rw [← htr_base]
  exact hm

/-! ## 3. Canonical `Slice U8` Realization of `p.wire` -/

/-- Canonical `U8` byte from a model byte `Fin 256`. -/
def u8OfModelByte (b : Fin 256) : U8 :=
  UScalar.ofNatCore b.val (by have := b.isLt; scalar_tac)

theorem codecByte_u8OfModelByte (b : Fin 256) :
    AspisRefine.codecByte (u8OfModelByte b) = b := by
  apply Fin.ext
  have hlt : b.val < 256 := b.isLt
  simp [AspisRefine.codecByte, u8OfModelByte, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt hlt]

theorem u8OfModelByte_codecByte (u : U8) :
    u8OfModelByte (AspisRefine.codecByte u) = u := by
  apply UScalar.eq_of_val_eq
  have hlt : u.val < 256 := u.hBounds
  simp [u8OfModelByte, AspisRefine.codecByte, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt hlt]

/-- Canonical `Slice U8` wrapping a 55,815-byte model wire `b`. -/
def wireSliceOfBytes (b : Bytes) (hlen : b.length = 55815) : Slice U8 :=
  Slice.from (b.map u8OfModelByte) (by
    rw [List.length_map, hlen]
    exact PlatformWord.le_usize_max_of_lt_2_32 (by omega))

theorem codecModelBytes_wireSliceOfBytes (b : Bytes) (hlen : b.length = 55815) :
    AspisRefine.codecModelBytes (wireSliceOfBytes b hlen) = b := by
  unfold AspisRefine.codecModelBytes wireSliceOfBytes
  rw [Slice.from_val, List.map_map]
  have hcomp : (fun u : U8 => (⟨u.val, u.hBounds⟩ : Fin 256)) ∘ u8OfModelByte = id := by
    funext x; apply Fin.ext
    simp [u8OfModelByte, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt x.isLt]
  rw [hcomp, List.map_id]

/-! ## 4. Discharging `¬ CirclePointsCoincideAt` from `¬ RefusedEqualCirclePoints` -/

private theorem rhoOf_sigma_25_26 (i : Nat) (hi : i = 25 ∨ i = 26) (s : State) :
    SelectedChallengeMap.rhoOf (SelectedChallengeMap.sigma i s) = R0P.SemSource.qm31Sample s := by
  rcases hi with rfl | rfl <;> rfl

private theorem selectedSample_eq_honestCircles (P : LiteralTranscript.Prefix) (s25 s26 : State)
    (h25 : readChal P 25 = SelectedChallengeMap.sigma 25 s25)
    (h26 : readChal P 26 = SelectedChallengeMap.sigma 26 s26) :
    (AspisRefine.CircleMap.selectedSample .First s25).val =
      (HonestOpeningRows.circles (readChal P 25) (readChal P 26) 0).val ∧
    (AspisRefine.CircleMap.selectedSample .Second s26).val =
      (HonestOpeningRows.circles (readChal P 25) (readChal P 26) 1).val := by
  have hrho25 : SelectedChallengeMap.rhoOf (readChal P 25) = R0P.SemSource.qm31Sample s25 := by
    rw [h25]; exact rhoOf_sigma_25_26 25 (Or.inl rfl) s25
  have hrho26 : SelectedChallengeMap.rhoOf (readChal P 26) = R0P.SemSource.qm31Sample s26 := by
    rw [h26]; exact rhoOf_sigma_25_26 26 (Or.inr rfl) s26
  constructor <;> simp only [HonestOpeningRows.circles, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
      ↓reduceIte, hrho25, hrho26, AspisRefine.CircleMap.selectedSample,
      R0P.SemSource.circleSample0, R0P.SemSource.circleSample1,
      R0P.SemSource.circleSampleParameter0, R0P.SemSource.circleSampleParameter1]

/-- For an accepted G32 proof with `¬ RefusedEqualCirclePoints (prefixOf [] H pub B 27)`,
the two circle points sampled during `verify_unobserved` can NEVER coincide. -/
theorem not_circlePointsCoincideAt_of_notEqCirc
    (H : Bytes → State) (pubX1 : AspisRefine.Join.Public) (pub : LiteralTranscript.Public)
    (hpub : AspisRefine.Semantic.absPublic pubX1 = ok (some pub))
    (B : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message)
    (p : Parsed) (hlen : p.wire.length = 55815)
    (hp : AspisOneTx.parseSummed p.wire = some p)
    (hcb25 : SelectedChallengeMap.sigma 25 (causalBlock H pub p.wire p 25) =
      readChal (prefixOf [] H pub B 27) 25)
    (hcb26 : SelectedChallengeMap.sigma 26 (causalBlock H pub p.wire p 26) =
      readChal (prefixOf [] H pub B 27) 26)
    (hnotEq : ¬ RefusedEqualCirclePoints (prefixOf [] H pub B 27))
    (source : AspisX1.aspis_r1_cost_probe.verifier.View × AspisX1.aspis_r1_cost_probe.r1_wire.Prefix)
    (hbuf : AspisRefine.Parser.packedBufferedParsePath (wireSliceOfBytes p.wire hlen) source) :
    ¬ AspisBlitzRustConvW15.CirclePointsCoincideAt H pubX1 source.2 := by
  intro hcoinc
  obtain ⟨initial, t, challenges, running, alpha, t1, hpub_tr, hbegin, hsr,
    vr25, vr26, z0, z1, t2, t3, hvr25, hvr26, hz0, hz1, hz_eq⟩ := hcoinc
  have hbytes : AspisRefine.codecModelBytes (wireSliceOfBytes p.wire hlen) = p.wire :=
    codecModelBytes_wireSliceOfBytes p.wire hlen
  have hpath := (AspisRefine.Parser.packed_buffered_path_iff (wireSliceOfBytes p.wire hlen) source).mp hbuf
  have hroot_bytes := AspisRefine.Parser.packed_parse_path_root (wireSliceOfBytes p.wire hlen) source hpath
  have habs_some := (AspisRefine.Parser.packed_parse_path_iff (wireSliceOfBytes p.wire hlen)
      (AspisRefine.Parser.abstractPackedParsed (wireSliceOfBytes p.wire hlen) source)).mp ⟨source, hpath, rfl⟩
  have hmb_eq : AspisRefine.Parser.modelBytes (wireSliceOfBytes p.wire hlen) = p.wire := hbytes
  rw [hmb_eq] at habs_some
  have habs : AspisRefine.Parser.abstractPackedParsed (wireSliceOfBytes p.wire hlen) source = p :=
    Option.some.inj (habs_some.symm.trans hp)
  have hp' : AspisOneTx.parseSummed p.wire = some (prefixParsed p.wire source.2) := by
    have : prefixParsed p.wire source.2 = AspisRefine.Parser.abstractPackedParsed (wireSliceOfBytes p.wire hlen) source := by
      simp only [prefixParsed, AspisRefine.Parser.abstractPackedParsed, hmb_eq]; rfl
    rw [this, habs]; exact hp
  have hroot : FinalRows.stateOfBytes source.2.c1_root = rootState p.wire := by
    apply root_state_of_bytes
    have hmb : AspisRefine.Parser.modelByte = AspisRefine.byteOf := by
      funext u; apply Fin.ext; simp [AspisRefine.Parser.modelByte, AspisRefine.byteOf, Nat.mod_eq_of_lt u.hBounds]
    rw [← hmb]; simpa [hmb_eq] using hroot_bytes
  have hpub_tr' := public_transcript_value H pubX1 pub source.2.c1_root hpub
  have hinit_eq : initial = ⟨bytesOf (H (RawTranscriptFrameBytes.publicInit pub.pubBytes
      (FinalRows.stateOfBytes source.2.c1_root))), (), 0#u8⟩ :=
    core.result.Result.Ok.inj (Result.ok_injective (hpub_tr.symm.trans hpub_tr'))
  have hinit_state : FinalRows.stateOfBytes initial.state =
      H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState p.wire)) := by
    rw [hinit_eq]; simp only [FinalRows.state_roundtrip, hroot]
  have ht_fold : t = beginRows.foldl (prefixStep H source.2) initial :=
    begin_success H source.2 initial t challenges hbegin
  have ht1_fold : t1 = (rowList 25).foldl (prefixStep H source.2) initial := by
    rw [semantic_rounds_success H source.2 t t1 running alpha hsr, ht_fold, ← List.foldl_append, begin_rounds]
  have hvr25_eq : vr25 = ⟨25#u8, recordAt source.2 25#u8⟩ :=
    core.result.Result.Ok.inj (Result.ok_injective (hvr25.symm.trans (validated_record_converse source.2 25#u8 (by decide))))
  have hvr26_eq : vr26 = ⟨26#u8, recordAt source.2 26#u8⟩ :=
    core.result.Result.Ok.inj (Result.ok_injective (hvr26.symm.trans (validated_record_converse source.2 26#u8 (by decide))))
  subst hvr25_eq; subst hvr26_eq
  have hz0_val := (circle_row_value H t1 t2 (recordAt source.2 25#u8) .First z0 hz0).2
  have ht2_eq : t2 = (rowList 26).foldl (prefixStep H source.2) initial := by
    have hsuc := (circle_success H t1 t2 ⟨25#u8, recordAt source.2 25#u8⟩ z0 hz0).2
    rw [hsuc, ht1_fold]
    change prefixStep H source.2 ((rowList 25).foldl (prefixStep H source.2) initial) 25#u8 = _
    rw [← begin_rounds_first, begin_rounds, List.foldl_append]
    rfl
  have hz1_val := (circle_row_value H t2 t3 (recordAt source.2 26#u8) .Second z1 hz1).2
  have hrb25 : (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes t1.state)
      (circleRow .First).val (codecModelBytes (recordAt source.2 25#u8))))).1 =
      causalBlock H pub p.wire p 25 := by
    change recordBlock H source.2 (byteRow 25) t1 = _
    rw [ht1_fold, recordBlock_fold H source.2 initial 25 (by decide), hinit_state,
      recordChallenge_causal H pub p.wire source.2 hp' 25 (by decide) (by decide)]
    have : prefixParsed p.wire source.2 = p := Option.some.inj (hp'.symm.trans hp)
    rw [this]
  have hrb26 : (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes t2.state)
      (circleRow .Second).val (codecModelBytes (recordAt source.2 26#u8))))).1 =
      causalBlock H pub p.wire p 26 := by
    change recordBlock H source.2 (byteRow 26) t2 = _
    rw [ht2_eq, recordBlock_fold H source.2 initial 26 (by decide), hinit_state,
      recordChallenge_causal H pub p.wire source.2 hp' 26 (by decide) (by decide)]
    have : prefixParsed p.wire source.2 = p := Option.some.inj (hp'.symm.trans hp)
    rw [this]
  rw [hrb25] at hz0_val
  rw [hrb26] at hz1_val
  have heq_val : (AspisRefine.CircleMap.selectedSample .First (causalBlock H pub p.wire p 25)).val =
      (AspisRefine.CircleMap.selectedSample .Second (causalBlock H pub p.wire p 26)).val := by
    rw [← hz0_val, ← hz1_val, hz_eq]
  have hcirc := selectedSample_eq_honestCircles (prefixOf [] H pub B 27)
    (causalBlock H pub p.wire p 25) (causalBlock H pub p.wire p 26) hcb25.symm hcb26.symm
  rw [hcirc.1, hcirc.2] at heq_val
  exact hnotEq (Subtype.ext heq_val)

/-! ## 5. Equating `causalBlock` with `readChal (Pf 27)` for `ModelOpenAligned` -/

private theorem pr_transcript_eq_prefixOf_le33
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

private theorem causalBlock_sigma_eq_readChal_25_26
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
  have hpref27 := pr_transcript_eq_prefixOf_le33 D p.wire H pub B pf hpf_lt33 27 (by omega)
  have h40_i := transcriptR33_getElem_lt D p.wire H pub pf 40 i (by omega)
  have h27_i : (prefixOf [] H pub B 27).rounds[i]? =
      (AspisR33.transcriptR33 (AspisR33.pr D) p.wire H pub pf 40).rounds[i]? := by
    rw [← hpref27, transcriptR33_getElem_lt D p.wire H pub pf 27 i hhi, h40_i]
  rw [erasePrefix_rounds_getElem, ← h27_i] at htr_i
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

/-! ## 6. Main Stage 24Pre Theorems: Client Self-Verify Acceptance on `p.wire` (Transfer & Withdrawal) -/

private theorem transcriptR33_statement (D : LiteralByteProtocol.Decoder)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n).statement = pub := by
  induction n with
  | zero => unfold AspisR33.transcriptR33; rfl
  | succ k ih => rw [AspisR33.transcriptR33.eq_def]; exact ih

private theorem proofOf_finalStep_lt33 (S : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (F : Nat → EW) (U : KQ → Nat → EW)
    (B : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message)
    (i : Nat) (hi : i < 33) :
    proofOf S H pub (finalStep F U B) i = B i (prefixOf [] H pub B i) := by
  unfold proofOf finalStep
  rw [ite_eq_right (by omega : ¬ (34 ≤ i ∧ i < 40))]
  exact congrArg (B i) (prefix_base S [] H pub (finalStep F U B) B
    (fun k hk P => by unfold finalStep; exact ite_eq_right (by omega : ¬ (34 ≤ k ∧ k < 40))) i (by omega))

/-- Abstract core of Stage 24Pre: no `let`-unfolding of `PackedW10.result` or `g32B`. -/
private theorem stage24_client_self_verify_ok_core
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
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (H : Bytes → State)
    (hd : CpLink.VerifyBridge.DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (pubPA : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pub : AspisRR.Public)
    (hpre : AspisRefine.Join.PublicPre (CpLink.VerifyBridge.trPublic pubPA))
    (hcons : ∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        (CpLink.VerifyBridge.trPublic pubPA) = ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp)
    (habsPub : AspisRefine.Semantic.absPublic (CpLink.VerifyBridge.trPublic pubPA) = ok (some pub))
    (B : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message)
    (q22 : Fin 22 → Fin 262144)
    (hq_spec : OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D (fun _ _ => none) [] H pub B 40)) = some q22)
    (pf : LiteralByteProtocol.Proof)
    (hpf_lt33 : ∀ i < 33, pf i = B i (prefixOf [] H pub B i))
    (p : Parsed)
    (hacc : Accepts D H ⟨pub, pf, p.wire⟩)
    (hncoll : ¬ AspisRefine.Collision.LeafDupColl H p q22)
    (hnotEq : ¬ RefusedEqualCirclePoints (prefixOf [] H pub B 27)) :
    ∃ hlen : p.wire.length = 55815,
      ProverAspis.verifier.candidate.one_tx.verify_unobserved
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
        pubPA (wireSliceOfBytes p.wire hlen) () = ok (.Ok ()) := by
  obtain ⟨p', hparse, hwire_eq, hmodel, htr_eq⟩ := modelAccepts_baseMsgs_of_accepts D X H pub pf p.wire hacc
  have hlen : p.wire.length = 55815 := accepts_wire_len D H _ hacc
  refine ⟨hlen, ?_⟩
  let proofSlice := wireSliceOfBytes p.wire hlen
  let inp : OraclePortStoredExperimentC4.Input := ⟨pub, Messages.baseMsgs p.wire p', p.wire⟩
  have hcb_slice : AspisRefine.codecModelBytes proofSlice = p.wire :=
    codecModelBytes_wireSliceOfBytes p.wire hlen
  have himg : AspisRefine.Stage2.InputImage (CpLink.VerifyBridge.trPublic pubPA) proofSlice inp :=
    ⟨pub, p', habsPub, by rw [hcb_slice]; exact hparse, hcb_slice.symm, rfl, fun _ _ => by rw [hcb_slice]⟩
  have hnbad : ¬ AspisRefine.Stage2.Bad D X entryCtx H inp := by
    rintro ⟨p_b, q_b, hp_b, hq_b, hcoll⟩
    have hp_b_eq : p_b = p' := Option.some.inj (hp_b.symm.trans hparse)
    subst p_b
    have hq_b_eq : q_b = q22 := by
      have hpref33 := pr_transcript_eq_prefixOf_le33 D p.wire H pub B pf hpf_lt33 33 (le_refl _)
      have htake_eq : AspisOneTx.take33 (Messages.transcript D X pub p.wire p' H 40) =
          AspisOneTx.take33 (erased D (fun _ _ => none) [] H pub B 40) := by
        rw [← htr_eq]
        unfold AspisOneTx.take33 erased LiteralTranscript.erasePrefix
        rw [transcript_eq D (fun _ _ => none) [] H pub B 40]
        congr 1
        · exact (transcriptR33_statement D p.wire H pub pf 40).trans (prefix_statement [] H pub B 40).symm
        · apply List.ext_getElem
          · simp [transcriptR33_rounds_len, prefix_length]
          · intro j hj1 hj2
            have hj33 : j < 33 := by simp [transcriptR33_rounds_len] at hj1; omega
            have h1 := transcriptR33_getElem_lt D p.wire H pub pf 40 j (by omega)
            have h2 := transcriptR33_getElem_lt D p.wire H pub pf 33 j hj33
            have h3 := prefix_entry [] H pub B 40 j (by omega)
            have h4 := prefix_entry [] H pub B 33 j hj33
            have hget_l : (((AspisR33.transcriptR33 (AspisR33.pr D) p.wire H pub pf 40).rounds.map
                (fun r => (LiteralTranscript.erase r.1, r.2))).take 33)[j]? =
              (((prefixOf [] H pub B 40).rounds.map
                (fun r => (LiteralTranscript.erase r.1, r.2))).take 33)[j]? := by
              rw [List.getElem?_take, ite_eq_left hj33, List.getElem?_take, ite_eq_left hj33,
                List.getElem?_map, List.getElem?_map, h1, ← h2, hpref33, h4, ← h3]
            have hl1 := List.getElem?_eq_getElem hj1
            have hr1 := List.getElem?_eq_getElem hj2
            exact Option.some.inj (hl1.symm.trans (hget_l.trans hr1))
      rw [htake_eq] at hq_b
      exact Option.some.inj (hq_b.symm.trans hq_spec)
    subst q_b
    have hleaf_eq : ∀ kind pos, leaf p' kind pos = leaf p kind pos := fun kind pos =>
      (HonestAuthenticationAssembly.leaf_wire p' ⟨p.wire, []⟩ kind pos hwire_eq).trans
        (HonestAuthenticationAssembly.leaf_wire p ⟨p.wire, []⟩ kind pos rfl).symm
    have hcoll_p : AspisRefine.Collision.LeafDupColl H p q22 := by
      obtain ⟨kind, i, j, hidx, hne, heqH⟩ := hcoll
      exact ⟨kind, i, j, hidx, by rwa [← hleaf_eq, ← hleaf_eq], by rwa [← hleaf_eq, ← hleaf_eq]⟩
    exact hncoll hcoll_p
  have hncoinc : ∀ source, AspisRefine.Parser.packedBufferedParsePath proofSlice source →
      ¬ AspisBlitzRustConvW15.CirclePointsCoincideAt H (CpLink.VerifyBridge.trPublic pubPA) source.2 := by
    intro source hbuf
    have hlen' : p'.wire.length = 55815 := by rw [hwire_eq]; exact hlen
    have hparse' : AspisOneTx.parseSummed p'.wire = some p' := by rw [hwire_eq]; exact hparse
    have htr_eq' : LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) p'.wire H pub pf 40) =
      Messages.transcript D X pub p'.wire p' H 40 := by rw [hwire_eq]; exact htr_eq
    have hbuf' : AspisRefine.Parser.packedBufferedParsePath (wireSliceOfBytes p'.wire hlen') source := by
      have hseq : wireSliceOfBytes p'.wire hlen' = proofSlice := by
        apply Slice.ext; simp only [proofSlice, wireSliceOfBytes, Slice.from_val, hwire_eq]
      rw [hseq]; exact hbuf
    exact not_circlePointsCoincideAt_of_notEqCirc H (CpLink.VerifyBridge.trPublic pubPA) pub habsPub
      B p' hlen' hparse'
      (causalBlock_sigma_eq_readChal_25_26 D X H pub B pf p' hparse' hpf_lt33 htr_eq' 25 (by decide) (by decide))
      (causalBlock_sigma_eq_readChal_25_26 D X H pub B pf p' hparse' hpf_lt33 htr_eq' 26 (by decide) (by decide))
      hnotEq source hbuf'
  exact CpVerif.model_accepted_implies_client_self_verify_ok D X
    ContractAny ContractReserve
    hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1 hBufPA hBoxPA
    entryCtx H hd pubPA proofSlice inp
    hpre hcons himg hnbad hncoinc hmodel

/-- Generic Stage 24Pre bridge: given `PublicPre`, `TransitionConsistent`, `absPublic`, and
`ModelOpenAligned`, the client's native verifier `ProverAspis...verify_unobserved` accepts the
55,815-byte zero-padded G32 wire `p.wire`. -/
theorem stage24_client_self_verify_ok_of_aligned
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
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (H : Bytes → State)
    (hd : CpLink.VerifyBridge.DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50)
    (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_ops_len : modelPub.openings.length = 22)
    (al : ModelOpenAligned c x w hwh pc H D k8 st_k modelPub pub q hpub_ops_len)
    (pubPA : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hpre : AspisRefine.Join.PublicPre (CpLink.VerifyBridge.trPublic pubPA))
    (hcons : ∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        (CpLink.VerifyBridge.trPublic pubPA) = ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp)
    (habsPub : AspisRefine.Semantic.absPublic (CpLink.VerifyBridge.trPublic pubPA) = ok (some pub)) :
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
    ∃ hlen : p.wire.length = 55815,
      ProverAspis.verifier.candidate.one_tx.verify_unobserved
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
        pubPA (wireSliceOfBytes p.wire hlen) () = ok (.Ok ()) := by
  intro B Pf E q22 c1D c2D vD n0 n1 n2 pre sem o rhoV data F U pairs p
  have hp_roots := p_eq_honestStoredRoots_zeroPad c x w hwh pc H k8 pub q22 pairs
  have hncoll : ¬ AspisRefine.Collision.LeafDupColl H p q22 := by
    have h0 := not_leafDupColl_honestStoredRoots H (g32R0 c x w hwh pc H k8)
      (root1OfN AspisRR.RoundKS23.node H c2D (g32Rand c pc H k8).salts)
      (root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts)
      (semOf Pf (g32SemRaw c x w hwh pc H k8))
      (oOf Pf (g32OpenRaw c x w hwh pc H k8))
      c1D c2D vD (g32Rand c pc H k8).salts q22 n0 n1 n2 pairs
    rwa [← hp_roots] at h0
  exact stage24_client_self_verify_ok_core D X ContractAny
    ContractReserve hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1
    hBufPA hBoxPA entryCtx H hd pubPA pub
    hpre hcons habsPub B q22
    (Classical.choose_spec (queries_ok D E [] H pub B 40 (by omega) _ (baseC_31 _ _ _ _ _ _ _) al.notRef31))
    (proofOf (storedOf pre H pub F U B) H pub (finalStep F U B))
    (proofOf_finalStep_lt33 (storedOf pre H pub F U B) H pub F U B)
    p al.accepts hncoll al.notEqCirc

/-- **Stage 24Pre (Private Transfer)**: for a compiled private transfer with `WalletHonest20`
and `ModelOpenAligned`, the client's native verifier accepts the 55,815-byte zero-padded G32
wire `p.wire`, AND `encode_pool_v1_pair_verified_afterstate_v1` produces the 688-byte framing prefix. -/
theorem stage24_client_self_verify_ok_transfer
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
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (H : Bytes → State)
    (hd : CpLink.VerifyBridge.DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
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
    (c : CompiledPayment)
    (hwh : WalletHonest20 (pubOfTransfer pPay compiled) (absWitnessTransfer wPay))
    (pc : PC50) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_ops_len : modelPub.openings.length = 22)
    (al : ModelOpenAligned c
      (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H D k8 st_k modelPub pub q hpub_ops_len) :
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
    (∃ hlen : p.wire.length = 55815,
      ProverAspis.verifier.candidate.one_tx.verify_unobserved
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (I3.publicOf32 (.PrivateTransfer pPay) compiled) (wireSliceOfBytes p.wire hlen) () = ok (.Ok ())) ∧
    ∃ preBytes : Array U8 688#usize,
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
        compiled.public_statement.candidate_afterstate = ok (.Ok preBytes) := by
  have ⟨hpre, hcons, hpa_after⟩ := compile_transfer_publicPre_and_consistent
    pPay wPay ctxPay sPay compiled hcompile out hout hwh
  have habs := absPublic_trPublic_of_public_bytes (I3.publicOf32 (.PrivateTransfer pPay) compiled) out pub hout hpubOf
  exact ⟨stage24_client_self_verify_ok_of_aligned D X ContractAny
    ContractReserve hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1
    hBufPA hBoxPA entryCtx H hd c
    (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc k8 st_k modelPub pub q hpub_ops_len al
    (I3.publicOf32 (.PrivateTransfer pPay) compiled) hpre hcons habs, hpa_after⟩

/-- **Stage 24Pre (Withdrawal)**: for a compiled withdrawal with `WalletHonest20` and
`ModelOpenAligned`, the client's native verifier accepts the 55,815-byte zero-padded G32 wire
`p.wire`, AND `encode_pool_v1_pair_verified_afterstate_v1` produces the 688-byte framing prefix. -/
theorem stage24_client_self_verify_ok_withdrawal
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
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (H : Bytes → State)
    (hd : CpLink.VerifyBridge.DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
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
    (c : CompiledPayment)
    (hwh : WalletHonest20 (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay))
    (pc : PC50) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_ops_len : modelPub.openings.length = 22)
    (al : ModelOpenAligned c
      (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc H D k8 st_k modelPub pub q hpub_ops_len) :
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
    (∃ hlen : p.wire.length = 55815,
      ProverAspis.verifier.candidate.one_tx.verify_unobserved
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (I3.publicOf32 (.Withdrawal pPay) compiled) (wireSliceOfBytes p.wire hlen) () = ok (.Ok ())) ∧
    ∃ preBytes : Array U8 688#usize,
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
        compiled.public_statement.candidate_afterstate = ok (.Ok preBytes) := by
  have ⟨hpre, hcons, hpa_after⟩ := compile_withdrawal_publicPre_and_consistent
    pPay wPay ctxPay sPay compiled hcompile out hout hwh
  have habs := absPublic_trPublic_of_public_bytes (I3.publicOf32 (.Withdrawal pPay) compiled) out pub hout hpubOf
  exact ⟨stage24_client_self_verify_ok_of_aligned D X ContractAny
    ContractReserve hAlloc hBox hco htz hAny hResPA hSmallPA hSmallX1
    hBufPA hBoxPA entryCtx H hd c
    (pubOfWithdrawal pPay compiled) (absWitnessWithdrawal pPay wPay) hwh pc k8 st_k modelPub pub q hpub_ops_len al
    (I3.publicOf32 (.Withdrawal pPay) compiled) hpre hcons habs, hpa_after⟩

#print axioms oldNode_eq_ks23
#print axioms modelAccepts_iff_accepts
#print axioms stage24_client_self_verify_ok_of_aligned
#print axioms stage24_client_self_verify_ok_transfer
#print axioms stage24_client_self_verify_ok_withdrawal

end CpAlign
end
