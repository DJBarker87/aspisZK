import AspisHonestAuthRunW5
import AspisHonestPackedW10
import AspisHonestFoldedPadded

/-! W13, part 1 (2 December 2026): causal honest front where `c2` (at row 2) and everything
after it (`c2` Merkle root, semantic sumcheck, opening records, folded word `v` and folded
Merkle root at row 30) are functions of the transcript prefix up to the row where the Rust
prover commits them (`host_semantic.rs` / `prove_from_semantics` at `ca8ecf2f3c4`).

Key observation: `HonestSemanticReader.message i p root c1 c2` reads `c2` only at `i.val = 2`,
so for a causal rule `c2Rule : Prefix → C2Word`, `SemRows` holds for the realized word
`c2C := c2Rule (PfC 2)` without changing `Choices`, `Holds`, or `HonestW5`.
The old fixed-`c2` theorems of `AspisHonestFrontW5` and `AspisHonestAuthRunW5` are recovered
as constant-rule instances.

Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFrontCausalW13
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisR1.OraclePortCompactDraft MixedLeafEncoding FoldedLeafCodec
open AspisAcceptance (EW natVec uvecg)
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestMerkleWireW5 HonestAuthRunW5

/-! ### 1. Causal base rule and row lemmas -/

/-- Causal prover rule for rows 0..32: `c2Rule` is evaluated at the prefix of row 2
(after challenges `lambda` at row 0 and `chi` at row 1), `semRule` at each semantic row,
`openRule` at rows 25..31, and `vRule` at row 30. -/
def baseRuleCausal (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord) : Step := fun i P =>
  if h : i < 25 then HonestSemanticReader.rowMessage (semRule P) root c1 (c2Rule P) ⟨i, h⟩
  else if i = 25 then .payload (CircleRecordCodec.message (openRule P).row25)
  else if i = 26 then .payload (CircleRecordCodec.message (openRule P).row26)
  else if i = 27 then .payload (OpeningRecordCodec.message (openRule P).row27)
  else if i = 28 then .payload (OpeningRecordCodec.message (openRule P).row28)
  else if i = 29 then .payload (OpeningRecordCodec.message (openRule P).row29)
  else if i = 30 then .second (OpeningRecordCodec.message (openRule P).row30) (vRule P)
  else if i = 31 then .payload (OpeningRecordCodec.message (openRule P).row31)
  else .payload rhoMsg

theorem baseRuleCausal_const (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord) :
    baseRuleCausal semRule root c1 (fun _ => c2) openRule vRule =
      baseRule semRule root c1 c2 openRule vRule := rfl

theorem rowMessage_c2_irrel (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 c2' : LiteralTranscript.C2Word)
    (i : Fin 25) (hi : i.val ≠ 2) :
    HonestSemanticReader.rowMessage p root c1 c2 i =
      HonestSemanticReader.rowMessage p root c1 c2' i := by
  unfold HonestSemanticReader.rowMessage HonestSemanticReader.message
  by_cases h0 : i.val = 0 <;> simp [h0, hi]

section Rule
variable (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord) (P : LiteralTranscript.Prefix)

theorem baseC_sem (i : Nat) (h : i < 25) :
    baseRuleCausal semRule root c1 c2Rule openRule vRule i P =
      HonestSemanticReader.rowMessage (semRule P) root c1 (c2Rule P) ⟨i, h⟩ := by
  unfold baseRuleCausal; rw [dif_pos h]

theorem baseC_0 : baseRuleCausal semRule root c1 c2Rule openRule vRule 0 P = .initial root c1 := by
  rw [baseC_sem semRule root c1 c2Rule openRule vRule P 0 (by omega)]
  rfl

theorem baseC_25 : baseRuleCausal semRule root c1 c2Rule openRule vRule 25 P =
    .payload (CircleRecordCodec.message (openRule P).row25) := by
  unfold baseRuleCausal; rw [dif_neg (by omega), if_pos rfl]

theorem baseC_26 : baseRuleCausal semRule root c1 c2Rule openRule vRule 26 P =
    .payload (CircleRecordCodec.message (openRule P).row26) := by
  unfold baseRuleCausal; rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]

theorem baseC_27 : baseRuleCausal semRule root c1 c2Rule openRule vRule 27 P =
    .payload (OpeningRecordCodec.message (openRule P).row27) := by
  unfold baseRuleCausal; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem baseC_28 : baseRuleCausal semRule root c1 c2Rule openRule vRule 28 P =
    .payload (OpeningRecordCodec.message (openRule P).row28) := by
  unfold baseRuleCausal
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem baseC_29 : baseRuleCausal semRule root c1 c2Rule openRule vRule 29 P =
    .payload (OpeningRecordCodec.message (openRule P).row29) := by
  unfold baseRuleCausal
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]

theorem baseC_30 : baseRuleCausal semRule root c1 c2Rule openRule vRule 30 P =
    .second (OpeningRecordCodec.message (openRule P).row30) (vRule P) := by
  unfold baseRuleCausal
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem baseC_31 : baseRuleCausal semRule root c1 c2Rule openRule vRule 31 P =
    .payload (OpeningRecordCodec.message (openRule P).row31) := by
  unfold baseRuleCausal
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem baseC_32 : baseRuleCausal semRule root c1 c2Rule openRule vRule 32 P = .payload rhoMsg := by
  unfold baseRuleCausal
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end Rule

/-! ### 2. WireRows, OpenRows, SemRows, BaseFacts, and existence for the causal front -/

section CausalRun
variable (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)

abbrev PfC : Nat → LiteralTranscript.Prefix :=
  prefixOf [] H pub (baseRuleCausal semRule root c1 c2Rule openRule vRule)
abbrev c2C : LiteralTranscript.C2Word :=
  c2Rule (PfC semRule root c1 c2Rule openRule vRule H pub 2)
abbrev vC : LiteralTranscript.VWord :=
  vRule (PfC semRule root c1 c2Rule openRule vRule H pub 30)
abbrev oC : SelectedOpeningData.Payloads :=
  oOf (PfC semRule root c1 c2Rule openRule vRule H pub) openRule
abbrev spC : SemanticPrefixCodec.Full :=
  semOf (PfC semRule root c1 c2Rule openRule vRule H pub) semRule
abbrev preC : Bytes :=
  front root (spC semRule root c1 c2Rule openRule vRule H pub)
    (oC semRule root c1 c2Rule openRule vRule H pub) c1v c2v v sl n0 n1 n2
abbrev semC : List Bytes :=
  semBytes (spC semRule root c1 c2Rule openRule vRule H pub)
    (oC semRule root c1 c2Rule openRule vRule H pub)

theorem parsed_eq_causal :
    (⟨S0 (preC semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2),
      semC semRule root c1 c2Rule openRule vRule H pub⟩ : Parsed) =
      HonestStoredOpening.result root (spC semRule root c1 c2Rule openRule vRule H pub)
        (oC semRule root c1 c2Rule openRule vRule H pub) c1v c2v v sl n0 n1 n2 c0 := rfl

theorem msg_front_causal (k : Nat) (hk : k < 33) :
    msgAt (S0 (preC semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2)) H pub
        (baseRuleCausal semRule root c1 c2Rule openRule vRule) k =
      baseRuleCausal semRule root c1 c2Rule openRule vRule k
        (PfC semRule root c1 c2Rule openRule vRule H pub k) := by
  rw [msgAt_off33 _ H pub _ k (by omega), prefix_free _ [] H pub _ k (by omega)]

/-- `WireRows` for the causal honest front, at every oracle. -/
theorem wire_front_causal (htag : pub.tag = 2)
    (hpub : ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x) :
    WireRows H pub (S0 (preC semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2))
      (baseRuleCausal semRule root c1 c2Rule openRule vRule)
      ⟨S0 (preC semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2),
        semC semRule root c1 c2Rule openRule vRule H pub⟩ := by
  rw [parsed_eq_causal]
  have phys := HonestStoredAlignment.physical root
    (oC semRule root c1 c2Rule openRule vRule H pub).row30.1
    (spC semRule root c1 c2Rule openRule vRule H pub)
    (oC semRule root c1 c2Rule openRule vRule H pub).row25
    (oC semRule root c1 c2Rule openRule vRule H pub).row26
    (oC semRule root c1 c2Rule openRule vRule H pub).row27
    (HonestStoredOpening.inactive (oC semRule root c1 c2Rule openRule vRule H pub))
    (HonestStoredOpening.polynomials (oC semRule root c1 c2Rule openRule vRule H pub))
    c1v c2v v sl n0 n1 n2 c0
  have later := HonestStoredOpening.later_rows root
    (spC semRule root c1 c2Rule openRule vRule H pub)
    (oC semRule root c1 c2Rule openRule vRule H pub) c1v c2v v sl n0 n1 n2 c0
  refine ⟨?_, hpub, ?_, ?_⟩
  · rw [htag]
    show 2 = (HonestStoredRun.stored root _ _ _ _ _ _ _ c1v c2v v sl n0 n1 n2 c0)[8]?.getD 0
    rw [phys.2]
    rfl
  · refine ⟨root, c1, ?_, phys.1.symm⟩
    rw [msg_front_causal semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2 0 (by omega)]
    exact baseC_0 semRule root c1 c2Rule openRule vRule _
  · intro row lo hi
    by_cases h25 : row < 25
    · refine ⟨HonestSemanticReader.rowBytes ⟨row, h25⟩
          (semRule (PfC semRule root c1 c2Rule openRule vRule H pub row) ⟨row, h25⟩), ?_, ?_⟩
      · rw [msg_front_causal semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2 row hi,
          baseC_sem semRule root c1 c2Rule openRule vRule _ row h25]
        exact HonestStoredAlignment.semantic_erasure _ root c1 _ ⟨row, h25⟩ (Nat.ne_of_gt lo)
      · exact (HonestStoredAlignment.semantic_row root
          (oC semRule root c1 c2Rule openRule vRule H pub).row30.1
          (spC semRule root c1 c2Rule openRule vRule H pub)
          (oC semRule root c1 c2Rule openRule vRule H pub).row25
          (oC semRule root c1 c2Rule openRule vRule H pub).row26
          (oC semRule root c1 c2Rule openRule vRule H pub).row27
          (HonestStoredOpening.inactive (oC semRule root c1 c2Rule openRule vRule H pub))
          (HonestStoredOpening.polynomials (oC semRule root c1 c2Rule openRule vRule H pub))
          c1v c2v v sl n0 n1 n2 c0 ⟨row, h25⟩).symm
    · have hm := msg_front_causal semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2 row hi
      have hr : row = 25 ∨ row = 26 ∨ row = 27 ∨ row = 28 ∨ row = 29 ∨ row = 30 ∨ row = 31 ∨
          row = 32 := by omega
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [baseC_25, ← oOf_row25 (PfC semRule root c1 c2Rule openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl,
          (HonestStoredOpening.row25 root _ _ c1v c2v v sl n0 n1 n2 c0).symm⟩
      · rw [baseC_26, ← oOf_row26 (PfC semRule root c1 c2Rule openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl,
          (HonestStoredOpening.row26 root _ _ c1v c2v v sl n0 n1 n2 c0).symm⟩
      · rw [baseC_27, ← oOf_row27 (PfC semRule root c1 c2Rule openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.1.symm⟩
      · rw [baseC_28, ← oOf_row28 (PfC semRule root c1 c2Rule openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.2.1.symm⟩
      · rw [baseC_29, ← oOf_row29 (PfC semRule root c1 c2Rule openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.2.2.1.symm⟩
      · rw [baseC_30, ← oOf_row30 (PfC semRule root c1 c2Rule openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.2.2.2.1.symm⟩
      · rw [baseC_31, ← oOf_row31 (PfC semRule root c1 c2Rule openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.2.2.2.2.symm⟩
      · rw [baseC_32] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, rho_bytes _⟩

/-- `OpenRows` for the causal honest front. -/
theorem open_front_causal :
    OpenRows (S0 (preC semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2)) H pub
      (baseRuleCausal semRule root c1 c2Rule openRule vRule)
      (oC semRule root c1 c2Rule openRule vRule H pub) vRule := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prefix_free _ [] H pub _ 25 (by omega), baseC_25, oOf_row25]
  · rw [prefix_free _ [] H pub _ 26 (by omega), baseC_26, oOf_row26]
  · rw [prefix_free _ [] H pub _ 27 (by omega), baseC_27, oOf_row27]
  · rw [prefix_free _ [] H pub _ 28 (by omega), baseC_28, oOf_row28]
  · rw [prefix_free _ [] H pub _ 29 (by omega), baseC_29, oOf_row29]
  · rw [prefix_free _ [] H pub _ 30 (by omega), baseC_30, oOf_row30]
  · rw [prefix_free _ [] H pub _ 31 (by omega), baseC_31, oOf_row31]

/-- `SemRows` for the causal honest front, at the realized C2 word `c2C = c2Rule (PfC 2)`. -/
theorem sem_front_causal :
    SemRows (S0 (preC semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2)) H pub
      (baseRuleCausal semRule root c1 c2Rule openRule vRule) semRule root c1
      (c2C semRule root c1 c2Rule openRule vRule H pub) := by
  unfold SemRows
  intro i
  rw [baseC_sem semRule root c1 c2Rule openRule vRule _ i.val i.isLt]
  by_cases h2 : i.val = 2
  · have hp : prefixOf (S0 (preC semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2))
        H pub (baseRuleCausal semRule root c1 c2Rule openRule vRule) i.val =
        PfC semRule root c1 c2Rule openRule vRule H pub 2 := by
      rw [h2]
      exact prefix_free _ [] H pub _ 2 (by omega)
    rw [hp]
  · exact rowMessage_c2_irrel _ root c1 _ _ i h2

/-- All base-level facts for the causal honest front, at every oracle, off the row-31 event. -/
theorem base_front_causal (x : R0P.Public SemanticPublicWire.M31) (htag : pub.tag = 2)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hok : ¬ CompleteV2Row8.Row31Refused
      (chalAt [] H pub (baseRuleCausal semRule root c1 c2Rule openRule vRule) 31).1) :
    BaseFacts (preC semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2)
      (semC semRule root c1 c2Rule openRule vRule H pub) pub
      (baseRuleCausal semRule root c1 c2Rule openRule vRule)
      semRule root c1 (c2C semRule root c1 c2Rule openRule vRule H pub)
      (oC semRule root c1 c2Rule openRule vRule H pub) vRule rhoMsg H x where
  pre_len := HonestStoredRun.preCertificate_length ..
  parse := honest_parse root (oC semRule root c1 c2Rule openRule vRule H pub).row30.1
    (spC semRule root c1 c2Rule openRule vRule H pub)
    (oC semRule root c1 c2Rule openRule vRule H pub).row25
    (oC semRule root c1 c2Rule openRule vRule H pub).row26
    (oC semRule root c1 c2Rule openRule vRule H pub).row27
    (HonestStoredOpening.inactive (oC semRule root c1 c2Rule openRule vRule H pub))
    (HonestStoredOpening.polynomials (oC semRule root c1 c2Rule openRule vRule H pub))
    c1v c2v v sl n0 n1 n2
  pub_parse := hpub
  sem_rows := sem_front_causal semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2
  open_rows := open_front_causal semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2
  row32 := baseC_32 ..
  not_refused := by
    rw [chal_base _ [] H pub (baseRuleCausal semRule root c1 c2Rule openRule vRule)
      (baseRuleCausal semRule root c1 c2Rule openRule vRule) (fun _ _ _ => rfl) 31 (by omega)]
    exact hok
  wire := wire_front_causal semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2
    htag ⟨x, hpub⟩

include c1v c2v v sl n0 n1 n2 in
/-- Existence of an honest run for the causal front, at every oracle, off the row-31 event. -/
theorem honestW5_front_causal (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (q0 : Fin 1024 → EW)
    (htag : pub.tag = 2) (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hok : ¬ CompleteV2Row8.Row31Refused
      (chalAt [] H pub (baseRuleCausal semRule root c1 c2Rule openRule vRule) 31).1) :
    ∃ p q tr data, HonestW5 x w H p q tr data q0 :=
  honestW5_of_base D E _ _ pub _ semRule root c1
    (c2C semRule root c1 c2Rule openRule vRule H pub)
    (oC semRule root c1 c2Rule openRule vRule H pub) vRule rhoMsg H x
    (base_front_causal semRule root c1 c2Rule openRule vRule H pub c1v c2v v sl n0 n1 n2
      x htag hpub hok) w q0

end CausalRun

/-! ### 3. Old W5b front theorems recovered as constant-`c2Rule` instances -/

theorem wire_front_of_causal (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (htag : pub.tag = 2) (hpub : ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x) :
    WireRows H pub (S0 (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2))
      (baseRule semRule root c1 c2 openRule vRule)
      ⟨S0 (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2),
        semH semRule root c1 c2 openRule vRule H pub⟩ :=
  wire_front_causal semRule root c1 (fun _ => c2) openRule vRule H pub c1v c2v v sl n0 n1 n2 htag hpub

theorem honestW5_front_of_causal (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (q0 : Fin 1024 → EW)
    (htag : pub.tag = 2) (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hok : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub (baseRule semRule root c1 c2 openRule vRule) 31).1) :
    ∃ p q tr data, HonestW5 x w H p q tr data q0 :=
  honestW5_front_causal semRule root c1 (fun _ => c2) openRule vRule H pub c1v c2v v sl n0 n1 n2
    D E x w q0 htag hpub hok

/-! ### 4. Causal Merkle roots and authentication at any oracle, off the row-31 event -/

/-- Tree-0 Merkle root: depends only on `c1` and `s 0` (fixed before row 0). -/
def root0Of (H : Bytes → State) (c1 : Nat → C1) (s : Nat → Nat → State) : State :=
  HonestSparseTree.layer H
    (fun i => H (BinMerkle32Leaf.leafInput 0x71 (encodeC1 (c1 i)) (bytes (s 0 i)))) 18 0

/-- Tree-1 Merkle root: depends only on `c2` and `s 1` (committed at row 2). -/
def root1Of (H : Bytes → State) (c2 : Nat → C2) (s : Nat → Nat → State) : State :=
  HonestSparseTree.layer H
    (fun i => H (BinMerkle32Leaf.leafInput 0xf1 (encodeC2 (c2 i)) (bytes (s 1 i)))) 18 0

/-- Tree-2 Merkle root: depends only on `v` and `s 2` (committed at row 30). -/
def root2Of (H : Bytes → State) (v : Nat → Folded) (s : Nat → Nat → State) : State :=
  HonestSparseTree.layer H
    (fun i => H (BinMerkle32Leaf.leafInput 0x72 (encodeFolded (v i)) (bytes (s 2 i)))) 18 0

theorem root0Of_eq (H : Bytes → State) (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → State) :
    root0Of H c1 s = HonestSparseTree.layer H
      (fun i => H (HonestPackedOpenings.preimage c1 c2 v s 0 i)) 18 0 := rfl

theorem root1Of_eq (H : Bytes → State) (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → State) :
    root1Of H c2 s = HonestSparseTree.layer H
      (fun i => H (HonestPackedOpenings.preimage c1 c2 v s 1 i)) 18 0 := rfl

theorem root2Of_eq (H : Bytes → State) (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → State) :
    root2Of H v s = HonestSparseTree.layer H
      (fun i => H (HonestPackedOpenings.preimage c1 c2 v s 2 i)) 18 0 := rfl

theorem semOf_setRoot_causal (Pf : Nat → LiteralTranscript.Prefix)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r1Rule : LiteralTranscript.Prefix → State) :
    semOf Pf (fun P => HonestStoredRoots.setRoot (semRule P) (r1Rule P)) =
      HonestStoredRoots.setRoot (semOf Pf semRule) (r1Rule (Pf 2)) := by
  funext i
  dsimp only [semOf, HonestStoredRoots.setRoot]
  split_ifs with h
  · rw [h]
  · rfl

theorem oOf_setFolded_causal (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (r2Rule : LiteralTranscript.Prefix → State) :
    oOf Pf (fun P => HonestStoredRoots.setFoldedRoot (openRule P) (r2Rule P)) =
      HonestStoredRoots.setFoldedRoot (oOf Pf openRule) (r2Rule (Pf 30)) := rfl

/-- Shape lemma: avoids unfolding `HonestSparseTree.layer ... 18 0` when matching
`HonestStoredOpening.result` against `HonestStoredRoots.result`. -/
theorem result_setRoots_eq (r0 r1 r2 : State)
    (sp : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) :
    HonestStoredOpening.result r0
        (HonestStoredRoots.setRoot sp r1)
        (HonestStoredRoots.setFoldedRoot o r2)
        c1v c2v v sl n0 n1 n2 pairs =
      HonestStoredRoots.result r0 r1 r2 sp o c1v c2v v sl n0 n1 n2 pairs := rfl

/-- Causal honest run with Merkle authentication for arbitrary causal leaf rules `c2DataRule`
(committed at row 2) and `vDataRule` (committed at row 30). Returns the explicit `Choices`,
`Holds`, `parseSummed`, and `verifyMergedAll` witnesses, and exhibits `p` as
`HonestStoredOpening.result`. -/
theorem holds_authenticated_causal (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (x : R0P.Public SemanticPublicWire.M31)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (c1 : Nat → C1) (c2DataRule : LiteralTranscript.Prefix → Nat → C2)
    (vDataRule : LiteralTranscript.Prefix → Nat → Folded) (s : Nat → Nat → State) :
    let r0 := root0Of H c1 s
    let semAuth := fun P => HonestStoredRoots.setRoot (semRule P) (root1Of H (c2DataRule P) s)
    let openAuth := fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root2Of H (vDataRule P) s)
    let B := baseRuleCausal semAuth r0 c1w c2Rule openAuth vRule
    let Pf := prefixOf [] H pub B
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
      (pairs : Fin 6 → HonestCertificate.Pair)
      (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data EW) (c : Choices),
      let p := HonestStoredOpening.result r0 (semOf Pf semAuth) (oOf Pf openAuth)
        (c1Q q c1) (c2Q q (c2DataRule (Pf 2))) (vQ q (vDataRule (Pf 30))) (sQ q s) n0 n1 n2 pairs
      Holds c x H p q tr data ∧
      c.pub = pub ∧ c.base = B ∧ c.semRule = semAuth ∧ c.root = r0 ∧
      c.c1 = c1w ∧ c.c2 = c2Rule (Pf 2) ∧ c.o = oOf Pf openAuth ∧ c.vRule = vRule ∧
      AspisOneTx.parseSummed p.wire = some p ∧
      (eval H (AspisOneTx.verifyMergedAll p q)).2 = true := by
  intro r0 semAuth openAuth B Pf hok
  obtain ⟨q, hq⟩ := queries_ok D E [] H pub B 40 (by omega) _
    (baseC_31 semAuth r0 c1w c2Rule openAuth vRule _) hok
  set c2D := c2DataRule (Pf 2)
  set vD := vDataRule (Pf 30)
  obtain ⟨n0, n1, n2, hauth⟩ := authenticated_any H q
    (semOf Pf semRule) (oOf Pf openRule) c1 c2D vD s
  have hb := base_front_causal semAuth r0 c1w c2Rule openAuth vRule H pub
    (c1Q q c1) (c2Q q c2D) (vQ q vD) (sQ q s) n0 n1 n2 x htag hpub hok
  set pre := preC semAuth r0 c1w c2Rule openAuth vRule H pub
    (c1Q q c1) (c2Q q c2D) (vQ q vD) (sQ q s) n0 n1 n2 with hpre
  set sem := semC semAuth r0 c1w c2Rule openAuth vRule H pub with hsem
  set o := oC semAuth r0 c1w c2Rule openAuth vRule H pub with ho
  have hq' : OraclePortSelectedDraft.queries
      (AspisOneTx.take33 (erased D E (S0 pre) H pub B 40)) = some q := by
    rw [take33_base (S0 pre) [] H pub B B (fun _ _ _ => rfl) D E]
    exact hq
  set rhoV := chalVal (chalAt (S0 pre) H pub B 32)
  set data := dataOf (S0 pre) H pub B o semAuth ⟨S0 pre, sem⟩ q
  set F := natVec data.f
  set U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
  set pairs := pairsOf pre H pub F U B
  have hh := holds_mk D E pre sem pub B semAuth r0 c1w (c2Rule (Pf 2)) o vRule rhoMsg H x hb
    q rhoV data hq' rfl rfl
  obtain ⟨hparse, -, hall⟩ := hauth pairs
  have hp_roots : HonestStoredOpening.result r0 (semOf Pf semAuth) (oOf Pf openAuth)
        (c1Q q c1) (c2Q q c2D) (vQ q vD) (sQ q s) n0 n1 n2 pairs =
      HonestStoredRoots.result
        (HonestSparseTree.layer H (fun i => H (HonestPackedOpenings.preimage c1 c2D vD s 0 i)) 18 0)
        (HonestSparseTree.layer H (fun i => H (HonestPackedOpenings.preimage c1 c2D vD s 1 i)) 18 0)
        (HonestSparseTree.layer H (fun i => H (HonestPackedOpenings.preimage c1 c2D vD s 2 i)) 18 0)
        (semOf Pf semRule) (oOf Pf openRule)
        (c1Q q c1) (c2Q q c2D) (vQ q vD) (sQ q s) n0 n1 n2 pairs := by
    rw [semOf_setRoot_causal Pf semRule (fun P => root1Of H (c2DataRule P) s),
      oOf_setFolded_causal Pf openRule (fun P => root2Of H (vDataRule P) s),
      result_setRoots_eq]
    dsimp only [r0]
    rw [root0Of_eq H c1 c2D vD s, root1Of_eq H c1 c2D vD s, root2Of_eq H c1 c2D vD s]
  refine ⟨n0, n1, n2, pairs, q, _, data,
    mkChoices D E pre sem pub B semAuth r0 c1w (c2Rule (Pf 2)) o vRule rhoMsg rhoV,
    hh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hp_roots]
    exact hparse
  · rw [hp_roots]
    exact hall

/-- Bridge lemma: on every sampled query vector `q`, `vQ q` only reads folded leaves `< 65536`,
so `HonestFoldedPadded.foldedPadded w` agrees with `HonestWordPacking.folded w` on `vQ q`. -/
theorem vQ_foldedPadded (q : Fin 22 → Fin 262144) (w : LiteralTranscript.VWord) :
    vQ q (HonestFoldedPadded.foldedPadded w) = vQ q (HonestWordPacking.folded w) := by
  funext j
  exact HonestFoldedPadded.foldedPadded_of_lt w _ (by
    dsimp only [qv]
    have h := (q ⟨j % 22, Nat.mod_lt _ (by decide)⟩).isLt
    omega)

/-- Word-packed causal honest run with Merkle authentication: the stored `p` is definitionally
`PackedW10.result q r0 sp o c1w (c2Rule (Pf 2)) (vRule (Pf 30)) s n0 n1 n2 pairs`, enabling
simultaneous `Holds` and `OpeningW10.match_of_rows` / `MatchW9` on the same `p`. -/
theorem holds_authenticated_packed_causal
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (x : R0P.Public SemanticPublicWire.M31)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (s : Nat → Nat → State) :
    let r0 := root0Of H (HonestWordPacking.c1 c1w) s
    let semAuth := fun P => HonestStoredRoots.setRoot (semRule P)
      (root1Of H (HonestWordPacking.c2 (c2Rule P)) s)
    let openAuth := fun P => HonestStoredRoots.setFoldedRoot (openRule P)
      (root2Of H (HonestFoldedPadded.foldedPadded (vRule P)) s)
    let B := baseRuleCausal semAuth r0 c1w c2Rule openAuth vRule
    let Pf := prefixOf [] H pub B
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
      (pairs : Fin 6 → HonestCertificate.Pair)
      (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data EW) (c : Choices),
      let p := PackedW10.result q r0 (semOf Pf semAuth) (oOf Pf openAuth)
        c1w (c2Rule (Pf 2)) (vRule (Pf 30)) s n0 n1 n2 pairs
      Holds c x H p q tr data ∧
      c.pub = pub ∧ c.base = B ∧ c.semRule = semAuth ∧ c.root = r0 ∧
      c.c1 = c1w ∧ c.c2 = c2Rule (Pf 2) ∧ c.o = oOf Pf openAuth ∧ c.vRule = vRule ∧
      AspisOneTx.parseSummed p.wire = some p ∧
      (eval H (AspisOneTx.verifyMergedAll p q)).2 = true := by
  simpa only [PackedW10.result, vQ_foldedPadded] using
    holds_authenticated_causal D E x H pub htag hpub semRule c1w c2Rule openRule vRule
      (HonestWordPacking.c1 c1w) (fun P => HonestWordPacking.c2 (c2Rule P))
      (fun P => HonestFoldedPadded.foldedPadded (vRule P)) s

/-- `HonestW5` + Merkle authentication for the causal front, at every oracle, off row-31 refusal. -/
theorem honestW5_authenticated_causal (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (q0 : Fin 1024 → EW)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (c1 : Nat → C1) (c2DataRule : LiteralTranscript.Prefix → Nat → C2)
    (vDataRule : LiteralTranscript.Prefix → Nat → Folded) (s : Nat → Nat → State) :
    let r0 := root0Of H c1 s
    let semAuth := fun P => HonestStoredRoots.setRoot (semRule P) (root1Of H (c2DataRule P) s)
    let openAuth := fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root2Of H (vDataRule P) s)
    let B := baseRuleCausal semAuth r0 c1w c2Rule openAuth vRule
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
    ∃ p q tr data, HonestW5 x w H p q tr data q0 ∧
      (eval H (AspisOneTx.verifyMergedAll p q)).2 = true := by
  intro r0 semAuth openAuth B hok
  obtain ⟨n0, n1, n2, pairs, q, tr, data, c, hh, -, -, -, -, -, -, -, -, -, hall⟩ :=
    holds_authenticated_causal D E x H pub htag hpub semRule c1w c2Rule openRule vRule
      c1 c2DataRule vDataRule s hok
  exact ⟨_, q, tr, data, ⟨c, hh⟩, hall⟩

/-- Old `HonestAuthRunW5.honestW5_authenticated` recovered as the constant-rule instance. -/
theorem honestW5_authenticated_of_causal (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (q0 : Fin 1024 → EW)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State) :
    let root := fun kind => HonestSparseTree.layer H
      (fun i => H (HonestPackedOpenings.preimage c1 c2 v s kind i)) 18 0
    let B := baseRule (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) (root 0) c1w c2w
      (fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root 2)) vRule
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
    ∃ p q tr data, HonestW5 x w H p q tr data q0 ∧
      (eval H (AspisOneTx.verifyMergedAll p q)).2 = true :=
  honestW5_authenticated_causal D E x w q0 H pub htag hpub semRule c1w (fun _ => c2w)
    openRule vRule c1 (fun _ => c2) (fun _ => v) s

#print axioms baseRuleCausal_const
#print axioms rowMessage_c2_irrel
#print axioms wire_front_causal
#print axioms open_front_causal
#print axioms sem_front_causal
#print axioms base_front_causal
#print axioms honestW5_front_causal
#print axioms wire_front_of_causal
#print axioms honestW5_front_of_causal
#print axioms semOf_setRoot_causal
#print axioms oOf_setFolded_causal
#print axioms holds_authenticated_causal
#print axioms holds_authenticated_packed_causal
#print axioms honestW5_authenticated_causal
#print axioms honestW5_authenticated_of_causal
end AspisRefine.HonestFrontCausalW13
