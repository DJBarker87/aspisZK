import AspisHonestFrontW5
import AspisHonestWalletHonest
import R1SemanticPublicWireSurjective
import R1SemanticPublicWireRoundTrip

/-! W5b, part 3 (1 December 2026): non-vacuity of `HonestW5` for every wallet-honest `(x, w)`,
and exactly where it cannot hold.

- `exists_public`: every canonical statement whose pair index is below 2^64 has public bytes
  with the model tag that parse to it (`SemanticPublicWireSurjective.exists_wire`,
  `parsePublic_encode`).
- `honestW5_wallet`: for every `(x, w)` with `WalletHonest x w` and `x.nextPairIndex < 2^64`,
  every oracle `H`, decoder/extractor, prover rules and opening region, there is a public `pub`
  (tag 2, bytes parsing to `x`) such that, off the row-31 refusal of the run of those rules at
  `H`, `HonestW5 x w H p q tr data q0` is inhabited (AspisHonestFrontW5.honestW5_front).

Where it cannot hold, both proved:
- `honestW5_empty_of_index`: if `2^64 ≤ x.nextPairIndex`, `HonestW5 x w ..` is empty at every
  oracle (no bytes parse to such an `x`: `parse_index_bound`). `WalletHonest` and `Rspend` do not
  bound `nextPairIndex` (a `Nat` in `R0P.Public`; the Rust field is a u64). This is the same for
  the completeness premise `parsePublic tr.statement.pubBytes = some x` of `arithmetic_complete`
  and of the CompleteV2 statement: finding F-W5b-1 in RECORD-W5B.
- `honestW5_empty_zero`: at the all-zero oracle, `HonestW5` is empty for every `x` (its row-31
  reply is always the refusal, `CompleteV2Row8.event_nonempty`). So "inhabited at every oracle"
  is false as a literal statement; the exception is the counted row-31 event, which `Holds`
  contains as a clause, not a new loss.
Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestNonVacuousW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open MixedLeafEncoding FoldedLeafCodec
open AspisAcceptance (EW)
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestRunW5 HonestFrontW5

/-- Every parsed statement has its pair index below 2^64. -/
theorem parse_index_bound (bytes : List SemanticPublicWire.Byte)
    (x : R0P.Public SemanticPublicWire.M31) (h : SemanticPublicWire.parsePublic bytes = some x) :
    x.nextPairIndex < 2^64 := by
  unfold SemanticPublicWire.parsePublic at h
  split at h
  next => contradiction
  next =>
    cases hd : SemanticPublicWire.decode bytes with
    | none => simp [hd] at h
    | some wire =>
      simp only [hd] at h
      change (if PublicOptionShape.check (SemanticPublicWire.toPublic wire) = true
        then some (SemanticPublicWire.toPublic wire) else none) = some x at h
      split at h
      next =>
        have hp := Option.some.inj h
        rw [← hp]
        exact SemanticPublicWire.toPublic_index_bound wire
      next => contradiction

/-- HonestW5 is empty for a statement whose pair index is at least 2^64 (finding F-W5b-1). -/
theorem honestW5_empty_of_index (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hx : 2^64 ≤ x.nextPairIndex) (H : Bytes → State) (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data EW) (q0 : Fin 1024 → EW) :
    ¬ HonestW5 x w H p q tr data q0 := by
  rintro ⟨c, h⟩
  have := parse_index_bound _ _ h.pub_parse
  omega

/-- HonestW5 is empty at the all-zero oracle: the row-31 reply is always the refusal. -/
theorem honestW5_empty_zero (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (data : MatchingSupport.Data EW) (q0 : Fin 1024 → EW) :
    ¬ HonestW5 x w (fun _ => (fun _ => 0 : State)) p q tr data q0 := by
  rintro ⟨c, h⟩
  apply h.not_refused
  have hm : LiteralTranscript.erase
      (msgAt (c.S (fun _ => (fun _ => 0 : State)) data q) (fun _ => (fun _ => 0 : State)) c.pub
        (c.st data q) 31) = .payload (OpeningRecordCodec.message c.o.row31) := by
    rw [msgAt_off33 _ _ _ _ 31 (by omega), h.open_rows.r31]
    rfl
  show CompleteV2Row8.Row31Refused (eval (fun _ => (fun _ => 0 : State))
    (LiteralByteSampler.samp 31 _ (msgAt (c.S (fun _ => (fun _ => 0 : State)) data q)
      (fun _ => (fun _ => 0 : State)) c.pub (c.st data q) 31)).toProgram).2.1
  rw [value_unified, hm]
  exact CompleteV2Row8.event_nonempty SelectedTranscriptParams.params hD _ _

/-- Public bytes with the model tag for every canonical statement with a u64 pair index. -/
theorem exists_public (x : R0P.Public SemanticPublicWire.M31)
    (hc : PublicOptionShape.canonical x) (hi : x.nextPairIndex < 2^64) :
    ∃ pub : LiteralTranscript.Public,
      pub.tag = 2 ∧ SemanticPublicWire.parsePublic pub.pubBytes = some x := by
  obtain ⟨wire, hw⟩ := SemanticPublicWireSurjective.exists_wire x hc hi
  have hp : SemanticPublicWire.parsePublic (SemanticPublicWire.encode wire) = some x := by
    rw [← hw]
    exact SemanticPublicWireRoundTrip.parsePublic_encode wire (by rw [hw]; exact hc)
  exact ⟨SelectedTranscriptParams.publicStatement _ x hp, rfl, hp⟩

/-- NON-VACUITY for every wallet-honest `(x, w)` with a u64 pair index, at every oracle, off the
counted row-31 event of the run. -/
theorem honestW5_wallet (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : HonestWallet.WalletHonest x w) (hi : x.nextPairIndex < 2^64)
    (H : Bytes → State) (q0 : Fin 1024 → EW)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :
    ∃ pub : LiteralTranscript.Public,
      pub.tag = 2 ∧ SemanticPublicWire.parsePublic pub.pubBytes = some x ∧
      (¬ CompleteV2Row8.Row31Refused
          (chalAt [] H pub (baseRule semRule root c1 c2 openRule vRule) 31).1 →
        ∃ p q tr data, HonestW5 x w H p q tr data q0) := by
  obtain ⟨pub, htag, hpub⟩ := exists_public x hw.1.1 hi
  exact ⟨pub, htag, hpub, fun hok => honestW5_front semRule root c1 c2 openRule vRule H pub
    c1v c2v v sl n0 n1 n2 D E x w q0 htag hpub hok⟩

#print axioms parse_index_bound
#print axioms honestW5_empty_of_index
#print axioms honestW5_empty_zero
#print axioms exists_public
#print axioms honestW5_wallet
end AspisRefine.HonestNonVacuousW5
