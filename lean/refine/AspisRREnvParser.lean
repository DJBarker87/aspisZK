import AspisRREnvCore
import RplPremB2aSourceCodec
import AspisRRBlitzEventNoDelivery
import AspisRRKS22Clean

/-! Soundness-lane source parser instantiation (`realSourceParser`):
- `V = Vsrc = ManySpend.RplPrem.B2a.sourceParser (fun p => [p.nullifier])`
- `hVsrc` by `rfl`
- `parser : ParserByBytes realSourceParser` via `ManySpend.RplPrem.B2a.source_codec`
- Non-vacuity:
  (a) `realSourceParser.nullifiers s = [s.nullifier]` (non-empty, exact statement nullifier,
      discharging `SingleInputParser realSourceParser`);
  (b) Every publication accepted by `verifyI D (toInput parse p)` against any oracle `K`
      parses under `realSourceParser` (`realSourceParser_parses_accepted`);
  (c) Every tag-2 statement constructed by `SelectedTranscriptParams.publicStatement`
      (as published for real payments) has `tag = 2` and parses to its exact semantic
      public object (`realSourceParser_parses_source_public`). -/

set_option autoImplicit false
noncomputable section
open Classical

namespace AspisRREnv

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisRR.RealStatement AspisRR.RealCoupling AspisRR.RealKSBridge
open AspisRR.BlitzB2aW2 (ParserByBytes)

/-- Concrete parsed statement type (`R0P.Public M31`). -/
abbrev RealStatementTy := ManySpend.RplPrem.B2a.ParsedPublic

/-- Concrete nullifier type (`R0P.Digest M31`, matching `AspisRR.BlitzEvent.Theft.Digest`). -/
abbrev RealNullifierTy := R0P.Digest AspisR1.SemanticPublicWire.M31

/-- The concrete source parser with the statement's real nullifier `[p.nullifier]`,
lifting `ManySpend.RplPrem.B2a.sourceParser (fun p => [p.nullifier])` into
`AspisRR.RealStatement.PublicParser` (identical `.parse` and `.nullifiers` fields). -/
def realSourceParser :
    PublicParser AspisRR.Public RealStatementTy RealNullifierTy where
  parse x := AspisR1.SemanticPublicWire.parsePublic x.pubBytes
  nullifiers p := [p.nullifier]

theorem realSourceParser_eq_sourceParser_parse (x : AspisRR.Public) :
    realSourceParser.parse x =
      (ManySpend.RplPrem.B2a.sourceParser (fun p => [p.nullifier])).parse x := rfl

theorem realSourceParser_eq_sourceParser_nullifiers (s : RealStatementTy) :
    realSourceParser.nullifiers s =
      (ManySpend.RplPrem.B2a.sourceParser (fun p => [p.nullifier])).nullifiers s := rfl

theorem realSourceParser_hVsrc :
    realSourceParser = realSourceParser := rfl

theorem realSourceParser_byBytes :
    ParserByBytes realSourceParser := by
  intro x y h
  simp only [realSourceParser, h]

theorem realSourceParser_parse_eq (x : AspisRR.Public) :
    realSourceParser.parse x = AspisR1.SemanticPublicWire.parsePublic x.pubBytes := rfl

theorem realSourceParser_nullifiers_eq (s : RealStatementTy) :
    realSourceParser.nullifiers s = [s.nullifier] := rfl

theorem realSourceParser_nullifiers_nonempty (s : RealStatementTy) :
    realSourceParser.nullifiers s ≠ [] :=
  List.cons_ne_nil _ _

theorem realSourceParser_singleInput :
    AspisRR.BlitzEvent.SingleInputParser realSourceParser :=
  fun _ s hs => ⟨s, hs, rfl⟩

/-- Non-vacuity on EVERY verifier-accepted publication (against any oracle `K`,
including any patched effective oracle): acceptance of `verifyI D (toInput parse p)`
forces `realSourceParser.parse p.statement = some s` with non-empty nullifier list `[s.nullifier]`. -/
theorem realSourceParser_parses_accepted (D : Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (K : Bytes → State) (p : ManySpend2.AspisPublication.Publication)
    (hacc : (progRun K (verifyI D (ManySpend.RplPrem.toInput parse p))).1 = true) :
    ∃ s : RealStatementTy,
      realSourceParser.parse p.statement = some s ∧
      realSourceParser.nullifiers s = [s.nullifier] ∧
      realSourceParser.nullifiers s ≠ [] := by
  have hveq : (eval K (AspisR33.HitMass.verifier D dsep (ManySpend.RplPrem.toInput parse p))).2 = true := by
    have h := congrArg Prod.fst (progRun_toHC K (AspisR33.HitMass.verifier D dsep (ManySpend.RplPrem.toInput parse p)))
    exact h.symm.trans hacc
  have ha : (eval K (AspisR33.HitMass.original D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode)
      (.done (ManySpend.RplPrem.toInput parse p)))).2.2 = true := by
    simpa only [AspisR33.HitMass.original, AspisV8R19.OracleProgramOps.eval_bind, eval] using hveq
  obtain ⟨p0, q, i, _, _, _, hin, _⟩ :=
    AspisRR.RoundKS22.accepted_details AspisRR.RoundKS14.separatedNode D
      (.done (ManySpend.RplPrem.toInput parse p)) K ha
  by_cases hf : ∃ i0, AspisR1.D0InstanceAdmission.Fields
      (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done (ManySpend.RplPrem.toInput parse p)) K)) i0
  · obtain ⟨i0, hi0⟩ := hf
    have hp := hi0.1
    simp only [AspisOneTx.take33, AspisR33.Run.reached40, AspisR33.Run.input,
      AspisR1.LiteralTranscript.erasePrefix, AspisR33.transcript_statement,
      eval, ManySpend.RplPrem.toInput] at hp
    exact ⟨i0.decoded, hp, rfl, List.cons_ne_nil _ _⟩
  · simp [AspisR1.OraclePortStoredDecisionDraftC4.input, hf] at hin

/-- Non-vacuity on statements of tag 2 produced by `SelectedTranscriptParams.publicStatement`
(the real honest payment statement constructor): `tag = 2`, `realSourceParser.parse` returns
`some pub`, and `realSourceParser.nullifiers pub = [pub.nullifier] ≠ []`. -/
theorem realSourceParser_parses_source_public
    (bytes : List AspisR1.SemanticPublicWire.Byte)
    (pub : RealStatementTy)
    (hparse : AspisR1.SemanticPublicWire.parsePublic bytes = some pub) :
    (AspisR1.SelectedTranscriptParams.publicStatement bytes pub hparse).tag = 2 ∧
    realSourceParser.parse (AspisR1.SelectedTranscriptParams.publicStatement bytes pub hparse) = some pub ∧
    realSourceParser.nullifiers pub = [pub.nullifier] ∧
    realSourceParser.nullifiers pub ≠ [] :=
  ⟨ManySpend.RplPrem.B2a.source_public_tag bytes pub hparse, hparse, rfl, List.cons_ne_nil _ _⟩

end AspisRREnv
end

#check @AspisRREnv.realSourceParser
#check @AspisRREnv.realSourceParser_hVsrc
#check @AspisRREnv.realSourceParser_byBytes
#check @AspisRREnv.realSourceParser_singleInput
#check @AspisRREnv.realSourceParser_parses_accepted
#check @AspisRREnv.realSourceParser_parses_source_public
#print axioms AspisRREnv.realSourceParser_byBytes
#print axioms AspisRREnv.realSourceParser_singleInput
#print axioms AspisRREnv.realSourceParser_parses_accepted
#print axioms AspisRREnv.realSourceParser_parses_source_public
