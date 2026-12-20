import E2EPortHG1MorningCallerImage
import E2EPoolCostF

/-! Tie the counted extractor inputs to the original campaign submission,
recorded commitment cuts and sampled coins. -/

set_option autoImplicit false

noncomputable section

namespace AspisE2E.PortH.G1.CountedExtraction

open Aeneas Aeneas.Std AspisX1 AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisRefine AspisRefine.Stage2
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustEmb
open AspisE2E.Close AspisE2E.CostK AspisE2E.ExtractorCost AspisE2E.PoolCostF
open AspisE2E.PortH.G1.CallerImage

attribute [local irreducible] extractP GSByteJointSpendExtractor.extract R0P.poseidonPermutation

abbrev CampaignSubmission := Submission Bytes State EntryContext Bool

private def instanceFor (pub : RawCutProverCompiler.Public)
    (words : CanonicalCutEnrichedTranscript.Words) (coins : GSConcreteByteDecoderBank.RawCoins) :
    Option SpendInstance :=
  (SemanticPublicWire.parsePublic pub.pubBytes).map fun decoded =>
    ⟨decoded, LiteralTypedWords.word ExactBaseProjection.embed
      (algebraMap QM31Exact AspisWideTower.WideExact) words.c1 words.c2,
      fun _ => words.final, coins⟩

/-- Read the very same note-extractor inputs used by the canonical caller
image, preserving the recorded cut log and the supplied coin tape. -/
def instanceUsingInputs (D : LiteralByteProtocol.Decoder)
    (r : CampaignSubmission) (coins : GSConcreteByteDecoderBank.RawCoins) :
    Result (Option SpendInstance) := do
  let preflight ← callerInputs r.context
  match preflight with
  | .Err _ => .ok none
  | .Ok (_, pub, proof) =>
      let image ← imageFromInputs pub proof
      .ok (image.bind fun i => instanceFor i.statement
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (r.log, (i, r.reply)))) coins)

def instanceExtract (s : SpendInstance) : Option Wspend :=
  GSByteJointSpendExtractor.extract s.pub s.W s.V s.coins

theorem instanceExtract_eq (s : SpendInstance) :
    instanceExtract s = GSByteJointSpendExtractor.extract s.pub s.W s.V s.coins :=
  @Eq.refl (Option Wspend) (GSByteJointSpendExtractor.extract s.pub s.W s.V s.coins)

def instanceOutcome (input : Option SpendInstance) : Option Wspend :=
  input.bind instanceExtract

theorem instanceOutcome_some (s : SpendInstance) :
    instanceOutcome (some s) = instanceExtract s :=
  Option.bind_some s instanceExtract

/-- Pair the extractor outcome with the charge of its counted mirror on
the same instance. The existing `extractP_fst` identifies the outcome. -/
def countedRun (input : Option SpendInstance) : Option Wspend × Nat :=
  (instanceOutcome input, extCount input)

private theorem countedRun_for (pub : RawCutProverCompiler.Public)
    (words : CanonicalCutEnrichedTranscript.Words) (coins : GSConcreteByteDecoderBank.RawCoins) :
    instanceOutcome (instanceFor pub words coins) =
      AspisRR.RoundKS83.extractWords pub words coins := by
  unfold instanceFor AspisRR.RoundKS83.extractWords
  cases SemanticPublicWire.parsePublic pub.pubBytes <;> rfl

theorem countedRun_charge (input : Option SpendInstance) :
    (countedRun input).2 = extCount input := rfl

/-- On the successful preflight path, the counted instance returns the
identical witness, including when extraction returns none. -/
theorem instanceUsingInputs_matches (D : LiteralByteProtocol.Decoder) (d : Input)
    (r : CampaignSubmission) (coins : GSConcreteByteDecoderBank.RawCoins)
    (admitted : EntryImage r.context (callerImage d r.context)) :
    ∃ input, instanceUsingInputs D r coins = .ok input ∧
      instanceOutcome input = extractOut D d r coins ∧
      ∀ s, input = some s →
        SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some s.pub := by
  have original := extractUsingInputs_eq D d r coins admitted
  obtain ⟨s, pub, proof, preflight, statement, parsed, pubOk, parsedOk, _, publicEq, _⟩ := admitted
  have called : callerInputs r.context = .ok (.Ok (s, pub, proof)) := preflight
  let canonical : Input :=
    ⟨statement, Messages.baseMsgs (codecModelBytes proof) parsed, codecModelBytes proof⟩
  have built : imageFromInputs pub proof = .ok (some canonical) := by
    simp only [imageFromInputs, pubOk, bind_ok, Option.bind_some, parsedOk, Option.map_some, canonical]
  let words := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
    (view (r.log, (canonical, r.reply)))
  refine ⟨instanceFor canonical.statement words coins, ?_, ?_, ?_⟩
  · simp only [instanceUsingInputs, called, bind_ok, built, Option.bind_some, words]
  · rw [countedRun_for]
    unfold extractUsingInputs at original
    simp only [called, bind_ok, built, Option.bind_some] at original
    exact Result.ok_injective original
  · intro input selected
    rw [publicEq]
    change SemanticPublicWire.parsePublic canonical.statement.pubBytes = some input.pub
    unfold instanceFor at selected
    cases known : SemanticPublicWire.parsePublic canonical.statement.pubBytes with
    | none => simp only [known, Option.map_none, reduceCtorEq] at selected
    | some decoded =>
      rw [known, Option.map_some] at selected
      exact congrArg (fun s => some s.pub) (Option.some.inj selected)

/-- The counted row matches the original extraction output and decoded
public of an accepted occurrence, and is absent after a rejected reply. -/
def InstanceMatches (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) (r : CampaignSubmission)
    (input : Option SpendInstance) : Prop :=
  (r.reply = true → instanceOutcome input = extractOut D d r coins ∧
    ∀ s, input = some s →
      SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some s.pub) ∧
  (r.reply = false → input = none)

/-- Resolve every accepted verifier occurrence at the campaign's own H and
coins. Failed occurrences keep a position and incur no extraction call. -/
def acceptedInstances (D : LiteralByteProtocol.Decoder) (coins : GSConcreteByteDecoderBank.RawCoins) :
    List CampaignSubmission → Result (List (Option SpendInstance))
  | [] => .ok []
  | r :: tail => do
      let input ← if r.reply then instanceUsingInputs D r coins else .ok none
      let rest ← acceptedInstances D coins tail
      .ok (input :: rest)

private theorem acceptedInstances_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) (runs : List CampaignSubmission)
    (admitted : ∀ r ∈ runs, r.reply = true → EntryImage r.context (callerImage d r.context)) :
    ∃ inputs, acceptedInstances D coins runs = .ok inputs ∧
      List.Forall₂ (InstanceMatches D d coins) runs inputs ∧
      (inputs.map extCount).sum ≤ 8000 * runs.length := by
  induction runs with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons r tail ih =>
      obtain ⟨rest, ran, related, total⟩ := ih
        (fun s mem ok => admitted s (List.mem_cons_of_mem _ mem) ok)
      cases reply : r.reply
      · refine ⟨none :: rest, ?_, .cons ⟨by simp [reply], fun _ => rfl⟩ related, ?_⟩
        · simp only [acceptedInstances, reply, Bool.false_eq_true, ite_false, bind_ok, ran]
        · simp only [List.map_cons, List.sum_cons, List.length_cons, extCount, extBounded,
            Nat.zero_add] at *
          omega
      · obtain ⟨input, preflight, correct, parsed⟩ := instanceUsingInputs_matches D d r coins
          (admitted r List.mem_cons_self reply)
        refine ⟨input :: rest, ?_, .cons ⟨fun _ => ⟨correct, parsed⟩, by simp [reply]⟩ related, ?_⟩
        · simp only [acceptedInstances, reply, ite_true, bind_ok, preflight, ran]
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          have bound := extCount_le input
          omega

/-- The supplied model log and original reply at each campaign occurrence
derive the corresponding counted instance. The bound counts all list
positions, preserving repeated contexts. -/
theorem campaignAcceptedInstances_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    let runs := campaignRunsV D d adv k H
    ∃ inputs, acceptedInstances D coins runs = .ok inputs ∧
      List.Forall₂ (InstanceMatches D d coins) runs inputs ∧
      (inputs.map extCount).sum ≤ 8000 * runs.length := by
  classical
  dsimp only
  apply acceptedInstances_exact
  intro r member accepted
  have verdict : rustVerdict H r.context = true := (campaignRunsV_reply D d adv k H r member).symm.trans accepted
  unfold rustVerdict at verdict
  obtain ⟨input, run⟩ := of_decide_eq_true verdict
  have admitted := rustAccepts_entryImage r.context H input run
  apply callerImage_spec
  unfold callerFilter
  exact decide_eq_false (by
    intro none
    exact none ⟨input, admitted⟩)

#print axioms instanceUsingInputs_matches
#print axioms countedRun_charge
#print axioms campaignAcceptedInstances_exact

end AspisE2E.PortH.G1.CountedExtraction
