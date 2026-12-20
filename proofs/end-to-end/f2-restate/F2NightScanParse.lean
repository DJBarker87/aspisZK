import F2CountExtScan

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisR1 AspisR1.SpendRelation AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisPool.AlgorithmicCircleDecoderV7
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisRRFastDec
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)

attribute [local irreducible] SemanticPublicWire.parsePublic recoveredWords Bank.run literalExtractQ

set_option linter.auxLemma false
variable {Publication : Type} (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication)

theorem extFastQ_parse_none
    (h : SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes = none) :
    extFastQ toIn D interp hok coins t pub = .ret none := by
  simp only [extFastQ, h]

private theorem scanMatchSome {T : Type} (parsed : Option (R0P.Public M31Exact))
    (decoded : R0P.Public M31Exact) (noResult : T) (yesResult : R0P.Public M31Exact → T)
    (h : parsed = some decoded) :
    extFastQ.match_2 (fun _ => T) parsed (fun _ => noResult) yesResult = yesResult decoded := by
  cases h
  rfl

theorem extFastQ_parse_some (decoded : R0P.Public M31Exact)
    (h : SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes = some decoded) :
    extFastQ toIn D interp hok coins t pub =
      let W := recoveredWords toIn D t pub
      extFastQ.match_1 (fun _ => PermQ M31Exact (Option Wspend))
        (Bank.run interp hok W coins) (fun _ => .ret none)
        (fun out => literalExtractQ decoded W (Bank.decodedLists W out)) := by
  exact scanMatchSome _ decoded (.ret none) (fun decoded =>
    let W := recoveredWords toIn D t pub
    extFastQ.match_1 (fun _ => PermQ M31Exact (Option Wspend))
      (Bank.run interp hok W coins) (fun _ => .ret none)
      (fun out => literalExtractQ decoded W (Bank.decodedLists W out))) h

#print axioms extFastQ_parse_none
#print axioms extFastQ_parse_some

end AspisE2E.F2Night
