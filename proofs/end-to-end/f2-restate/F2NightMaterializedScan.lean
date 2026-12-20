import F2NightScanParse
import F2NightCloseCost

/-! The materialized bank supplies the original checked query tree and its
distance-filter work at the original parser, words, and tape. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisR1 AspisR1.SpendRelation AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisPool.AlgorithmicCircleDecoderV7
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery AspisRRFastDec
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)

abbrev CheckedTree := PermQ M31Exact (Option Wspend)

def checkedClose (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option CloseBank) :
    CheckedTree × (Nat × Nat) :=
  match parsed with
  | none => (.ret none, 0, 0)
  | some decoded =>
    let out := bank ()
    ((out.map fun lanes => literalExtractQ decoded W (fun lane => (closeLane lanes lane).1)).getD
      (.ret none), closeBankTotals out)

attribute [local irreducible] SemanticPublicWire.parsePublic recoveredWords Bank.run
  literalExtractQ materializeRootBank materializeCloseBank closeBankTotals

def materializedExt {Publication : Type} (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    CheckedTree × (Nat × Nat) :=
  let W := recoveredWords toIn D t pub
  checkedClose (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => (materializeRootBank interp hok W coins).map (materializeCloseBank W))

-- Keep the concrete bank evaluator opaque in the matcher equation.
set_option linter.auxLemma false in
private theorem bankMatch {T : Type} (bank : Option Bank.BankResults)
    (failure : T) (success : Bank.BankResults → T) :
    (bank.map success).getD failure =
      extFastQ.match_1 (fun _ => T) bank (fun _ => failure) success := by
  cases bank <;> rfl

variable {Publication : Type} (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication)

set_option linter.auxLemma false in
private theorem checkedClose_matches (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option CloseBank)
    (legacy : Option Bank.BankResults)
    (h : ∀ decoded,
      (bank ()).map (fun lanes => literalExtractQ decoded W (fun lane => (closeLane lanes lane).1)) =
        legacy.map (fun out => literalExtractQ decoded W (Bank.decodedLists W out))) :
    (checkedClose parsed W bank).1 =
      extFastQ.match_2 (fun _ => PermQ M31Exact (Option Wspend)) parsed (fun _ => .ret none)
        (fun decoded => extFastQ.match_1 (fun _ => PermQ M31Exact (Option Wspend)) legacy (fun _ => .ret none)
          (fun out => literalExtractQ decoded W (Bank.decodedLists W out))) := by
  cases parsed with
  | none => rfl
  | some decoded =>
    exact (congrArg (fun out : Option CheckedTree => out.getD (.ret none)) (h decoded)).trans
      (bankMatch legacy (.ret none) (fun out => literalExtractQ decoded W (Bank.decodedLists W out)))

set_option linter.auxLemma false in
private theorem materializedExt_match :
    (materializedExt toIn D interp hok coins t pub).1 =
      extFastQ.match_2 (fun _ => PermQ M31Exact (Option Wspend))
        (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) (fun _ => .ret none)
        (fun decoded =>
          let W := recoveredWords toIn D t pub
          extFastQ.match_1 (fun _ => PermQ M31Exact (Option Wspend)) (Bank.run interp hok W coins)
            (fun _ => .ret none) (fun out => literalExtractQ decoded W (Bank.decodedLists W out))) := by
  exact checkedClose_matches (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes)
    (recoveredWords toIn D t pub)
    (fun _ => (materializeRootBank interp hok (recoveredWords toIn D t pub) coins).map
      (materializeCloseBank (recoveredWords toIn D t pub)))
    (Bank.run interp hok (recoveredWords toIn D t pub) coins)
    (materialized_close_scan interp hok (recoveredWords toIn D t pub) coins)

theorem materializedExt_tree :
    (materializedExt toIn D interp hok coins t pub).1 = extFastQ toIn D interp hok coins t pub := by
  exact (materializedExt_match toIn D interp hok coins t pub).trans
    (extFastQ.eq_1 toIn D interp hok coins t pub).symm

theorem materializedExt_work :
    let cost := (materializedExt toIn D interp hok coins t pub).2
    cost.1 ≤ 29 * 112 ∧ cost.2 ≤ 29 * (112 * 1048576) := by
  unfold materializedExt
  generalize SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes = parsed
  cases parsed with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some decoded => exact materialized_close_work interp hok _ coins

#print axioms materializedExt_tree
#print axioms materializedExt_work

end AspisE2E.F2Night
