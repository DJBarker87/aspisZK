import joint.Limits
import joint.ReplayInstance
import joint.Witness96

noncomputable section
namespace V2Model.B3.Together.Referee2
open V2Model.B3.Together
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 768

local notation "N0" => (2^20 : ℕ)
local notation "Q0" => (2^96 : ℕ)
local notation "K0" => (2^40 : ℕ)
local notation "U0" => D1Route.Concrete.auxiliary

/-- `price 128` uses the linear attack-work curve and sits strictly below 126
work-normalised bits (and strictly below 128 work-normalised bits). -/
theorem probe2_price128_bracket :
    price 128 = ceiling (workDesign 128) N0 N0 Q0 K0 Q0 U0 N0 ∧
    (1 : ℝ) / 2^30 < price 128 ∧
    price 128 < (627574220 : ℝ) / 10^9 / 2^29 :=
  ⟨rfl, prices.1, prices.2.1⟩

/-- `price 155` dominates `idealPrice` and sits below `659001300 / 10^9 / 2^37`. -/
theorem probe2_price155_dominates_ideal :
    idealPrice ≤ price 155 ∧
    price 155 < (659001300 : ℝ) / 10^9 / 2^37 ∧
    idealPrice < (659000014 : ℝ) / 10^9 / 2^37 :=
  ⟨idealPrice_le_price155, prices.2.2.1, prices.2.2.2⟩

/-- `JOINT2.md` left `ReplayInstance` standalone: it checks non-degeneracy of the
two PIN-4 proofs, nonzero change, distinct nullifiers, and distinct-origin claim.
Note also `Replay.ledger_conserved` sums to 1,363 by double-counting change note
`C1` (363) on both sides; true pool-wide conservation is 1,000 = 600 + 250 + 76 + 37 + 37. -/
theorem probe2_replay_nondegenerate_and_pool_conservation :
    (∀ i : Fin 2, (D1Replay.offers i).proof.length = 65372 ∧
      (D1Replay.offers i).proof ≠ [] ∧
      V2.Campaign.Pin3.accepts 2535 D1Replay.tr (D1Replay.offers i)) ∧
    (∀ i : Fin 2, (Replay.extract i).isSome = true) ∧
    (Replay.transferEntry.wit.changeValue.val = 363 ∧
      Replay.withdrawalEntry.wit.changeValue.val = 76) ∧
    (Replay.ledger.spends.map fun e => e.wit.inputValue.val).sum = 1363 ∧
    Replay.depositA.value.val =
      Replay.transferEntry.wit.outputValue.val +
      Replay.withdrawalEntry.wit.outputValue.val +
      Replay.withdrawalEntry.wit.changeValue.val +
      Replay.transferEntry.pub.feeAmount.val +
      Replay.withdrawalEntry.pub.feeAmount.val ∧
    Replay.depositA.value.val = 1000 ∧
    Replay.distinctClaim.a.origin ≠ Replay.distinctClaim.b.origin ∧
    ¬ NullifierHashCR_24 Replay.distinctClaim.pair := by
  refine ⟨fun i => ?_, fun i => ?_, ⟨rfl, rfl⟩, by decide, by decide, by decide, ?_, ?_⟩
  · have hlen := Replay.replayed_acceptance_and_extraction.2.2.1 i
    exact ⟨hlen, fun h => by rw [h] at hlen; exact absurd hlen (by decide),
      Replay.replayed_acceptance_and_extraction.2.1 i⟩
  · fin_cases i <;> rfl
  · exact Replay.distinctClaim_nontrivial.2.2.1
  · exact Replay.distinctClaim_nontrivial.2.2.2.2.2.1

/-- `Witness96` establishes logical satisfiability of `joint96`'s type signature
modulo `hnoJointCol` and `hnoOpenCol`, yet sets `accept := False`, `slots := []`,
`extract := none`, uses a self-pair `mkReport`, and uses zero-change `Build.wTraceLog`. -/
theorem probe2_witness96_vacuous_flags (x : Keys N0) (z : Sample N0 N0 1) :
    (∀ tr a, ¬ (Witness96.mkGame N0 K0 le_rfl).accept tr a) ∧
    (Witness96.mkPool N0 K0 le_rfl).slots x (Witness96.mkSeen N0 (z.2.2 0)) = [] ∧
    (∀ b sw i, (Witness96.mkBatch N0 K0 le_rfl).extract b sw i = none) ∧
    (Witness96.mkReport N0 z).a.origin = (Witness96.mkReport N0 z).b.origin ∧
    ¬ Build.passesChange (Build.wTraceLog (x 0)) :=
  ⟨fun _ _ h => h, rfl, fun _ _ _ => rfl, rfl, Build.rejected (x 0)⟩

/-- Because `b3model/Bridge.lean`'s `entriesOfAir` returns only `∃ E, BoundEntries g R E`,
we can alter `defaultEntry` to any `SpendEntryB3` on unaccepted indices without
violating `BoundEntries`. Thus `openCol` cannot be reduced to `mkUnused` from the
signature of `entriesOfAir` alone. -/
theorem probe2_entriesOfAir_unconstrained_fallback (alt : SpendEntryB3) :
    let R := Witness96.mkRecover N0 K0 le_rfl
    let g := Witness96.mkGame N0 K0 le_rfl
    let Ealt : SpendsB3 g R :=
      ⟨fun _ _ => alt, fun _ _ _ acc => False.elim acc⟩
    BoundEntries g R Ealt :=
  fun _ _ _ acc => False.elim acc

/-- `Example.instanceB3` still instantiates `ceiling (design level)` (the superseded
quadratic `birthday level` curve), not `workDesign level`. -/
theorem probe2_example_still_quadratic (level : ℕ) :
    ∃ r, Example.instanceB3 level = r ∧
      ceiling (design level) 1 1 1 1 1 4096 1 =
        D 1 1 + min 1 (error 1 1 + keyCost (1 + 5*1) 1 1 (1 + 4096) 6 + searches (design level) (1 + 4096)) :=
  ⟨Example.instanceB3 level, rfl, rfl⟩

#print axioms probe2_price128_bracket
#print axioms probe2_price155_dominates_ideal
#print axioms probe2_replay_nondegenerate_and_pool_conservation
#print axioms probe2_witness96_vacuous_flags
#print axioms probe2_entriesOfAir_unconstrained_fallback
#print axioms probe2_example_still_quadratic
end V2Model.B3.Together.Referee2
