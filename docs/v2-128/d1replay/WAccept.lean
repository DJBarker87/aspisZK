import d1replay.WArea
import d1replay.WFinal

/-!
# W accepted model-verifier replay: `V2.Campaign.Pin3.accepts 2535 tr (offers 1)`
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Refine.Fwd8 V2.Refine.Fwd8.Pin3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

theorem wAccepts : V2.Campaign.Pin3.accepts 2535 tr (offers ⟨1, by decide⟩) := by
  refine ⟨⟨withdrawal_validate, wLog, wRecorded, wSuccess, wLeaves, ?_⟩, withdrawal_change_sentinel, fun h => absurd h (by decide)⟩
  have hpp : parseProof tr (Run.script wRecorded) (offers ⟨1, by decide⟩).proof
      (offers ⟨1, by decide⟩).claims (offers ⟨1, by decide⟩).counters
      (publicBytes (offers ⟨1, by decide⟩).pay (offers ⟨1, by decide⟩).env) ≠ none := by
    change parseProof tr (Run.script wRecorded) (offers ⟨1, by decide⟩).proof
      withdrawalClaims ⟨fun _ => 0, 2⟩
      (publicBytes withdrawalPay withdrawalEnv) ≠ none
    rw [show (offers ⟨1, by decide⟩).proof = wProof from wProof_eq.symm, wParseProof]
    decide
  refine ⟨hpp, wScanTuple, wNodes, wClaim0, wClaim1, ?_⟩
  exact ⟨wSemantic, wDistinct, wFirst, wSecond, wCheck, wFinal⟩

#print axioms wAccepts
end V2Model.D1Replay
