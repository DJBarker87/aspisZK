import b3replay.TArea
import b3replay.TFinal

/-!
# T accepted PIN-5 model-verifier replay: `V2Model.B3Replay.acceptsB3 2517 tr (offers 0)`
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Refine.Fwd8 V2.Refine.Fwd8.Pin3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

theorem tAccepts : acceptsB3 2517 tr (offers ⟨0, by decide⟩) := by
  refine ⟨((Payment.validated _ _).mp transfer_validate).1, tLog, tRecorded, tSuccess, tLeaves, ?_⟩
  have hpp : parseProof tr (Run.script tRecorded) (offers ⟨0, by decide⟩).proof
      (offers ⟨0, by decide⟩).claims (offers ⟨0, by decide⟩).counters
      (publicBytes (offers ⟨0, by decide⟩).pay (offers ⟨0, by decide⟩).env) ≠ none := by
    change parseProof tr (Run.script tRecorded) (offers ⟨0, by decide⟩).proof
      transferClaims ⟨fun _ => 0, 2⟩
      (publicBytes transferPay transferEnv) ≠ none
    rw [show (offers ⟨0, by decide⟩).proof = tProof from tProof_eq.symm, tParseProof]
    decide
  refine ⟨hpp, tScanTuple, tNodes, tClaim0, tClaim1, ?_⟩
  exact ⟨tSemantic, tDistinct, tFirst, tSecond, tCheck, tFinal⟩

#print axioms tAccepts
end V2Model.B3Replay
