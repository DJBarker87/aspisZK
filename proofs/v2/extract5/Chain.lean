import extract5.TransferOpen
import extract5.WithdrawalOpen
import extract5.TransferSpend
import extract5.WithdrawalSpend

noncomputable section
namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2Model.B3 V2.Campaign
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def chain : Replay 2517 := ⟨tr, [Transfer.capture, Withdrawal.capture]⟩

def proverEntry : Fin 2 → SpendEntryB3
  | ⟨0,_⟩ => ⟨Transfer.pub, Transfer.honest⟩
  | ⟨1,_⟩ => ⟨Withdrawal.pub, Withdrawal.honest⟩

theorem transferHit : Transfer.capture.matchesRoot tr (offers 0) := by
  refine ⟨tKey_0, ?_, by decide +kernel, Transfer.agrees⟩
  rw [show (offers 0).proof = tProof from tProof_eq.symm, tRoot1_slice]
  rfl

theorem withdrawalHit : Withdrawal.capture.matchesRoot tr (offers 1) := by
  refine ⟨wKey_0, ?_, by decide +kernel, Withdrawal.agrees⟩
  rw [show (offers 1).proof = wProof from wProof_eq.symm, wRoot1_slice]
  rfl

theorem withdrawalMiss : ¬ Transfer.capture.matchesRoot tr (offers 1) := by
  intro h
  have bad : octets wRoot1 = octets tRoot1 := withdrawalHit.2.1.symm.trans h.2.1
  exact (by decide +kernel : (octets wRoot1).head? ≠ (octets tRoot1).head?)
    (congrArg List.head? bad)

theorem transferRows : replayRows chain (offers 0) = some Transfer.capture.decode := by
  simp only [chain, replayRows, List.find?_cons, transferHit, decide_true, Option.map_some]

theorem withdrawalRows : replayRows chain (offers 1) = some Withdrawal.capture.decode := by
  simp only [chain, replayRows, List.find?_cons, withdrawalMiss, decide_false,
    withdrawalHit, decide_true, Option.map_some]

theorem chainExtraction (i : Fin 2) :
    extractFromAirOpt 2517 chain (offers i) = some (proverEntry i) ∧
    Spend (proverEntry i).pub (proverEntry i).wit ∧
    ∃ hv, (proverEntry i).pub =
      publicPaymentOfValidated (offers i).pay (offers i).pay.toStatement hv := by
  fin_cases i
  · refine ⟨?_, Transfer.spend, transfer_validate, rfl⟩
    refine (projection tAccepts transferRows).trans ?_
    exact congrArg (fun w => some (SpendEntryB3.mk Transfer.pub w)) Transfer.recovered
  · refine ⟨?_, Withdrawal.spend, withdrawal_validate, rfl⟩
    refine (projection wAccepts withdrawalRows).trans ?_
    exact congrArg (fun w => some (SpendEntryB3.mk Withdrawal.pub w)) Withdrawal.recovered

theorem amounts :
    ((proverEntry 0).wit.inputValue.val, (proverEntry 0).wit.outputValue.val,
      (proverEntry 0).wit.changeValue.val, (proverEntry 0).wit.pair.secondOccupied) =
        (1000,600,363,false) ∧
    ((proverEntry 1).wit.inputValue.val, (proverEntry 1).wit.outputValue.val,
      (proverEntry 1).wit.changeValue.val, (proverEntry 1).wit.pair.secondOccupied) =
        (363,250,76,true) ∧
    (proverEntry 0).wit.changeSalt = (proverEntry 1).wit.salt ∧
    (proverEntry 0).pub.changeCommitment = (proverEntry 1).wit.pair.secondCommitment := by
  decide +kernel

#print axioms chainExtraction
#print axioms amounts
end V2Model.B3Replay
