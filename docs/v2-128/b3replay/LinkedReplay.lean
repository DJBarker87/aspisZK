import b3replay.TAccept
import b3replay.WAccept

/-!
# Linked V2-PIN-5 replays and pool-wide conservation

Combines the two unconditional V2-PIN-5 (Option B3) model-verifier accepted
replays on the common 2,517-query trace `tr` (`tAccepts` for the transfer
`1,000 -> 600 + 363 + 37`, `wAccepts` for the withdrawal
`363 -> 250 + 76 + 37`), records `fakeProofB3_ne_replayed`, and proves
pool-wide conservation (`1,000 = 600 + 250 + 76 + 37 + 37`).

This module stays strictly inside the PIN-5 `b3replay` cone (no `d1sound`,
`d1replay`, `d1inst`, or `d1route` imports). See `b3replay.LinkedExtract` for
the trace-reading `V2Model.B3.readRows` extractor and `b3replay.Joint3Wired`
for direct `V2Model.B3.Joint3.joint` wiring.
-/

noncomputable section
namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Both linked V2-PIN-5 fixtures (`8434fcae...` transfer, `ae8c6915...` withdrawal)
are accepted by `acceptsB3 2517` on the shared 2,517-query trace `tr`. -/
theorem replay_accepts_both (i : Fin 2) : acceptsB3 2517 tr (offers i) := by
  fin_cases i
  · exact tAccepts
  · exact wAccepts

/-- Both linked V2-PIN-5 offers carry the exact 65,372-byte `ASPIS5F5` proofs,
distinct nullifiers, linked anchor sequences (`0` then `1`), and nonzero change
amounts matching `1,000 -> 600 + 363 + 37 -> 250 + 76 + 37`. -/
theorem linkedChainFacts :
    (offers ⟨0, by decide⟩).proof = tProof ∧
    (offers ⟨1, by decide⟩).proof = wProof ∧
    (offers ⟨0, by decide⟩).proof.length = 65372 ∧
    (offers ⟨1, by decide⟩).proof.length = 65372 ∧
    (offers ⟨0, by decide⟩).pay.nullifier ≠ (offers ⟨1, by decide⟩).pay.nullifier ∧
    transferPay.transfer = true ∧
    transferPay.asset = 77 ∧
    transferPay.fee = 37 ∧
    transferPay.amount = 0 ∧
    transferEnv.anchorSequence.val = 0 ∧
    withdrawalPay.transfer = false ∧
    withdrawalPay.asset = 77 ∧
    withdrawalPay.fee = 37 ∧
    withdrawalPay.amount = 250 ∧
    withdrawalEnv.anchorSequence.val = 1 :=
  ⟨tProof_eq.symm, wProof_eq.symm,
    transferProof.size,
    withdrawalProof.size,
    offers_serials, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pool-wide conservation for the linked PIN-5 fixture chain:
deposit `1,000` equals recipient transfer output `600`, withdrawn output `250`,
final change `76`, transfer fee `37`, and withdrawal fee `37`. -/
theorem pool_conservation_arithmetic :
    (1000 : ℕ) = 600 + 363 + transferPay.fee.val ∧
    (363 : ℕ) = withdrawalPay.amount.val + 76 + withdrawalPay.fee.val ∧
    (1000 : ℕ) = 600 + withdrawalPay.amount.val + 76 +
      transferPay.fee.val + withdrawalPay.fee.val := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- All-zero-payload fake `ASPIS5F5` proof string (65,372 bytes, matching the
header prefix accepted by format-only checks). -/
def fakeProofB3 : Bytes :=
  "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 65363 0

/-- `fakeProofB3` differs from both replayed PIN-5 proofs at the first Merkle root byte. -/
theorem fakeProofB3_ne_replayed :
    fakeProofB3 ≠ tProof ∧ fakeProofB3 ≠ wProof := by
  have hz : (fakeProofB3.drop 16).take 32 = List.replicate 32 0 := by
    unfold fakeProofB3
    have hpre : ("ASPIS5F5".toUTF8.data.toList ++ [2] : Bytes).length = 9 := by decide
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpre,
      show 16 - 9 = 7 by decide, List.drop_replicate, List.take_replicate,
      show min 32 (65363 - 7) = 32 by decide]
  constructor
  · intro h
    have h16' : (slice tProof 16 32).getD 0 0 = (octets tRoot1).getD 0 0 :=
      congrArg (fun bs => bs.getD 0 0) tRoot1_slice
    rw [← h, slice, hz] at h16'
    have h0 : (octets tRoot1).getD 0 0 = 0 := by simpa using h16'.symm
    exact (by decide : (octets tRoot1).getD 0 0 ≠ 0) h0
  · intro h
    have h16' : (slice wProof 16 32).getD 0 0 = (octets wRoot1).getD 0 0 :=
      congrArg (fun bs => bs.getD 0 0) wRoot1_slice
    rw [← h, slice, hz] at h16'
    have h0 : (octets wRoot1).getD 0 0 = 0 := by simpa using h16'.symm
    exact (by decide : (octets wRoot1).getD 0 0 ≠ 0) h0

#print axioms replay_accepts_both
#print axioms linkedChainFacts
#print axioms pool_conservation_arithmetic
#print axioms fakeProofB3_ne_replayed
end V2Model.B3Replay
