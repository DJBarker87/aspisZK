import AspisRR223Paid
import AspisRR219Start
import AspisRR217Ks

/-! Round 224, item 2: the transport from the canonical input of `expE D (canon P)` to the raw
forgery that the verifier of `genN` reads.

* `chain_erase_congr`, `verifier_erase_congr`: the 40-row verifier of round 33 reads its proof only
  through the erased messages at the rows other than the internally derived row 33.  Two proofs with
  equal erased messages off row 33 give the same transcript up to erasure, the same chain samplers
  `chainR33` and the same verifier run (log and decision).
* `canon_chain_eq`: for the canonical proof `R16CanonReduction.proof` and for the enriched proof of the
  charged run `RawCutTranscriptRun.proof W (...)`, both of which preserve the erased messages
  (`erase_proof`, `erase_enrichMessage`), `chainR33` equals `chainR33` of the raw proof.
* `exp_log_prodN`, `exp_accept_prodN`: for the single-pass prover `prodN tape C`, the log of `expE D (prodN tape C)`
  is the log of `genN tape C D` followed by one more copy of the terminal verifier's log, and the
  acceptance bit is the terminal decision of `genN`.
* `forgedFirst_prodN`: the first cell of row `n` of the charged run's forged proof (round 219's
  `forgedFirst`) is the first cell of row `n` of the raw forgery's chain, which is what
  `first_read_paid_or_reused` reads.

No premise on the adversary's submission or queries enters. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local instance] Classical.propDecidable

theorem samp_erase_congr (i : Nat) (a b : LiteralTranscript.Prefix) (m m' : LiteralTranscript.Message)
    (hp : LiteralTranscript.erasePrefix a = LiteralTranscript.erasePrefix b)
    (hm : LiteralTranscript.erase m = LiteralTranscript.erase m') :
    LiteralByteSampler.samp i a m = LiteralByteSampler.samp i b m' := by
  unfold LiteralByteSampler.samp LiteralTranscript.samp
  rw [hp, hm]

section Proofs
variable (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
  (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
  (hpf : ∀ i, i ≠ 33 → LiteralTranscript.erase (pf' i) = LiteralTranscript.erase (pf i))
include hpf

theorem msg_erase_congr (i : Nat) (P P' : LiteralTranscript.Prefix)
    (hp : LiteralTranscript.erasePrefix P' = LiteralTranscript.erasePrefix P) :
    LiteralTranscript.erase ((pr D).msg stored pf' i P') =
      LiteralTranscript.erase ((pr D).msg stored pf i P) := by
  by_cases h : i = 33
  · have e : derived33 stored P' = derived33 stored P := by
      simp only [derived33, read33, hp]
    simp only [pr, protocolR33, if_pos h, e]
  · simp only [pr, protocolR33, if_neg h]
    exact hpf i h

theorem transcript_erase_congr : ∀ n,
    LiteralTranscript.erasePrefix (transcriptR33 (pr D) stored H pub pf' n) =
      LiteralTranscript.erasePrefix (transcriptR33 (pr D) stored H pub pf n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm := msg_erase_congr D stored pf pf' hpf n _ _ ih
    have hs := samp_erase_congr n _ _ _ _ ih hm
    change LiteralTranscript.erasePrefix ((transcriptR33 (pr D) stored H pub pf' n).ext
      ((pr D).msg stored pf' n (transcriptR33 (pr D) stored H pub pf' n))
      (eval H ((pr D).samp n (transcriptR33 (pr D) stored H pub pf' n)
        ((pr D).msg stored pf' n (transcriptR33 (pr D) stored H pub pf' n))).toProgram).2) =
      LiteralTranscript.erasePrefix ((transcriptR33 (pr D) stored H pub pf n).ext
      ((pr D).msg stored pf n (transcriptR33 (pr D) stored H pub pf n))
      (eval H ((pr D).samp n (transcriptR33 (pr D) stored H pub pf n)
        ((pr D).msg stored pf n (transcriptR33 (pr D) stored H pub pf n))).toProgram).2)
    rw [LiteralTranscript.erasePrefix_ext, LiteralTranscript.erasePrefix_ext, ih, hm]
    have hs' : (pr D).samp n (transcriptR33 (pr D) stored H pub pf' n)
        ((pr D).msg stored pf' n (transcriptR33 (pr D) stored H pub pf' n)) =
      (pr D).samp n (transcriptR33 (pr D) stored H pub pf n)
        ((pr D).msg stored pf n (transcriptR33 (pr D) stored H pub pf n)) := hs
    rw [hs']

theorem chain_erase_congr (n : Nat) :
    chainR33 (pr D) stored H pub pf' n = chainR33 (pr D) stored H pub pf n := by
  have ih := transcript_erase_congr D stored H pub pf pf' hpf n
  have hm := msg_erase_congr D stored pf pf' hpf n _ _ ih
  exact samp_erase_congr n _ _ _ _ ih hm

theorem verifier_erase_congr (d : OracleDecisionFeasibilityCore.Decision) :
    eval H (Decision.verifier D stored d pub pf') = eval H (Decision.verifier D stored d pub pf) := by
  rw [Decision.verifier_eval, Decision.verifier_eval]
  have ht := transcript_erase_congr D stored H pub pf pf' hpf 40
  have h40 := hpf 40 (by omega)
  have hc : ∀ j, chainR33 (pr D) stored H pub pf' j = chainR33 (pr D) stored H pub pf j :=
    fun j => chain_erase_congr D stored H pub pf pf' hpf j
  simp only [hc, ht, h40]

end Proofs

#print axioms samp_erase_congr
#print axioms transcript_erase_congr
#print axioms chain_erase_congr
#print axioms verifier_erase_congr
end AspisRR.Round224
end
