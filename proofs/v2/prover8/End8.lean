import Geometry8
import Leaf8
import Core8

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover7 V2.Prover7.Withdrawal
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.ProverRefine5.End
open f5w24_prover
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def firstCall (lib : Pinned) :=
  attempt stmt (trace recovered) master (lo lib.toContracts) (hi lib.toContracts) 0#u8

/-- The unresolved inputs to the withdrawal argument are explicit.
The conclusion retains the two possible errors of the single-attempt theorem. -/
theorem alternatives (lib : Pinned) (hashes : Interior) (counts : Fill.Counts)
    (lanes : Term.Front stmt statement)
    (a : SumIn) (reached : sumCall lib.toContracts = .ok (.Ok a))
    (permD : ∀ j : Fin 1024, a.dc.val[j.val]'(by rw [a.dc.property]; exact j.isLt) =
      a.cols.d.val[(Payment.swapDigits j).val]'(by rw [a.cols.d.property]; exact (Payment.swapDigits j).isLt))
    (rows : ∀ r j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) r j = 0)
    (sums : ∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0)
    (r : ReplayIn) (replay : replayCall lib.toContracts = .ok (.Ok r))
    (pre : bytes r.buf.val = Witness.body) (ord : Witness.Ordered r.queries)
    {rel query} (check : Witness.Remaining r rel query) :
    firstCall lib = .ok (.Err .Rejected) ∨ firstCall lib = .ok (.Err .Transcript) ∨
      ∃ proof ranks, firstCall lib = .ok (.Ok (proof,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proof,ranks,0#u8)) ∧
        V2.Compose.Fixture.Issued proof ∧ layout proof ∧ proof.val.length = 65372 := by
  obtain ⟨m,hm⟩ := Fill.material hashes (Fill.geometry_of_counts counts)
  have ht := Term.terminal_of_front lanes
  have hr := Witness.replay_at lib pre ord check replay
  obtain ⟨result,run,ans⟩ := recorded_attempt lib hashes ht m (Fill.reserve true) hm
    a reached permD rows sums hr
  rcases ans with e | e | ⟨proof,ranks,e,hl⟩
  · exact .inl (run.trans (congrArg Result.ok e))
  · exact .inr (.inl (run.trans (congrArg Result.ok e)))
  · rw [e] at run
    refine .inr (.inr ⟨proof,ranks,run,?_,?_,hl,Withdrawal.size hl⟩)
    · rw [first_attempt lib] at run
      exact driver_success lib run
    · rw [first_attempt lib] at run
      obtain ⟨ms,hs⟩ := noise_draws hashes
      obtain ⟨d,h1,h2⟩ := column_draws hashes
      exact ⟨lib.toContracts,ht,nonce_ne,leaf_ne,m,Fill.reserve true,hm,ms,8246,hs,d,h1,h2,
        a,reached,permD,rows,sums,hr,ranks,run⟩

#print axioms alternatives
#print axioms ProverRefinesModel5
#print axioms Witness.encode
end
end V2.Prover8
