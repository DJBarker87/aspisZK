import AspisRR328Inventory
import AspisRR320Reads

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round328
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

open AspisRR.Round327

open AspisRR.Round318

/-- Total issued occurrences, counting every verifier pass and every honest read.
The structural ASK count is kept separate. -/
theorem gameNKAt_length {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (S B : Nat)
    (hs : ∀ j, (eval H (sample j (nc j))).1.length ≤ S)
    (hc : ∀ j x h, (eval H (code (pc j) x h)).1.length ≤ B)
    (hv : ∀ inp, (eval H (HitMass.verifier D d inp)).1.length ≤ 1111)
    {n k : Nat} (C : CampNK n k) (j : Nat) (xs honest : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) :
    (run H (gameNKAt sample code nc pc D d C j xs honest q h acc)).1.length ≤
      askReadsAt sample code nc pc D d H C j h + n*(S+B) + k*1111 := by
  induction C generalizing j xs honest q h acc with
  | stop => simp [gameNKAt,askReadsAt,run]
  | ask a f ih =>
    rw [Round323.gameNKAt_ask_data]
    simp only [askReadsAt,List.length_cons]
    have bound := ih (H a) j xs honest (q+1)
      ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ acc
    omega
  | @call n k f ih =>
    rw [Round323.gameNKAt_call_data]
    simp only [askReadsAt,track_eval,List.length_append]
    let P := eval H (sample j (nc j))
    let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ P.1,h.replies⟩
    let c := eval H (code (pc j) P.2 hx)
    let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table,hx.log ++ c.1,
      hx.replies ++ [c.2.reply]⟩
    have bound := ih c.2.reply (j+1) (P.2::xs) (P.2::honest) q h' acc
    have sampleBound := hs j
    have callBound := hc j P.2 hx
    dsimp only [P,hx,c,h'] at bound callBound
    simp only [Nat.succ_mul]
    omega
  | @submit n k P f ih =>
    rw [Round323.gameNKAt_sub_data]
    simp only [askReadsAt,track_eval,List.length_append]
    let L := (eval H P).1
    let inp := (eval H P).2
    let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ L,h.replies⟩
    let verdict := eval H (HitMass.verifier D d inp)
    let h2 : History := ⟨verdict.1.foldl (fun tab av => put tab av.1 av.2) h1.table,
      h1.log ++ verdict.1,h1.replies⟩
    have bound := ih verdict.2 j xs honest (q+L.length) h2 (acc ++ [(inp,verdict.2)])
    have verifierBound := hv (eval H P).2
    dsimp only [L,inp,h1,verdict,h2] at bound
    simp only [Nat.succ_mul]
    omega

/-- The full item-29 read family is bounded under the original structural budget.
There is no exclusion of simulator or earlier-verifier origins. -/
theorem item29_all_cut_count {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H)
    (tape : Fin n → State) (injective : Function.Injective tape) (H : Bytes → State) :
    (Round72.cuts H (genNK item29Node (Round196.extTape tape) C D
      (RoundKS14.decision RoundKS14.separatedNode)) [] []).length ≤ totalReadBound Q_H k n := by
  have issued := gameNKAt_length (Round196.sampleN (Round196.extTape tape))
    (callCodeN item29Node (Round196.extTape tape)) Round155.tape Round155.tape D
    (RoundKS14.decision RoundKS14.separatedNode) H 262145 524362
    (fun j => le_of_eq (Round196.sampleN_length _ H j))
    (fun _ x h => call_read_count item29Node _ _ x h H)
    (fun inp => RoundKSC2.verifier_reads_nodeC D inp H) C 0 [] [] 0 Round168.Fixed.initial []
  have askBudget := budget tape injective H
  have len := congrArg List.length (Round72.cuts_log H
    (genNK item29Node (Round196.extTape tape) C D (RoundKS14.decision RoundKS14.separatedNode)) [] [])
  simp only [List.length_map] at len
  rw [len]
  unfold totalReadBound
  change (run H (gameNKAt _ _ _ _ _ _ _ _ _ _ _ _ _)).1.length ≤ _
  omega

#print axioms gameNKAt_length
#print axioms item29_all_cut_count
end AspisRR.Round328
end
