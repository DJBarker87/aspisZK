import AspisRR322Classified

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round322
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Submission reads advance the very same chronological history. -/
theorem aligned_subRun {Tape O : Type} (H : Bytes → State) (P : Program Bytes State Input)
    (h : History) (q : Nat) (k : Input × History × Nat → Trace Tape O)
    (agree : TableAgrees H h.table)
    (tail : ∀ i hh qq, TableAgrees H hh.table → Aligned H hh.log (k (i,hh,qq))) :
    Aligned H h.log (seq (subRun P h q) k) := by
  induction P generalizing h q with
  | done i => exact tail i h q agree
  | ask a next ih =>
    exact ih (H a) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
      (q+1) (agrees_put H h.table agree a)

/-- The generic provider is transported through all three interleaved constructors. -/
theorem gameNK_aligned {Tape : Type} (H : Bytes → State) (s c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed s c code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) (agree : TableAgrees H h.table) :
    Aligned H h.log (gameNKAt sample code nc pc D d C j xs hs q h acc) := by
  induction C generalizing j xs hs q h acc with
  | stop => trivial
  | ask a f ih =>
    exact ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ acc (agrees_put H h.table agree a)
  | call f ih =>
    apply aligned_lift
    have good := track_agrees H (sample j (nc j)) h agree
    rw [track_eval] at good ⊢
    apply aligned_invoke H s c code provider (pc j) _ _ good
    intro reply hh good'
    exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ acc good'
  | submit P f ih =>
    apply aligned_subRun H P h q _ agree
    intro inp hh qq good
    apply aligned_lift
    have good' := track_agrees H (AspisR33.HitMass.verifier D d inp) hh good
    rw [track_eval] at good' ⊢
    exact ih _ _ _ _ _ _ _ good'

theorem genNK_visit_decomposition (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    (run H (genNK node tape C D d)).1 = v.history.log ++ v.call.log ++ v.after := by
  have aligned := gameNK_aligned H 1 (Round89.cellCount 18+75)
    (Round196.sampleN tape) (callCodeN node tape) (callN_provider node tape)
    Round155.tape Round155.tape D d C 0 [] [] 0 Round168.Fixed.initial []
    (by intro a w hit; cases hit)
  exact invocation_decomposition H _ [] aligned v member

theorem genNK_visit_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    v.call = Round320.replay node v.publicInput v.history v.call.privateRun := by
  obtain ⟨seed,code⟩ := genNK_visit_code node tape C D d H v member
  have zero : seed = 0 := Subsingleton.elim _ _
  subst seed
  rw [code]
  exact published_replay_output node (Round196.saltsN tape v.history)
    (Round196.baseN v.history.replies.length) v.publicInput v.history H

/-- The parameterised observer's shared log is an actual prefix of the whole execution. -/
theorem genNK_visit_shared_log (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    ∃ tail, (run H (genNK node tape C D d)).1 =
      Round321.sharedLog node v.publicInput v.history v.call.privateRun ++ tail := by
  have rep := genNK_visit_replay node tape C D d H v member
  have lg := congrArg (fun c : JointCall SRun => c.log) rep
  simp only [Round320.replay,execute_eq_raw] at lg
  refine ⟨v.after,?_⟩
  rw [genNK_visit_decomposition node tape C D d H v member,lg]
  rfl

/-- Full retained honest-code facts apply to the actual visit, without a classifier premise. -/
theorem genNK_visit_wellformed (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    WellFormedCommit node v.publicInput v.history v.call.privateRun ∧
      Round321.WellFormedTree node v.publicInput v.history v.call.privateRun := by
  obtain ⟨seed,code⟩ := genNK_visit_code node tape C D d H v member
  have wf := (callN_classified node width head tape).1.1.1.1 seed v.publicInput v.history H
  rw [complete_agrees H v.history.table (genNK_visit_agree node tape C D d H v member)] at wf
  rwa [code]

#print axioms aligned_subRun
#print axioms gameNK_aligned
#print axioms genNK_visit_decomposition
#print axioms genNK_visit_replay
#print axioms genNK_visit_shared_log
#print axioms genNK_visit_wellformed
end AspisRR.Round322
end
