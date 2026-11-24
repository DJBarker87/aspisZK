import AspisRRSalt100Saved
import AspisRRSalt100Visible

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt101
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt13
open AspisRR.RoundSalt46 AspisRR.RoundSalt74

-- The nested sampler and campaign log require additional elaboration depth.
set_option maxRecDepth 4096 in
/-- The same bounded derivation coordinate supplies the saved salt and is visible in the full log. -/
theorem saved_salt_visible {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ (run K (genI nodeC D tape C dec)).1 := by
  obtain ⟨m,j,i,hm,hr,hs,ht,he⟩ :=
    RoundSalt100.saved_salt_present D tape C dec K v hv t l saved
  obtain ⟨m',h,hm',hh,hv',visible⟩ :=
    RoundSalt100.visit_sampler_visible D tape C dec K v hv
  have hreplies : v.history.replies.length = m' := by
    rw [hv', stepHx_replies, hh]
  have same : m = m' := hr.trans hreplies
  have he' : (derivA D tape m (j,i), l.salt) ∈
      (eval K (sampleR D.P D.acc tape m' 0)).1 := by rw [← same]; exact he
  have logmem := visible (derivA D tape m (j,i), l.salt) he'
  exact ⟨m,j,i,hm,hr,hs,ht,logmem⟩

#print axioms saved_salt_visible
end AspisRR.RoundSalt101
end
