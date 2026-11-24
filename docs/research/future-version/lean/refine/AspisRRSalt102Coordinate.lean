import AspisRRSalt100Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt102
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt6 AspisRR.RoundSalt8
open AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

-- The nested sampler and stage expressions require additional elaboration depth.
set_option maxRecDepth 4096 in
/-- Every saved salt has a populated sampler-table entry and a matching sampler-log entry. -/
theorem saved_stage_salt_coordinate {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      l.instanceId = ⟨8 * m + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ ∧
      l.position = i.val ∧
      m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ (eval K (sampleR D.P D.acc tape m 0)).1 := by
  obtain ⟨m,h,hm,hr,hh⟩ := RoundSalt100.visit_sampler_history D tape C dec K v hv
  have hrep : v.history.replies.length = m := by
    rw [hh, stepHx_replies, hr]
  obtain ⟨y,mid,root,i,stage,eq,hi,hb,h24⟩ :=
    RoundSalt99.saved_stage_joint_bounds D tape C dec K v hv t l saved
  have hi' : i < 262144 := by simpa using hi
  have stop : nAttempts D tape v.history = stopIdx D.P D.acc m (tape m) K + 1 := by
    have ht : v.history.table = (eval K (sampleR D.P D.acc tape m 0)).1.foldl
        (fun tab av => put tab av.1 av.2) h.table := by
      rw [hh]; simp only [stepHx]
    have ha := accIdx_coherent D.P D.acc tape K m h v.history ht
    unfold nAttempts
    rw [hrep, ha]
  have executed : y.s / 3 ≤ stopIdx D.P D.acc m (tape m) K := by omega
  let j : Fin 24 := ⟨y.s,h24⟩
  let p : Fin 262144 := ⟨i,hi'⟩
  have present := RoundSalt100.sampler_derivation_present D tape m K h j p executed
  have hf : fin3 (stageFamily y) = fin3 y.s := by
    apply Fin.ext
    simp only [fin3, stageFamily]
    have hmod := Nat.mod_lt y.s (by omega : 0 < 3)
    split <;> (try split) <;> omega
  have salt : l.salt = (v.history.table (derivA D tape m (j,p))).getD 0 := by
    rw [eq, hrep]
    simp only [stageLeaf, salt3, dif_pos hi', derivA, hf, j, p]
  have tab : v.history.table (derivA D tape m (j,p)) = some (K (derivA D tape m (j,p))) := by
    rw [hh]
    exact present.2
  rw [tab] at salt
  simp only [Option.getD_some] at salt
  have ident : l.instanceId = ⟨8 * m + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ := by
    rw [eq, hrep]
    rfl
  have pos : l.position = p.val := by rw [eq]; rfl
  exact ⟨m,j,p,hm,ident,pos,hrep.symm,salt,by rw [tab,salt],by rw [salt]; exact present.1⟩

#print axioms saved_stage_salt_coordinate
end AspisRR.RoundSalt102
end
