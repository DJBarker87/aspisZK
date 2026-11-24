import AspisRRSalt102Shift
import AspisRRSalt100Visible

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

private theorem attempt_arith (s a b : Nat) (h : s < 3*a) (h' : a = b+1) : s/3 ≤ b := by omega

-- The nested sampler and stage expressions require additional elaboration depth.
set_option maxRecDepth 4096 in
/-- Every saved salt has a populated sampler-table entry and a matching sampler-log entry. -/
theorem saved_full_coordinate {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      l.instanceId = ⟨8 * m + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ ∧
      l.position = i.val ∧
      t = famT (j.val % 3) ∧
      m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ (eval K (sampleR D.P D.acc tape m 0)).1 := by
  obtain ⟨m,h,hm,hr,hh⟩ := RoundSalt100.visit_sampler_history D tape C dec K v hv
  have hrep : v.history.replies.length = m := by
    rw [hh, stepHx_replies, hr]
  obtain ⟨value,p,c,o,mem⟩ := saved
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have atEvents : (appendShifted [] (RoundSalt82.visitStages D tape K v))[j]? =
      some (.commit t l value p c o) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]; exact hit
  obtain ⟨stage, smem, before, after, shape, lo, hi, localhit⟩ :=
    RoundSalt83.indexed_stage [] (RoundSalt82.visitStages D tape K v) j _ (by simp) atEvents
  obtain ⟨y,mid,root,eq,hb,h24⟩ := RoundSalt98.visit_stage_bounded D tape K v stage smem
  subst stage
  have member := RoundSalt88.shifted_commit_in_build nodeC (famT (stageFamily y))
    (stageId v.history.replies.length y)
    (stageLeaf D tape v.history v.history.replies.length y mid
      (stageId v.history.replies.length y) root K) K 18 before.length
    (j-before.length) t l value p c o localhit
  obtain ⟨i,eq,lower,upper⟩ := RoundSalt98.build_leaf_bounded nodeC
    (stageLeaf D tape v.history v.history.replies.length y mid
      (stageId v.history.replies.length y) root K) K 18 0 before.length
    (before.length + (j-before.length)) l member
  have tree : t = famT (stageFamily y) := shifted_commit_tree nodeC
    (famT (stageFamily y)) (stageId v.history.replies.length y)
    (stageLeaf D tape v.history v.history.replies.length y mid
      (stageId v.history.replies.length y) root K) K 18 before.length
    (j-before.length) t l value p c o localhit
  have hi : i < 2^18 := by simpa using upper
  have hi' : i < 262144 := by simpa using hi
  have stop : nAttempts D tape v.history = stopIdx D.P D.acc m (tape m) K + 1 := by
    have ht : v.history.table = (eval K (sampleR D.P D.acc tape m 0)).1.foldl
        (fun tab av => put tab av.1 av.2) h.table := by
      rw [hh]; simp only [stepHx]
    have ha := accIdx_coherent D.P D.acc tape K m h v.history ht
    unfold nAttempts
    rw [hrep, ha]
  have executed : y.s / 3 ≤ stopIdx D.P D.acc m (tape m) K :=
    attempt_arith _ _ _ hb stop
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
  have family_eq : stageFamily y = y.s % 3 := by
    simp only [stageFamily]
    have hmod := Nat.mod_lt y.s (by omega : 0 < 3)
    split <;> (try split) <;> omega
  have tree' : t = famT (j.val % 3) := by simpa only [family_eq, j] using tree
  exact ⟨m,j,p,hm,ident,pos,tree',hrep.symm,salt,by rw [tab,salt],by rw [salt]; exact present.1⟩

#print axioms saved_full_coordinate
end AspisRR.RoundSalt102
end
