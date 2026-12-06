import AspisRR232Binding
import AspisRR233PrefixOwner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round235
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round228 AspisRR.Round229 AspisRR.Round230 AspisRR.Round231
attribute [local instance] Classical.propDecidable

/-- Classify a read inside the simulator portion of a particular call block. -/
theorem call_simulator_class (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pre post : List KBlk) (S CL : List (Bytes × State))
    (w : Invocation SRun) (good : GoodK tape D H (pre ++ KBlk.call S CL w :: post) 0)
    (i : Nat) (a : Bytes) (u : State)
    (hlo : plenK pre + S.length ≤ i)
    (hhi : i < plenK pre + S.length + CL.length)
    (hl : ((pre ++ KBlk.call S CL w :: post).flatMap KBlk.log)[i]? = some (a,u)) :
    LeafShape a ∨ NodeAddr ((pre ++ KBlk.call S CL w :: post).flatMap KBlk.log) a ∨
      ChalShape a ∨ ∃ k', k' ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic
        ((pre ++ KBlk.call S CL w :: post).flatMap KBlk.log)
        (Round163Core.indexedValue (saltsN tape w.history) (baseN (pre.filter KBlk.isCall).length) H 18 0)
        Round87.payload k' i u := by
  obtain ⟨_, _, _, _, e1, _⟩ := good_splitK tape D H pre post S CL w 0 good
  simp only [Nat.zero_add] at e1
  have hw : ((pre ++ KBlk.call S CL w :: post).flatMap KBlk.log) =
      ((pre.flatMap KBlk.log ++ S) ++ CL) ++ post.flatMap KBlk.log := by
    simp [List.flatMap_append, List.flatMap_cons, KBlk.log, List.append_assoc]
  have hge : (pre.flatMap KBlk.log ++ S).length ≤ i := by simp [plenK] at *; omega
  have hlim : i < (pre.flatMap KBlk.log ++ S).length + CL.length := by simp [plenK] at *; omega
  rw [hw, List.getElem?_append_left (by simpa only [List.length_append] using hlim),
    List.getElem?_append_right hge, e1] at hl
  rcases joint_class (saltsN tape w.history) (baseN (pre.filter KBlk.isCall).length) H
    Round155.fixedPublic (pre.flatMap KBlk.log ++ S) (post.flatMap KBlk.log)
    (i - (pre.flatMap KBlk.log ++ S).length) a u hl with h | h | h | ⟨k', hk, ch⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    rw [hw]
    exact h.mono (by intro x hx; rw [e1]; exact hx)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨k', hk, ?_⟩))
    have e : (pre.flatMap KBlk.log ++ S).length + (i - (pre.flatMap KBlk.log ++ S).length) = i := by omega
    rw [e] at ch
    rw [hw, e1]
    exact ch

#print axioms call_simulator_class
end AspisRR.Round235
end
