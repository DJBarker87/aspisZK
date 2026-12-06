import AspisRR230PrefixVisit

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round233
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round228 AspisRR.Round230
attribute [local instance] Classical.propDecidable

/-- A simulator read strictly before a submission belongs to a preceding call. -/
theorem prefix_simulator_owner {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        ∀ i, i < plenK pre →
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator →
        ∃ (before between : List KBlk) (S CL : List (Bytes × State)) (w : Invocation SRun),
          pre = before ++ KBlk.call S CL w :: between ∧
          plenK before ≤ i ∧ i < plenK before + (S.length + CL.length) ∧
          S.length ≤ i - plenK before ∧
          w ∈ pre.flatMap KBlk.vis ∧
          w.publicInput = Round155.fixedPublic ∧
          w.history.replies.length = (before.filter KBlk.isCall).length ∧
          w.call = callRecN tape H w.history (before.filter KBlk.isCall).length := by
  obtain ⟨bs, lg, og, _, _, _, _, good⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, og, ?_⟩
  intro pre post L V inp ok eq i hi hor
  have ho : (pre.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.simulator := by
    rw [og, eq, List.flatMap_append, List.getElem?_append_left] at hor
    · exact hor
    · rw [flat_orig_lengthK]; exact hi
  rcases entry_owner_blocksK pre i hi with ⟨a, b, c, e, h⟩ |
      ⟨a, b, c, d, e, f, g, h1, h2, h⟩ |
      ⟨a, b, c, d, e, f, g, h1, h⟩ |
      ⟨before, S, CL, w, between, e, h1, h2, hs, hm⟩
  · rw [ho] at h; cases h
  · rw [ho] at h; cases h
  · rw [ho] at h; cases h
  · have hge : S.length ≤ i - plenK before := by
      by_contra hn
      have hs' := hs (by omega)
      rw [ho] at hs'
      cases hs'
    have good' := good
    rw [eq, e] at good'
    have pc := prefix_call_visit tape D H before between post S CL w L V inp ok
      (by simpa [List.append_assoc] using good')
    refine ⟨before, between, S, CL, w, e, h1, h2, hge, ?_, pc.2.1, pc.2.2.1, pc.2.2.2.1⟩
    rw [e]
    exact pc.1

#print axioms prefix_simulator_owner
end AspisRR.Round233
end
