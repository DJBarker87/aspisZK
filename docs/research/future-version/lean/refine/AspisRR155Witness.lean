import AspisRR155Campaign
import AspisRR155SourceShape

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

def fixedPublic : Public := ⟨[],by norm_num [SelectedTranscriptParams.L],2⟩
def fixedBase : Leaf := ⟨⟨0,0⟩,fun _ => 0,0,0x71,[],fun _ => 0,fun _ => 0⟩

theorem fixed_public_source : Round84.SourcePublic fixedPublic := ⟨rfl,Or.inl rfl⟩

theorem sampled_agrees (H : Bytes → State) : TableAgrees H (sampledHistory (H [])).table := by
  intro a v hit
  by_cases eq : a = []
  · subst a; simpa [sampledHistory,put] using hit.symm
  · simp [sampledHistory,put,eq,emptyTable] at hit

/-- The actual invocation returns a proof Input and contains a full height-18
C1 build, a saved leaf and two opening occurrences, on its actual issued log. -/
theorem actual_source_call (base : Leaf) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let x := fixedPublic
    let root := Round89.uniformValue base H 18
    let l := Round89.uniformLeaf base 0 (H (Round89.uniformAddress base)) root
    let m := Round89.uniformLeaf base 1 (H (Round89.uniformAddress base)) root
    ∃ v : Invocation SRun,
      (run H (campaign base D x)).2.2.2 = [v] ∧
      v.call.reply = some (proofInput x root) ∧
      v.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt base.instanceId .C1 18
        (Round89.uniformBuild base H root 18 0 0).event root) ∧
      Round49.Saved v.call.privateRun .C1 l ∧
      Round71.openings v.call.privateRun = [l,m] ∧
      v.call.log = Round89.jointLog base 18 H x ∧
      (run H (campaign base D x)).1 = ([],H []) :: v.call.log ++ v.after := by
  intro x root l m
  let h := sampledHistory (H [])
  let c := (eval H (publishedCode base 0 x h)).2
  let V := AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome x c).forgery
  have shaped := source_shape base 18 H x fixed_public_source h (sampled_agrees H)
  obtain ⟨reply,marker,saved,opens,logged⟩ := shaped
  have issued := (published_provider base).2 0 x h H |>.1
  rw [complete_agrees H h.table (sampled_agrees H)] at issued
  refine ⟨⟨x,h,c,(eval H V).1⟩,(actual base D x H).2.2,reply,marker,saved,opens,logged,?_⟩
  rw [(actual base D x H).1,issued]

theorem count18 : Round89.cellCount 18 = 524287 := by
  have closed := Round89.cell_count_closed 18
  norm_num only [Nat.reduceAdd,Nat.reducePow] at closed
  omega

/-- The proof code, rather than just the sampler, issues nonempty real reads. -/
theorem honest_issued_length (base : Leaf) (H : Bytes → State) :
    (eval H (publishedCode base 0 fixedPublic (sampledHistory (H [])))).1.length = 524362 := by
  change (eval H (publishedCodeAt base 18 0 fixedPublic (sampledHistory (H [])))).1.length = _
  rw [source_eval base 18 0 H fixedPublic fixed_public_source]
  have len := Round89.production_length base H fixedPublic (sampledHistory (H []))
  simpa only [Round89.joint_eval] using len

#print axioms fixed_public_source
#print axioms sampled_agrees
#print axioms actual_source_call
#print axioms count18
#print axioms honest_issued_length
end AspisRR.Round155
end
