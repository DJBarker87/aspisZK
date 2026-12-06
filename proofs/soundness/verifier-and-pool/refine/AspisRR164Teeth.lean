import AspisRR164Terminal
import AspisRR163Masses

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round164
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163.campaign Round163.callCode Round163.sample
  Round163.inputs Round163.readAll Round163Core.indexedValue Round163Core.jointRun

/-- A parsed proof in the unchanged round163 campaign forces its existing
probe gate, independently of acceptance and of either missing-label arm. -/
theorem parsed_gate (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (p : Parsed)
    (parsed : AspisOneTx.parseSummed (run H (Round163.T D)).2.1.1.forgery.stored = some p) :
    H Round163.probe = 0 := by
  by_contra off
  have out := (Round163.actual (Round158.acceptedInput D) D H).2.1
  have stored : (run H (Round163.T D)).2.1.1.forgery.stored = [] :=
    (congrArg (fun o : Outcome => o.forgery.stored) out).trans
      (Round163.off_gate_stored (Round158.acceptedInput D) H off)
  rw [stored] at parsed
  have header := AspisOneTx.parseSummed_header [] p parsed
  have len := ((AspisOneTx.acceptsSummed_iff []).mp header.1).1
  simp at len

/-- Both raw arms, including rejected stored submissions, are covered. -/
theorem missing_collision (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (hit : Round64.MissingLabelSHA2 D (run H (Round163.T D))) :
    Round56.Collision 0 Round163.Q (run H (Round163.T D)) := by
  apply Round163.gate_collision (Round158.acceptedInput D) D H
  rcases hit with stored | terminal
  · obtain ⟨p,q,kind,k,v,id,t,candidate,_,_⟩ := stored
    exact parsed_gate D H p candidate.1
  · obtain ⟨p,q,kind,k,v,id,t,candidate,_,_⟩ := terminal
    exact parsed_gate D H p candidate.1

/-- Formula comparison on the full fresh-salt satisfier. C_H=0 here is only
a conservative numerical comparison using the verifier term; it is not a
claim that sampler work or adversary work is zero. -/
theorem satisfier_missing (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass (Round163.T D) (Round64.MissingLabelSHA2 D) ∧
    mass (Round163.T D) (Round64.MissingLabelSHA2 D) ≤
      6 * 1574126^2 / (256^32 : ℚ) ∧
    6 * 1574126^2 / (256^32 : ℚ) < missingEps 524288 0 1 ∧
    MissingWindowTarget (Round163.T D) D 524288 0 1 := by
  have upper := (Round163.mass_inclusion (Round163.T D) (Round64.MissingLabelSHA2 D)
    (Round56.Collision 0 Round163.Q) (missing_collision D)).trans (Round163.collision_bounds D).2
  have comparison : 6 * 1574126^2 / (256^32 : ℚ) < missingEps 524288 0 1 := by
    norm_num [missingEps,Round133.C_V_value]
  exact ⟨Round158.mass_nonnegative _ _,upper,comparison,upper.trans comparison.le⟩

#print axioms parsed_gate
#print axioms missing_collision
#print axioms satisfier_missing
end AspisRR.Round164
end
