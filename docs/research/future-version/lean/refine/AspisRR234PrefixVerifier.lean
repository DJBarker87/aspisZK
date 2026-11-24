import AspisRR233PrefixOwner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round234
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- A verifier-origin read before a submission lies in a preceding verifier pass. -/
theorem prefix_verifier_owner {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        ∀ i, i < plenK pre →
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier →
        ∃ (before between : List KBlk) (L' V' : List (Bytes × State))
          (inp' : Input) (ok' : Bool),
          pre = before ++ KBlk.sub L' inp' ok' V' :: between ∧
          plenK before + L'.length ≤ i ∧ i < plenK before + L'.length + V'.length ∧
          (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp') := by
  obtain ⟨bs, lg, og, _, _, _, _, good⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, og, ?_⟩
  intro pre post L V inp ok eq i hi hor
  have ho : (pre.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.verifier := by
    rw [og, eq, List.flatMap_append, List.getElem?_append_left] at hor
    · exact hor
    · rw [flat_orig_lengthK]; exact hi
  rcases entry_owner_blocksK pre i hi with ⟨a, b, c, e, h⟩ |
      ⟨before, L', inp', ok', V', between, e, h1, h2, h⟩ |
      ⟨a, b, c, d, e, f, g, h1, h⟩ |
      ⟨a, b, c, d, e, eqcall, h1, h2, hs, hm⟩
  · rw [ho] at h; cases h
  · refine ⟨before, between, L', V', inp', ok', e, h1, h2, ?_⟩
    apply good_sub_splitK tape D H before (between ++ KBlk.sub L inp ok V :: post) L' inp' ok' V' 0
    rw [eq, e] at good
    simpa [List.append_assoc] using good
  · rw [ho] at h; cases h
  · by_cases hsamp : i - plenK a < b.length
    · have h := hs hsamp
      rw [ho] at h; cases h
    · have h := hm (by omega)
      rw [ho] at h; cases h

#print axioms prefix_verifier_owner
end AspisRR.Round234
end
