import AspisRRSalt151Original

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt151
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

open AspisRR.RoundSalt150

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft

/-- All three families and all 22 parsed openings, with no byte restriction
on the submission. A failed parse supplies only padding candidates. -/
def parsedCandidates (z : View Bytes State Input) (j : Fin 66) : Bytes :=
  ((AspisOneTx.parseSummed z.2.stored).map
    (fun p => leaf p (j.val / 22) (j.val % 22))).getD []

/-- Exact parsed-preimage event of the original adversary's submitted bytes.
It is not an assumption that the adversary supplies an honest leaf. -/
def parsedTarget {n : Nat} (shown : ShowPlan) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (d : Observation) : Prop :=
  openingData shown m k f i d ∧
  ∃ p kind pos, AspisOneTx.parseSummed d.2.2.2.stored = some p ∧ kind < 3 ∧ pos < 22 ∧
    leaf p kind pos = famAddr f.val (familyAt d.1 f).payload
      (fun j => (familyAt d.1 f).salts[j]?.getD 0) i.val

/-- The terminal leaf-preimage material is covered by 66 candidates computed
from the submitted bytes. No terminal verifier read is charged to Z. -/
theorem parsed_target_included {n : Nat} (shown : ShowPlan)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) (d : Observation) :
    parsedTarget shown m k f i d → candidateEvent shown m k f i parsedCandidates d := by
  rintro ⟨ho,p,kind,pos,parsed,hkind,hpos,eq⟩
  refine ⟨ho,?_⟩
  let j : Fin 66 := ⟨kind*22+pos,by omega⟩
  have hd : j.val / 22 = kind := by dsimp only [j]; omega
  have hm : j.val % 22 = pos := by dsimp only [j]; omega
  refine ⟨j,?_⟩
  simp only [parsedCandidates,parsed,Option.map_some,Option.getD_some,hd,hm]
  rw [eq, famAddr_suffix]
  rfl

#print axioms parsed_target_included
end AspisRR.RoundSalt151
end
