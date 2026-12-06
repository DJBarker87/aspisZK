import AspisRRBlitzB2aBridge

/-! The verifier segment freezes patches by construction, even when it hits them.
This theorem is independent of provider correctness and of statement selection. -/
set_option autoImplicit false
namespace AspisRR.BlitzB2aW2
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealKSBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- Exact frozen evaluation, full read log, and unchanged patch table for ONE
external invocation. Hooks change stores only; they cannot install patches. -/
theorem external_frozen
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) {R : Type} (p : HonestCall.Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A),
    let z := (embed (external P o p st ss)).runFrom H s
    z.result.1 = (progRun (effective s.patches H) p).1 ∧
    z.final.patches = s.patches ∧
    entries z.journal = ((progRun (effective s.patches H) p).2.map
      (fun qa => Entry.read o qa.1 qa.2)) := by
  induction p with
  | done r => intro st ss s; exact ⟨rfl, rfl, rfl⟩
  | ask q next ih =>
    intro st ss s
    change _ ∧ _ ∧ _
    simp only [external, embed, runFrom_read_eq]
    have ihRun := ih (effective s.patches H q) (P.observeRead q (effective s.patches H q) st)
      (P.simObserveRead q (effective s.patches H q) ss) {s with reads := (q,o) :: s.reads}
    refine ⟨ihRun.1, ihRun.2.1, ?_⟩
    cases hp : findPatch s.patches q with
    | none => simpa only [hitList, hp, List.nil_append, entries, progRun, List.map_cons] using
        congrArg (List.cons (Entry.read o q (effective s.patches H q))) ihRun.2.2
    | some v => simpa only [hitList, hp, List.singleton_append, entries, progRun, List.map_cons] using
        congrArg (List.cons (Entry.read o q (effective s.patches H q))) ihRun.2.2

/-- The exact local fact about `verifyI D`: its result and reads are the model
verifier evaluated at the frozen effective oracle, regardless of patch hits. -/
theorem verifyI_frozen
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request
      AspisR1.OraclePortStoredExperimentC4.Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (D : AspisR1.LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (i : AspisR1.OraclePortStoredExperimentC4.Input) (st : Store) (ss : SimStore)
    (s : OracleState Bytes State) :
    let z := (embed (external P (.verifier j) (verifyI D i) st ss)).runFrom H s
    z.result.1 = (eval (effective s.patches H) (AspisR33.HitMass.verifier D dsep i)).2 ∧
    z.final.patches = s.patches ∧
    entries z.journal = (AspisRR.BlitzB2a.verifierLog D (effective s.patches H) i).map
      (fun qa => Entry.read (.verifier j) qa.1 qa.2) := by
  simpa only [verifyI, progRun_toHC] using external_frozen P H (.verifier j) (verifyI D i) st ss s

end AspisRR.BlitzB2aW2
#check AspisRR.BlitzB2aW2.external_frozen
#print axioms AspisRR.BlitzB2aW2.external_frozen
#check AspisRR.BlitzB2aW2.verifyI_frozen
#print axioms AspisRR.BlitzB2aW2.verifyI_frozen
