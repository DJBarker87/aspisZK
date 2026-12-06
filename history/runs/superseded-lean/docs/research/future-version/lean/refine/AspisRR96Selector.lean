import AspisRR96PriorInventory
import AspisRR95UnmatchedRoot
import AspisRR75SamplerCharge

/-! A pre-answer selector on literal input bytes and completed-call DATA.
The answer and the Invocation.after field are not arguments. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round96
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- The three root-bearing transcript frames have one candidate each.
This parser is total, including malformed and unrelated inputs. -/
def inputRoot (a : Bytes) : Option (State × Nat) :=
  if a.take 38 = RawTranscriptFrameBytes.semanticDomain then
    (BinRawByteCollisionTargets.trailing a).map (fun root => (root,0))
  else if (a.drop 32).take 2 = [0,RawTranscriptFrameBytes.label 2] then
    (BinRawByteCollisionTargets.trailing a).map (fun root => (root,1))
  else if (a.drop 32).take 2 = [0,RawTranscriptFrameBytes.label 28] then
    (BinRawByteCollisionTargets.fixed 38 a).map (fun root => (root,2))
  else none

abbrev Past := List (Public × History × JointCall SRun)
abbrev Selection := Nat × CommitmentId × Tree

/-- Only completed call data, the unchanged drawn observer, and a literal
completion marker are examined. No coverage or accepted-query predicate. -/
def OwnerAt (past : Past) (root : State) (s : Selection) : Prop :=
  ∃ x h call, past[s.1]? = some (x,h,call) ∧
    root ∈ (Round47.drawn x h call).roots ∧
    Round56.Instance ⟨x,h,call,[]⟩ s.2.1 s.2.2 root

def selectOwner (past : Past) (root : State) : Option Selection :=
  if h : ∃ s, OwnerAt past root s then some (Classical.choose h) else none

def selector (past : Past) (a : Bytes) : Option (Selection × Nat) := do
  let (root,kind) ← inputRoot a
  let s ← selectOwner past root
  pure (s,kind)

theorem selectOwner_spec (past : Past) (root : State) (s : Selection)
    (selected : selectOwner past root = some s) : OwnerAt past root s := by
  unfold selectOwner at selected
  split at selected
  · rename_i existsOwner
    have eq := Option.some.inj selected
    rw [← eq]
    exact Classical.choose_spec existsOwner
  · contradiction

theorem selectOwner_exists (past : Past) (root : State)
    (owner : ∃ s, OwnerAt past root s) :
    ∃ s, selectOwner past root = some s ∧ OwnerAt past root s := by
  exact ⟨Classical.choose owner,by simp [selectOwner,owner],Classical.choose_spec owner⟩

/-- Every decoded root is literally in the existing parsed-target family;
no new collision target is introduced. -/
theorem inputRoot_target (a : Bytes) (root : State) (kind : Nat)
    (parsed : inputRoot a = some (root,kind)) :
    ∃ target : Fin 5, BinRawByteCollisionTargets.pred target a = some root := by
  unfold inputRoot at parsed
  split at parsed
  · cases ht : BinRawByteCollisionTargets.trailing a with
    | none => simp [ht] at parsed
    | some r =>
      have eq : r = root ∧ 0 = kind := by simpa [ht] using parsed
      exact ⟨2,by simpa [BinRawByteCollisionTargets.pred_tail,eq.1] using ht⟩
  · split at parsed
    · cases ht : BinRawByteCollisionTargets.trailing a with
      | none => simp [ht] at parsed
      | some r =>
        have eq : r = root ∧ 1 = kind := by simpa [ht] using parsed
        exact ⟨2,by simpa [BinRawByteCollisionTargets.pred_tail,eq.1] using ht⟩
    · split at parsed
      · cases ht : BinRawByteCollisionTargets.fixed 38 a with
        | none => simp [ht] at parsed
        | some r =>
          have eq : r = root ∧ 2 = kind := by simpa [ht] using parsed
          exact ⟨3,by simpa [BinRawByteCollisionTargets.pred_middle,eq.1] using ht⟩
      · contradiction

/-- A change to the current answer, prior log or future suffix cannot change
this selector. Its explicit arguments are exactly input and prefix data. -/
theorem selector_pre_answer (f g : Round72.QueryCut)
    (input : f.address = g.address)
    (past : f.beforeCalls.map Round57.invocationData = g.beforeCalls.map Round57.invocationData) :
    selector (f.beforeCalls.map Round57.invocationData) f.address =
      selector (g.beforeCalls.map Round57.invocationData) g.address := by rw [input,past]

#print axioms selectOwner_spec
#print axioms selectOwner_exists
#print axioms inputRoot_target
#print axioms selector_pre_answer
end AspisRR.Round96
end
