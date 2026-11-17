import AspisRRObligationRemainingFixed
import AspisRRProviderConsequences

/-! Round 23 replacement carriers. Tape is the independently instrumented
private execution (including consumed entropy and internal events), fixed by
source instrumentation, not chosen as a representative of a record fibre.
JointCall contains DATA only. The same code must supply JointLaw and the
chronological/operational joins. No factorisation through the erased log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}

structure JointCall (Tape : Type) extends AspisRR.CallRecord where
  privateRun : Tape

abbrev Simulator (Tape : Type) := Public → History → Law (JointCall Tape)

def records (S : Simulator Tape) : AspisRR.Simulator :=
  fun x h => (S x h).map (fun ow => (ow.1.toCallRecord, ow.2))

/-- Joint run/record law, with a positive finite tape and all bounded tests.
The independent source code returns BOTH the private execution and record.
This is a named conformance obligation, not a source implementation. -/
def JointLaw (S : Simulator Tape) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape)) : Prop :=
  0 < n ∧ (∀ x h, IsLaw (S x h)) ∧ ∀ x h (f : JointCall Tape → ℚ),
    ((S x h).map (fun ow => ow.2 * f ow.1)).sum =
      mean (fun t : Fin n => lazyMean (code t x h) h.table (fun r => f r.2))

theorem record_probability (S : Simulator Tape) (x : Public) (h : History)
    (E : AspisRR.CallRecord → Prop) :
    probability (records S x h) E = probability (S x h) (fun r => E r.toCallRecord) := by
  simp [records, probability, List.map_map, Function.comp_def]

theorem record_supported (S : Simulator Tape) (x : Public) (h : History)
    (ow : JointCall Tape × ℚ) (supported : ow ∈ S x h) :
    (ow.1.toCallRecord,ow.2) ∈ records S x h :=
  List.mem_map.mpr ⟨ow,supported,rfl⟩

/-- Finite pre-call inventory DATA. knowledge includes external guesses fixed
before invocation; it is not reconstructed from just History.log. -/
structure PriorInventory where
  tableSupport : Finset Bytes
  knowledge : Finset Bytes

/-- Exact finite support and conservative knowledge inventory, on the SAME
reachable domain passed to S1. outside-domain mass is charged separately. -/
def HistoryInvariant (inventory : History → PriorInventory)
    (externalKnowledge : History → Finset Bytes) (h : History) : Prop :=
  (∀ a ∈ externalKnowledge h, a ∈ (inventory h).knowledge) ∧
  (∀ a, h.table a ≠ none ↔ a ∈ (inventory h).tableSupport) ∧
  (∀ a ∈ (inventory h).tableSupport, a ∈ (inventory h).knowledge ∧
    ∀ v, h.table a = some v → bytes v ∈ (inventory h).knowledge) ∧
  (∀ av ∈ h.log, av.1 ∈ (inventory h).knowledge ∧ bytes av.2 ∈ (inventory h).knowledge)

/-- Source-fixed commitment identity; roots may collide across these ids. -/
structure CommitmentId where
  attempt : Nat
  tree : Fin 3
  deriving DecidableEq

inductive CompletionEvent where
  | save (instanceId : CommitmentId) (root : State) (position : Nat) (label : State)
  | install (instanceId : CommitmentId) (root : State) (position : Nat) (address : Bytes) (label : State)
  | read (address : Bytes) (label : State)
abbrev CompletionTrace := List CompletionEvent

#print axioms record_probability
#print axioms record_supported
end AspisRR.Repaired
end
