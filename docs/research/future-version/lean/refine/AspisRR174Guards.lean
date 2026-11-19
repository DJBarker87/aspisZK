import AspisRR174Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round174
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue

/-- Occurrence lists, not asserted independent sample coordinates. -/
def saltGuards (σ : Leaf → Nat → State) (b : Leaf) : Nat → Nat → List State
  | 0,i => [σ b i]
  | n+1,i => saltGuards σ b n (2*i) ++ saltGuards σ b n (2*i+1)

def childGuards (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) : Nat → Nat → List State
  | 0,_ => []
  | n+1,i => childGuards σ b H n (2*i) ++ childGuards σ b H n (2*i+1) ++
      [Round163Core.indexedValue σ b H n (2*i)]

theorem guard_partition (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) (label : State) :
    label ∈ Round170.treeGuards σ b H n i ↔
      label ∈ saltGuards σ b n i ∨ label ∈ childGuards σ b H n i := by
  induction n generalizing i with
  | zero => simp only [Round170.treeGuards,saltGuards,childGuards,List.not_mem_nil,or_false]
  | succ n ih =>
    simp only [Round170.treeGuards,saltGuards,childGuards,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false,ih]
    tauto

theorem salt_guards_length (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    (saltGuards σ b n i).length = 2^n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [saltGuards,List.length_append,ih,pow_succ]; omega

theorem child_guards_length (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) : (childGuards σ b H n i).length + 1 = 2^n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [childGuards,List.length_append,List.length_singleton,pow_succ]
    have left := ih (2*i)
    have right := ih (2*i+1)
    omega

/-- Named counts for the existing two-tree guard grammar. These are NOT
additional probability charges and are not substituted for B. -/
abbrev saltGuardCount : Nat := 524288
abbrev childGuardCount : Nat := 524286

theorem campaign_guard_census (σ τ : Leaf → Nat → State) (b c : Leaf) (H : Bytes → State) :
    (saltGuards σ b 18 0).length + (saltGuards τ c 18 0).length = saltGuardCount ∧
    (childGuards σ b H 18 0).length + (childGuards τ c H 18 0).length = childGuardCount := by
  constructor
  · rw [salt_guards_length,salt_guards_length]
    rfl
  · have first := child_guards_length σ b H 18 0
    have second := child_guards_length τ c H 18 0
    change (childGuards σ b H 18 0).length + 1 = 262144 at first
    change (childGuards τ c H 18 0).length + 1 = 262144 at second
    change _ = 524286
    omega

/-- A salt-window guard does not imply an eligible-label window or seed
match. This refutes predicate containment, not the terminal epsilon. -/
theorem salt_guard_not_boundary (b : Leaf) (H : Bytes → State) :
    (∃ v ∈ Round170.treeGuards (fun _ _ => 0) b H 0 0,
      Round56.SuppliedLabel (bytes (0:State)) v) ∧
    ¬ Round167.boundaryDanger (fun _ : Fin B => (1:State))
      (fun _ : Fin 2 => (1:State)) Round168.seedCandidate (bytes (0:State)) := by
  constructor
  · exact ⟨0,List.mem_cons_self,Round56.supplied_satisfier 0⟩
  · rintro (⟨j,offset,bound,eq⟩ | ⟨j,eq⟩)
    · rw [bytes_length] at bound
      have zero : offset = 0 := by omega
      subst offset
      have same : bytes (0:State) = bytes (1:State) := by
        simpa only [List.drop_zero,← bytes_length (0:State),List.take_length] using eq
      exact (by decide : (0:State) ≠ 1) (ReadScope.bytes_injective same)
    · have len := congrArg List.length eq
      simp [Round168.seedCandidate,Round123.seedSuffix,bytes_length] at len

#print axioms guard_partition
#print axioms salt_guards_length
#print axioms child_guards_length
#print axioms campaign_guard_census
#print axioms salt_guard_not_boundary
end AspisRR.Round174
end
