import AspisRR128ExactLeafSubstitution

/-! A cache obstruction to the proposed Round129 premise discharge. Reading
all completed-build addresses is not FreshCoverage. This is a model diagnostic,
not a counterexample to the complete security game or to its probability bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round129
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.DuplexFrames
open AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
open Round128
attribute [local instance] Classical.propDecidable

/-- Every positive-height builder first asks its leftmost bottom parent.
The complete continuation remains present; no height18 expansion is used. -/
theorem first_parent (n : Nat) (l : Nat → State) :
    ∃ k : State → Program Bytes State State,
      nodes (n+1) l 0 = .ask (Fixed.nodeAddress (l 0) (l 1)) k := by
  induction n with
  | zero => exact ⟨fun a => .done a,rfl⟩
  | succ n ih =>
      obtain ⟨k,h⟩ := ih
      change ∃ k, AspisV8R19.OracleProgramOps.bind (nodes (n+1) l 0)
        (fun a => AspisV8R19.OracleProgramOps.bind (nodes (n+1) l 1)
          (fun b => .ask (Fixed.nodeAddress a b) (fun root => .done root))) = _
      rw [h]
      exact ⟨_,rfl⟩

/-- A moved address cannot use a cached left cell, for ANY substitution D.
This is constructor inversion, independent of control or answer bijections. -/
theorem cached_changed_read {O : Type}
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (i j : Bytes) (p q : State → Program Bytes State O)
    (t u : Table Bytes State) (a : State)
    (different : i ≠ j) (cached : t i = some a) :
    ¬ FreshCoverage D (.ask i p) (.ask j q) t u := by
  intro h
  cases h with
  | retained => exact different rfl
  | fresh _ _ _ _ _ _ _ _ left => rw [cached] at left; contradiction

/-- A concrete common baseline keeps the owning leaf fresh and every other
address absent except one bottom parent. Parent cache hits are legal memoised reads. -/
def baseline (leaf : Bytes) : Table Bytes State :=
  fun i => if i = leaf then none
    else if i = Fixed.nodeAddress (fun _ => 0) (fun _ => 0)
    then some (fun _ => 0) else none

def labels (v : State) : Nat → State := replaceLeaf (fun _ _ => 0) 0 v

theorem source_leaf_ne_parent (kind : Tree) (own : Leaf)
    (source : Round84.SourceLeaf kind own) (a b : State) :
    own.address ≠ Fixed.nodeAddress a b := by
  intro h
  have byte : (0x10 : Fin 256) = 0x12 := Option.some.inj (congrArg List.head? h)
  exact (by decide : (0x10 : Fin 256) ≠ 0x12) byte

theorem changed_parent :
    Fixed.nodeAddress (labels (fun _ => 0) 0) (labels (fun _ => 0) 1) ≠
    Fixed.nodeAddress (labels (fun _ => 1) 0) (labels (fun _ => 1) 1) := by
  intro h
  have byte : (0 : Fin 256) = 1 := Option.some.inj
    (congrArg (fun bs : Bytes => bs[1]?) h)
  exact (by decide : (0 : Fin 256) ≠ 1) byte

/-- The exact Round128 height18 coverage premise fails with a fresh source
owning leaf at position0 and a retained parent baseline. All later reads and
the returned root are still executed by nodes; failure is at its first read. -/
theorem height18_coverage_obstruction (kind : Tree) (own : Leaf)
    (source : Round84.SourceLeaf kind own) (position : own.position = 0) :
    baseline own.address own.address = none ∧
    ¬ (∀ v w, FreshCoverage
      (LeafSubstitution (replaceLeaf (fun _ _ => 0) own.position v)
        (replaceLeaf (fun _ _ => 0) own.position w))
      (nodes (Round89.treeHeight kind) (replaceLeaf (fun _ _ => 0) own.position v) 0)
      (nodes (Round89.treeHeight kind) (replaceLeaf (fun _ _ => 0) own.position w) 0)
      (put (baseline own.address) own.address v)
      (put (baseline own.address) own.address w)) := by
  refine ⟨by simp [baseline],?_⟩
  intro all
  have h := all (fun _ => 0) (fun _ => 1)
  rw [Round89.height_eq,position] at h
  change FreshCoverage _ (nodes 18 (labels (fun _ => 0)) 0)
    (nodes 18 (labels (fun _ => 1)) 0) _ _ at h
  obtain ⟨p,hp⟩ := first_parent 17 (labels (fun _ => 0))
  obtain ⟨q,hq⟩ := first_parent 17 (labels (fun _ => 1))
  rw [hp,hq] at h
  apply cached_changed_read _ _ _ p q _ _ (fun _ => 0) changed_parent ?_ h
  have sep := (source_leaf_ne_parent kind own source
    (labels (fun _ => 0) 0) (labels (fun _ => 0) 1)).symm
  simp [put,baseline,sep,labels,replaceLeaf]

#print axioms first_parent
#print axioms cached_changed_read
#print axioms source_leaf_ne_parent
#print axioms changed_parent
#print axioms height18_coverage_obstruction
end AspisRR.Round129
