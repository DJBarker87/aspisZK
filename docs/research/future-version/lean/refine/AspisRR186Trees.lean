import AspisRR185Fresh
import AspisRR182Joint

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round186
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.twoCallProgram Round174.honestPair Round174.pairLog
  Round174.stagedTable Round181.actualRoots phaseProgram mean Round163Core.indexedLog
  Round163Core.indexedValue Round168.Fixed.saltAt Round180.blocksProgram Round180.blocksFresh
  Round178.pairTreeLog perfect program

/-! ## Log shapes of a tree: sizes, last values and left-child values -/

def treeSize : Round176.HashTree → Nat
  | .leaf _ => 1
  | .node l r => treeSize l + treeSize r + 1

theorem treeSize_perfect (n i : Nat) : treeSize (perfect n i) = Round89.cellCount n := by
  induction n generalizing i with
  | zero => simp only [perfect, treeSize, Round89.cellCount]
  | succ n ih => simp only [perfect, treeSize, Round89.cellCount, ih]

def lastVal (L : List (Bytes × State)) : State :=
  match L.getLast? with
  | some e => e.2
  | none => Classical.arbitrary State

theorem lastVal_append_singleton (X : List (Bytes × State)) (e : Bytes × State) :
    lastVal (X ++ [e]) = e.2 := by
  simp [lastVal]

/-- Left-child values of a tree read off its postorder log. -/
def childValsT : Round176.HashTree → List (Bytes × State) → List State
  | .leaf _, _ => []
  | .node l r, L => childValsT l (L.take (treeSize l)) ++
      childValsT r ((L.drop (treeSize l)).take (treeSize r)) ++ [lastVal (L.take (treeSize l))]

/-- Left-child values of a tree, read off its sample. -/
def childList (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → PartialTree.Samples a t tree → List State
  | .leaf _, _ => []
  | .node l r, s => childList a t l s.1 ++ childList a t r s.2.1 ++ [PartialTree.root a t l s.1]

theorem split3 {α : Type} (A B C : List α) (p q : Nat) (hA : A.length = p) (hB : B.length = q) :
    (A ++ B ++ C).take p = A ∧ ((A ++ B ++ C).drop p).take q = B := by
  subst hA; subst hB
  constructor
  · rw [List.append_assoc]; exact List.take_left' rfl
  · rw [List.append_assoc, List.drop_left' rfl]; exact List.take_left' rfl

theorem log_length (a : Nat → Bytes) (t : Table Bytes State) (tree : Round176.HashTree)
    (s : PartialTree.Samples a t tree) : (PartialTree.log a t tree s).length = treeSize tree := by
  induction tree with
  | leaf i => rfl
  | node l r il ir =>
    simp only [PartialTree.log, List.length_append, List.length_singleton, il s.1, ir s.2.1, treeSize]

theorem last_val_log (a : Nat → Bytes) (t : Table Bytes State) (tree : Round176.HashTree)
    (s : PartialTree.Samples a t tree) :
    lastVal (PartialTree.log a t tree s) = PartialTree.root a t tree s := by
  induction tree with
  | leaf i => simp [PartialTree.log, PartialTree.root, lastVal]
  | node l r il ir =>
    simp only [PartialTree.log, PartialTree.root]
    exact lastVal_append_singleton _ _

theorem child_vals_log (a : Nat → Bytes) (t : Table Bytes State) (tree : Round176.HashTree)
    (s : PartialTree.Samples a t tree) :
    childValsT tree (PartialTree.log a t tree s) = childList a t tree s := by
  induction tree with
  | leaf i => rfl
  | node l r il ir =>
    have hl := log_length a t l s.1
    have hr := log_length a t r s.2.1
    obtain ⟨e1, e2⟩ := split3 (PartialTree.log a t l s.1) (PartialTree.log a t r s.2.1)
      [(Fixed.nodeAddress (PartialTree.root a t l s.1) (PartialTree.root a t r s.2.1), s.2.2)]
      (treeSize l) (treeSize r) hl hr
    simp only [PartialTree.log, childValsT, childList, e1, e2, il s.1, ir s.2.1, last_val_log]

theorem last_val_indexed (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (n i : Nat) :
    lastVal (Round163Core.indexedLog σ b K n i) = Round163Core.indexedValue σ b K n i := by
  cases n with
  | zero => simp [Round163Core.indexedLog, Round163Core.indexedValue, lastVal]
  | succ n =>
    simp only [Round163Core.indexedLog]
    exact lastVal_append_singleton _ _

theorem child_guards_log (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (n : Nat) :
    ∀ i, Round174.childGuards σ b K n i =
      childValsT (perfect n i) (Round163Core.indexedLog σ b K n i) := by
  induction n with
  | zero => intro i; simp only [perfect, childValsT, Round174.childGuards]
  | succ n ih =>
    intro i
    have lenA := Round163Core.indexed_log_length σ b K n (2*i)
    have lenB := Round163Core.indexed_log_length σ b K n (2*i+1)
    obtain ⟨e1, e2⟩ := split3 (Round163Core.indexedLog σ b K n (2*i))
      (Round163Core.indexedLog σ b K n (2*i+1))
      [(Fixed.nodeAddress (Round163Core.indexedValue σ b K n (2*i))
        (Round163Core.indexedValue σ b K n (2*i+1)), Round163Core.indexedValue σ b K (n+1) i)]
      (Round89.cellCount n) (Round89.cellCount n) lenA lenB
    simp only [perfect, childValsT, Round174.childGuards, treeSize_perfect]
    have full : Round163Core.indexedLog σ b K (n+1) i =
        Round163Core.indexedLog σ b K n (2*i) ++ Round163Core.indexedLog σ b K n (2*i+1) ++
        [(Fixed.nodeAddress (Round163Core.indexedValue σ b K n (2*i))
          (Round163Core.indexedValue σ b K n (2*i+1)), Round163Core.indexedValue σ b K (n+1) i)] := by
      simp only [Round163Core.indexedLog]
    rw [full, e1, e2, ih (2*i), ih (2*i+1), last_val_indexed]

/-! ## The explicit danger grammar read off the tree logs -/

def saltList (salt : Fin Round168.Fixed.N → State) (a : Fin 2) : List State :=
  (perfect 18 0).leaves.map (fun p => salt (leafCoord a p))

end AspisRR.Round186
end
